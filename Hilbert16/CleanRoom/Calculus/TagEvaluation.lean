import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # Evaluations at one tag

A lifted function is evaluated along an input at one tag wherever the input meets the domain of a representative
with the tag: near such a point one representative serves, and the jets are those of the value glued at the tag. A
test whose inputs meet, in every room, representatives of the backgrounds and logarithms of a core at one tag per
band, with the values of the determinations of its geometry there, has a flag evaluation of the core.
Source: `04-calculus.tex:90–109,141–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

section Tag

variable {Tag : Type} {d : ℕ}

/-- The evaluation of a lifted function at one tag along an input, on a set whose points the input carries into the
domains of representatives with the tag. -/
def tagEvaluation (g : LiftedFunction Tag d) (τ : Tag) (D : Set ℂ) (input : ℂ → ComplexSpace d)
    (cont : ∀ z ∈ D, ContinuousAt input z) (cover : ∀ z ∈ D, input z ∈ liftedTagDomain g τ) :
    LiftedEvaluation g D input where
  lift := τ
  jet word w := complexIndependentJet word (liftedTagValue g τ) (input w)
  locally_represented z hz := by
    obtain ⟨r, hr, hx⟩ := cover z hz
    obtain ⟨t, sub, openT, zt⟩ :=
      mem_nhds_iff.mp ((cont z hz).preimage_mem_nhds ((g.domain_open r).mem_nhds hx))
    refine ⟨t, r, openT, zt, hr, fun w hw => ⟨sub hw.1, fun word => ?_⟩⟩
    exact Hilbert16.ImplicitRoots.complexIndependentJet_congr (g.domain_open r)
      (fun y hy => liftedTagValue_actual g hr hy) word (sub hw.1)

/-- An evaluation on the empty set. -/
def emptyEvaluation (g : LiftedFunction Tag d) (τ : Tag) (input : ℂ → ComplexSpace d) :
    LiftedEvaluation g ∅ input where
  lift := τ
  jet _ _ := 0
  locally_represented _ h := absurd h (notMem_empty _)

end Tag

section Flag

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- A flag evaluation of a core along a test whose inputs meet, in every room, representatives of the backgrounds and
logarithms at one tag per band, with the values of the determinations of the geometry. -/
def flagEvaluation_of_tags (C : PacketCore Tag F n b) (T : PacketTest F n b R) (τ : Bool → Fin m → Tag)
    (root : τ true C.firstBand = τ false C.firstBand)
    (bcover : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      T.input z ∈ liftedTagDomain (C.background sign j l) (τ sign j))
    (lcover : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      T.input z ∈ liftedTagDomain (C.logarithm sign j l) (τ sign j))
    (bid : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      liftedTagValue (C.background sign j l) (τ sign j) (T.input z) = (T.geometry.determination sign j).background z l)
    (lid : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      liftedTagValue (C.logarithm sign j l) (τ sign j) (T.input z) = (T.geometry.determination sign j).logarithm l z) :
    PacketFlagEvaluation C T where
  lift := τ
  root_lifts := root
  background sign j l := tagEvaluation (C.background sign j l) (τ sign j) (T.geometry.room sign j).domain T.input
    (fun z hz => (Hilbert16.PacketCalculus.PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
      (T.geometry.path_domain sign j hz)).continuousAt) (fun z hz => bcover sign j l z hz)
  logarithm sign j l := tagEvaluation (C.logarithm sign j l) (τ sign j) (T.geometry.room sign j).domain T.input
    (fun z hz => (Hilbert16.PacketCalculus.PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
      (T.geometry.path_domain sign j hz)).continuousAt) (fun z hz => lcover sign j l z hz)
  background_lift _ _ _ := rfl
  logarithm_lift _ _ _ := rfl
  background_identity sign j l z hz := bid sign j l z hz
  logarithm_identity sign j l z hz := lid sign j l z hz
  cutoffDomain _ := ∅
  cutoff c := emptyEvaluation (C.cutoff c) (τ true C.firstBand) T.input

theorem flagEvaluation_of_tags_lift (C : PacketCore Tag F n b) (T : PacketTest F n b R) (τ : Bool → Fin m → Tag)
    (root : τ true C.firstBand = τ false C.firstBand) bcover lcover bid lid :
    (flagEvaluation_of_tags C T τ root bcover lcover bid lid).lift = τ := rfl

end Flag

end Hilbert16.CleanRoom
