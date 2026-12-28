import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceBandEvaluation
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagCalculus.TrialBackgroundControls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Original affine sources on the actual retargeted packet tests -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Actual source representatives with one retained lift have the same
local germ on the intersection of their original open domains. -/
theorem RepresentativeAt.same_germ {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    g.value r.representative =ᶠ[𝓝 x] g.value s.representative := by
  filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
    (g.domain_open s.representative).mem_nhds s.contains] with y hr hs
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨hr, hs⟩

/-- The OLD actual evaluation forces its actual background determination
to be zero when the original background atlas is literally zero. No new
background identity or new evaluation is assumed.
Source: 04-calculus.tex:95–173. -/
theorem PacketEvaluation.background_zero_of_source {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (zero : ∀ l, (C.backgroundAtlas l).asLaterTail = zeroLaterTailAtlas Tag F n b 0) :
    ∀ sign band l z, z ∈ (T.geometry.room sign band).domain →
      (T.geometry.determination sign band).background z l = 0 := by
  intro sign band l z hz
  obtain ⟨r, hr⟩ := (E.background sign band l).sample_representative hz
  have hrawzero : ∀ (lift : Tag) (x : ComplexSpace (n + k))
      (rep : RepresentativeAt (C.background sign band l) lift x), rep.value = 0 := by
    intro lift x
    change ∀ rep : RepresentativeAt (C.background sign band l) lift x,
      (C.background sign band l).value rep.representative x = 0
    rw [C.background_raw_identity sign band l]
    change ∀ rep : RepresentativeAt ((C.backgroundAtlas l).asLaterTail.raw sign ⟨band.castSucc, 0⟩)
      lift x, ((C.backgroundAtlas l).asLaterTail.raw sign ⟨band.castSucc, 0⟩).value
        rep.representative x = 0
    rw [zero l]
    intro rep
    rfl
  have hzero : r.value = 0 := hrawzero _ _ r
  rw [← E.background_identity sign band l z hz, hr []]
  exact hzero

/-- Original source coverage and the OLD evaluation construct an actual
new packet evaluation after ordinary retargeting. Old free paths and
background determinations are retained only on their actual admitted
regions; no global exponential identity outside those domains is used.
Source: 04-calculus.tex:95–173,751–855. -/
theorem affine_retargeted_source_evaluation
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff)
    {R O : PacketRequest 1 1 1 (0 : Space 1)} (T : PacketTest singleFreeSignature 1 0 R)
    (E : PacketEvaluation C T) (U : PacketTest singleFreeSignature 1 0 O)
    (path : U.path = T.path) (determination : HEq U.geometry.determination T.geometry.determination)
    (domain : ∀ sign band, (U.geometry.room sign band).domain ⊆ (T.geometry.room sign band).domain) :
    Nonempty (PacketEvaluation C U) := by
  apply affineSourceBandEvaluation C raw_coverage background_zero logarithm_coverage logarithm_value nocutoffs U
  intro sign band l z hz
  rw [U.geometry.background_eq_of_path_heq T.geometry path determination sign band]
  exact E.background_zero_of_source background_zero sign band l z (domain sign band hz)

#print axioms RepresentativeAt.same_germ
#print axioms PacketEvaluation.background_zero_of_source
#print axioms affine_retargeted_source_evaluation

end Hilbert16.Blueprint
