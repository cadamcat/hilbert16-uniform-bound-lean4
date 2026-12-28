import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.TestLaws
/-! # The initial chart and its permitted flag insertions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

/-- All the exogenous additions of a chart can be made before the
first ordinary change. Old free slots stay free, and the remaining old
nodes stay dependent by the flag saturation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/
inductive Origin {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
    {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) :
    {Tag : Type} → {m k n : ℕ} → {F : FlagSignature m k} → {b : Space n} →
    (X : RealPacketField Tag F n b) → PacketRegimeWitness X.core → Type 1
  | initial (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) :
      Origin source (prepareUniform P source.1.uniform) A
  | expanded (positive : P.Positive) (S : FlagSaturation (packetOrdinaryFlag P.core A))
      (free : Fin k₀ ↪o Fin S.freeCount)
      (eligible : FloorPlan.eligible S free)
      (ok : (Refinement.retest source S free).isSome) :
      Origin source (Refinement.field source S free ok) (Refinement.anchors source S free ok)

variable {T Tag : Type} {m₀ k₀ n₀ m k n : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : RealPacketField Tag F n b} {B : PacketRegimeWitness X.core}

theorem Origin.positive (O : Origin source X B) : X.Positive := by
  cases O with
  | initial p _ => exact p
  | expanded _ S free _ ok => exact Refinement.positive source S free ok

def Origin.input (O : Origin source X B) : Space (n + k) → Space (n₀ + k₀) := by
  cases O with
  | initial _ _ => exact id
  | expanded _ S free _ _ => exact Refinement.project S free

/-- The original ordinary coordinates occupy the final block of every
primitive chart. The input map retains their physical placement.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:593–605`. -/
theorem Origin.input_ordinary_suffix (O : Origin source X B) :
    ∃ e : Fin n₀ ↪ Fin n,
      (∀ i, (e i).val = (n - n₀) + i.val) ∧
      ∀ x i, O.input x (Fin.castAdd k₀ i) = x (Fin.castAdd k (e i)) := by
  cases O with
  | initial _ _ =>
    exact ⟨Function.Embedding.refl _, fun _ => by simp, fun _ _ => rfl⟩
  | expanded _ S free eligible ok =>
    refine ⟨S.retainedOrdinary, eligible.2.2.1, ?_⟩
    intro x i
    change Refinement.project S free x (Fin.castAdd k₀ i) = _
    exact Fin.append_left _ _ i

def Origin.oldNode (O : Origin source X B) : Fin m₀ ↪o Fin m := by
  cases O with
  | initial _ _ => exact (OrderIso.refl _).toOrderEmbedding
  | expanded _ S _ _ _ => exact S.oldNode

def Origin.oldFree (O : Origin source X B) : Fin k₀ ↪o Fin k := by
  cases O with
  | initial _ _ => exact (OrderIso.refl _).toOrderEmbedding
  | expanded _ _ free _ _ => exact free

theorem Origin.uniform (O : Origin source X B) : UniformDatumLaw X.core := by
  cases O with
  | initial _ _ => exact source.1.uniform
  | expanded _ S free _ ok => exact Refinement.law source S free ok

theorem Origin.law (O : Origin source X B) : ComplexDatumLaw X.core :=
  O.uniform.law

/-- The one-member list of the starting scalar is recorded: at the initial chart by the certificate's scalar, at a
refined chart by the choice of the retested packet. -/
theorem Origin.record (O : Origin source X B) : JointGrowth.Recorded X.core (fun _ : Fin 1 => X.core) := by
  cases O with
  | initial _ record => exact record
  | expanded _ S free _ ok => exact Refinement.record source S free ok

def Origin.index (O : Origin source X B) : ℕ → ℕ := by
  cases O with
  | initial _ _ => exact id
  | expanded _ S free _ ok => exact Refinement.clock source S free ok

theorem Origin.strict (O : Origin source X B) : StrictMono O.index := by
  cases O with
  | initial _ _ => exact strictMono_id
  | expanded _ S free _ ok => exact Refinement.clock_strict source S free ok

theorem Origin.hit (O : Origin source X B) (a : ℕ) :
    O.input (B.point a) = A.point (O.index a) := by
  cases O with
  | initial _ _ => rfl
  | expanded _ S free _ ok => exact Refinement.hit source S free ok a

/-- The scalar of a root certificate is framed along its anchors. Source: `04-calculus.tex:1107–1125`. -/
theorem RootCertificate.framed (source : RootCertificate P A) : FramedAt P.core A := by
  obtain ⟨C, s, flag, mono, hit, frame, _⟩ := source.2
  refine ⟨C, s, mono, hit, frame, flag.domain, ?_⟩
  intro x hx
  change x ∈ P.core.realDomain at hx
  constructor
  · refine Eq.trans ?_ (flag.scales x hx)
    funext i
    unfold RealPacketField.scale
    rw [dite_eq_left hx]
    exact P.core.realScale_identity x hx i
  · funext i
    have bg := congrArg Complex.re (flag.backgrounds x hx i)
    rw [P.core.realBackground_identity x hx i] at bg
    exact bg.trans (Complex.ofReal_re _)

/-- Both starting constructors supply their own frame on the
chosen real sequence. Source: `04-calculus.tex:1107–1125`. -/
theorem Origin.frame (O : Origin source X B) : FramedAt X.core B := by
  cases O with
  | initial _ _ => exact source.framed
  | expanded _ S free _ ok => exact Refinement.frame source S free ok

#print axioms Origin.input_ordinary_suffix
#print axioms Origin.uniform
#print axioms Origin.frame
#print axioms Origin.hit
#print axioms Origin.positive
#print axioms Origin.record

end Hilbert16.CleanRoom
