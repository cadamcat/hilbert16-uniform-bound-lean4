import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonModerate
import Hilbert16.CleanRoom.CommonRadii
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FamilySeeds
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SignedGenerators
import Hilbert16.CleanRoom.StructuralList
/-! # The common generators on the selected final chart

Use the generator bounds at the first boundary of the old
calculation, with the completed hit transported back to that
boundary. After the new selection the transverse power becomes
a fixed multiple of the corresponding power in the base width.
Source: `05-elimination.tex:403–435,508–526,660–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {K : Segment Y J E} {M : Layout K e r} {S : LiftRequest X I M}
  {V : Segment X I Z} {fixed : PrefixData J} {profile : PrefixData I}

theorem old_generator_charge (calculus : Packages.FormulaPacketClosure source)
    (controlled : L.Controlled fixed R.centerClockWidth order none)
    (γ : Space J.m) (mem : γ ∈ fixed.generators) : R.centerCharge γ := by
  have initial := (controlled.2.1.2.2.2.1 0 (Nat.zero_le _)).2
  rw [C.stage_zero] at initial
  obtain ⟨_, _, bounds⟩ := initial
  have h := bounds γ mem
  rw [show R.centerClockWidth ∘ J.indexAt D C.earlier = R.referenceWidth from
    funext R.centerClockWidth_at] at h
  have small : ∀ᶠ i in atTop, 0 < R.referenceTransverse i ∧
      R.referenceTransverse i ≤ R.referenceWidth i :=
    (R.transverse_le_width calculus).mono fun _ x => ⟨x.1, x.2.1⟩
  exact centerCharge.of_hit rfl (h.smaller_scale small)

def hitCharges (R : LiftRequest X I L) (V : Segment X I Z) : Prop :=
  ∀ γ : Space I.m, R.centerCharge γ →
    Factors.moderate γ (fun i => I.field.scale (V.atStart (Z.anchors.point i)))
      (V.hitScale R.ambientReferenceTransverse)

theorem hitCharges.generatorsAt (calculus : Packages.FormulaPacketClosure source)
    (paid : R.hitCharges V) (controlled : L.Controlled fixed R.centerClockWidth order none)
    (mode : R.mode = S.mode) (width : R.width = S.width)
    (chosen : profile.generators = Factors.signed (S.generatorList fixed)) :
    V.GeneratorsAt Z R.ambientReferenceWidth profile := by
  have self : Z.Earlier Z := Or.inl rfl
  refine ⟨self, V.sameFlag, fun γ h => ?_⟩
  rw [chosen, ← generatorList_eq calculus mode width] at h
  obtain ⟨B, bound⟩ := paid γ (R.generator_charge (old_generator_charge calculus controlled) h)
  rw [← V.scale_at_suffix self V.sameFlag] at bound
  refine ⟨R.mode.power * B, ?_⟩
  filter_upwards [bound] with i hi
  change V.hitScale R.ambientReferenceWidth i ^ (R.mode.power * B) ≤ _ ∧
    V.hitScale R.ambientReferenceWidth i ^ (R.mode.power * B) ≤ _
  rw [R.hit_radius]
  exact hi

theorem inSpan.family (calculus : Packages.FormulaPacketClosure source)
    (input : fixed.agrees C) (mode : R.mode = S.mode) (width : R.width = S.width)
    (chosen : profile.generators = Factors.signed (S.generatorList fixed))
    {γ : Space I.m} (h : R.inSpan γ) : Factors.generated profile.generators γ := by
  rw [chosen, ← generatorList_eq calculus mode width]
  exact h.generated input

#print axioms old_generator_charge
#print axioms hitCharges.generatorsAt
#print axioms inSpan.family

end Hilbert16.CleanRoom.LiftRequest
