import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningCharges
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.ThicknessReference
/-! # A fixed divisor power on all center hits

An inequality on the starting chart passes to each section
by removing the regular unit, comparing exponents and restoring
the unit. Both signs incur the same two additional powers.
The choice of the member of a center family does not affect
the exponent.
Source: `05-elimination.tex:69–82,283–302,405–435,439–450`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {γ : Space I.m}

theorem fixed_lower (calculus : Packages.FormulaPacketClosure source)
    (low : ∀ᶠ i in atTop,
      R.width.current I (I.anchors.point i) ^ B ≤ monomialValue I.field γ (I.anchors.point i)) :
    ∀ᶠ i in atTop,
      R.referenceWidth i ^ (B + 2) ≤ monomialValue I.field γ (R.zeroHit i) := by
  have self : I.Earlier I := .inl rfl
  have h := R.augmented.2.2.2.1
  have z := h.trans C.earlier
  have bound := self.width_lower_transfer (γ := γ) (B := B) z calculus R.regular Nat.one_pos
    (by simpa only [I.inputAt_self self, id_eq, pow_one] using low)
  filter_upwards [bound] with i hi
  change (R.width.current I (R.zeroHit i) ^ 1) ^ (B + 2) ≤ _ at hi
  rw [pow_one] at hi
  have eq : R.referenceWidth i = R.width.current I (R.zeroHit i) := by
    rw [zeroHit, Endpoint.inputAt_trans h C.earlier]
    rfl
  rw [eq]
  exact hi

theorem fixed_two_sided (calculus : Packages.FormulaPacketClosure source)
    (test : ∀ᶠ i in atTop,
      let ρ := R.width.current I (I.anchors.point i)
      let d := monomialValue I.field γ (I.anchors.point i)
      ρ ^ B ≤ d ∧ ρ ^ B ≤ d⁻¹) :
    ∀ᶠ i in atTop,
      let d := monomialValue I.field γ (R.zeroHit i)
      R.referenceWidth i ^ (B + 2) ≤ d ∧ R.referenceWidth i ^ (B + 2) ≤ d⁻¹ := by
  have first := R.fixed_lower (γ := γ) (B := B) calculus (test.mono fun _ h => h.1)
  have last := R.fixed_lower (γ := -γ) (B := B) calculus (by
    filter_upwards [test] with i hi
    exact hi.2.trans_eq (Factors.exponential_neg γ (I.field.scale (I.anchors.point i))).symm)
  filter_upwards [first, last] with i hi hn
  exact ⟨hi, hn.trans_eq (Factors.exponential_neg γ (I.field.scale (R.zeroHit i)))⟩

theorem center_charge_of_start (calculus : Packages.FormulaPacketClosure source)
    (paid : Factors.moderate γ (I.field.scale ∘ I.anchors.point) (R.width.current I ∘ I.anchors.point)) :
    R.centerCharge γ := by
  intro same
  obtain ⟨B, test⟩ := paid
  have pair := R.fixed_two_sided (γ := γ) (B := B) calculus test
  obtain ⟨pos, lim⟩ := R.selected_width_limits calculus
  refine ⟨B + 2, ?_⟩
  filter_upwards [pair, pos, lim.eventually (ge_mem_nhds one_pos)] with i hi hw hs
  have lower : R.referenceTransverse i ^ (B + 2) ≤ R.referenceWidth i ^ (B + 2) := by
    rw [referenceTransverse, ← pow_mul]
    exact pow_le_pow_of_le_one hw.le hs (Nat.le_mul_of_pos_left _ R.power_pos)
  have h := R.augmented.2.2.2.1
  have eq : monomialValue J.field (γ ∘ Fin.cast same.symm) (R.hit i) =
      monomialValue I.field γ (R.zeroHit i) := by
    rw [zeroHit, Endpoint.inputAt_trans h C.earlier, Function.comp_apply]
    exact h.monomial_back same.symm γ _ (C.earlier.inside _ (D.anchors.admissible i))
  exact ⟨lower.trans (hi.1.trans_eq eq.symm), lower.trans (hi.2.trans_eq (congrArg Inv.inv eq.symm))⟩

#print axioms fixed_lower
#print axioms fixed_two_sided
#print axioms center_charge_of_start

end Hilbert16.CleanRoom.LiftRequest
