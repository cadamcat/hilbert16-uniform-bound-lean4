import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargedFormula
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.WidthLowerOrder
import Hilbert16.Retest.PrefixSupport
/-! # The width monomial at the center hit

Raising the regular width to the prescribed positive power
still gives a lower bound for its monomial after one more
factor of the transverse scale. This also pays for the half
exponent used to extract the Taylor unit.
Source: `05-elimination.tex:264–281,283–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

theorem width_charge (calculus : Packages.FormulaPacketClosure source) :
    R.centerCharge R.width.exponent := by
  intro hm
  obtain ⟨eq, read⟩ := C.earlier.scale_positions
  refine Factors.moderate_of_lower (B := 1 + 1) D.anchors.flag eq read
    (R.reference_scale calculus).1 (exponent_nonnegative_cast hm _ R.width.strict.le) ?_
  have h := R.augmented.2.2.2.1
  have z := h.trans C.earlier
  filter_upwards [z.width_power_bounds calculus R.regular R.power_pos 1,
    (z.strict_decay R.width.strict).eventually (ge_mem_nhds one_pos)] with i hi small
  have bound : R.referenceTransverse i ^ (1 + 1) ≤
      monomialValue I.field R.width.exponent (R.zeroHit i) ^ R.mode.power := by
    rw [← R.zeroHit_width, ← pow_one (monomialValue I.field R.width.exponent (R.zeroHit i) ^ _)]
    exact hi.2
  have next := pow_le_pow_of_le_one (show 0 ≤ monomialValue I.field R.width.exponent
    (R.zeroHit i) from (Real.exp_pos _).le) small R.power_pos
  rw [pow_one] at next
  apply (bound.trans next).trans_eq
  rw [zeroHit, Endpoint.inputAt_trans h C.earlier, Function.comp_apply]
  exact (h.monomial_back hm.symm R.width.exponent (R.hit i)
    (C.earlier.inside _ (D.anchors.admissible i))).symm

theorem half_charge (calculus : Packages.FormulaPacketClosure source) :
    R.centerCharge (halfExponent R.width.exponent) := by
  intro hm
  obtain ⟨eq, read⟩ := C.earlier.scale_positions
  have pos := exponent_nonnegative_cast hm _ (halfExponent_pos R.width.strict).le
  obtain ⟨B, lower⟩ := R.width_charge calculus hm
  refine Factors.moderate_of_lower (B := B) D.anchors.flag eq read
    (R.reference_scale calculus).1 pos ?_
  filter_upwards [lower, Factors.exponential_le_one_at (a := fun i => J.field.scale (R.hit i))
    D.anchors.flag eq read pos] with i hi high
  apply hi.1.trans
  change Factors.exponential (R.width.exponent ∘ Fin.cast hm.symm) (J.field.scale (R.hit i)) ≤ _
  rw [← Factors.exponential_half, sq]
  exact mul_le_of_le_one_left (Factors.exponential_pos _ _).le high

#print axioms width_charge
#print axioms half_charge

end Hilbert16.CleanRoom.LiftRequest
