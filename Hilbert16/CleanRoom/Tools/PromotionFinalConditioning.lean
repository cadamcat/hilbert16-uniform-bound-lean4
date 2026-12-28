import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionReferencePoint
import Hilbert16.CleanRoom.Tools.PromotionReferenceRoom
import Hilbert16.CleanRoom.Tools.PromotionReferenceWidth
import Hilbert16.CleanRoom.Tools.PromotionSchur
import Hilbert16.CleanRoom.Tools.PromotionSelectedCalibration
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # Fixed conditioning powers for the calibrated selected member

The two numerical widths are power-comparable before choosing
the lower member. Fix its derivative, source and inverse powers,
then request enough record precision both to recenter the physical
room and to pay the logarithmic promotion and Schur correction.
Source: `05-elimination.tex:636–673,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J E : Endpoint source} {C : Segment Y J E} {L : Layout C e r} (R : LiftRequest X I L)

/-- The fixed calibration and inverse-width powers are chosen
before selecting the actual record accuracy. -/
def selectedPrecision (powers : Powers) (K : ℕ) : ℕ :=
  max (promotionThreshold (powers.weakenWidth (2*K)) 2 + 3)
    (max 1 (K*powers.availableSource)+1)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Fixed power comparisons at the original numerical plan permit
the selected member's bounds and record precision to pay both
calibration and the conditioned lift. -/
theorem calibrated_selected_conditioning (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b' p ξ)
    (hits : C.Hits) (regular : L.Regular) (kept : L.ExogenousAnchorsKept)
    (ref : NumericalWidth) (hwidth : ∀ᶠ a in atTop, ref.value a = R.base (R.referenceIndex a))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * ref.value a)
    (form : R.width.logRemainder I)
    (powers : Powers) (K N : ℕ) {ρ : ℕ → ℝ}
    (comparison : ∀ᶠ a in atTop, 0 < ρ a ∧ ref.value a^K ≤ ρ a ∧ ρ a^N ≤ ref.value a)
    (bounds : L.Bounds ρ 3 powers (some (2*N*selectedPrecision powers K)))
    (error : L.RecordError ρ (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j))
      (2*N*selectedPrecision powers K))
    (inventory : ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun t => J.field.scale (R.hit t)) ρ) :
    let old := powers.weakenWidth (2*K)
    let q := selectedPrecision powers K
    R.Moderate old 2 ∧ R.SchurAt old 3 q ∧ promotionThreshold old 2 ≤ q ∧
      R.Calibrated ∧ R.CalibratedAt (promotionThreshold old 2+1) := by
  let old := powers.weakenWidth (2*K)
  let q := selectedPrecision powers K
  let pw := max 1 (K*powers.availableSource)
  have threshold : promotionThreshold old 2+3 ≤ q := le_max_left _ _
  have far : pw < 2*q := by
    have le : pw+1 ≤ q := le_max_right _ _
    omega
  have large : promotionThreshold old 2+1+1 < 2*q := by omega
  have repowered : L.RecordError ref.value (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) (2*q) := by
    apply Layout.RecordError.repower (N := N) (ρ := ρ) (q := 2*q)
    · simpa only [q,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using error
    · exact comparison.mono fun _ h => h.1
    · exact comparison.mono fun _ h => h.2.2
  have referenceFloor : ∀ᶠ a in atTop, 0 < ref.value a ∧ ref.value a ≤ 1 ∧ 0 < ρ a ∧ ref.value a^K ≤ ρ a := by
    filter_upwards [comparison] with a ha using ⟨ref.positive a,ref.small a,ha.1,ha.2.1⟩
  have refBounds : L.Bounds ref.value 3 (powers.weakenWidth K) none := by
    apply bounds.weakenWidthWithAccuracy referenceFloor
    exact Eventually.of_forall fun _ _ h => by cases h
  have room := R.reference_room_of_bounds hits kept ref refBounds (le_max_right _ _) far repowered
  obtain ⟨cal,calAt⟩ := R.calibrated_of_selected_reference_room calculus mode hits kept ref hwidth physical form
    (le_max_left _ _) room large far repowered
  have magnitude : ∀ᶠ a in atTop, |R.physicalWidth (R.referenceIndex a)| = ref.value a := by
    filter_upwards [physical] with a ha
    rw [ha,abs_mul,abs_of_pos (ref.positive a)]
    cases p.sign <;> norm_num [lateralSign]
  have changeWidth := R.comparable_reference_of_calibration calculus mode cal ref magnitude
  have finalComparison : ∀ᶠ a in atTop, 0 < R.referenceTransverse a ∧ R.referenceTransverse a ≤ 1 ∧
      0 < ρ a ∧ R.referenceTransverse a^(2*K) ≤ ρ a ∧ ρ a^(2*N) ≤ R.referenceTransverse a := by
    filter_upwards [changeWidth,comparison] with a hc hp
    refine ⟨hc.1,hc.2.1,hp.1,?_,?_⟩
    · rw [pow_mul]
      exact (pow_le_pow_left₀ (pow_pos hc.1 2).le hc.2.2.2.1 K).trans hp.2.1
    · rw [Nat.mul_comm,pow_mul]
      exact (pow_le_pow_left₀ (pow_pos hp.1 N).le hp.2.2 2).trans hc.2.2.2.2
  have floor : ∀ᶠ a in atTop, 0 < R.referenceTransverse a ∧ R.referenceTransverse a ≤ 1 ∧
      0 < ρ a ∧ R.referenceTransverse a^(2*K) ≤ ρ a :=
    finalComparison.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have cost : ∀ᶠ a in atTop, ∀ j, some q = some j →
      ∃ j', some (2*N*selectedPrecision powers K) = some j' ∧ ρ a^j' ≤ R.referenceTransverse a^j := by
    filter_upwards [finalComparison] with a ha j hj
    have eq := Option.some.inj hj.symm
    subst j
    refine ⟨2*N*q,rfl,?_⟩
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos ha.2.2.1 (2*N)).le ha.2.2.2.2 q
  have newBounds := bounds.weakenWidthWithAccuracy floor cost
  refine ⟨⟨regular,newBounds.forgetAccuracy,?_⟩,R.schurAt_of_bounds newBounds,?_,cal,calAt⟩
  · intro γ used
    obtain ⟨p,oldBound⟩ := inventory γ used
    refine ⟨(2*K)*p,?_⟩
    filter_upwards [oldBound,finalComparison] with a ha hc
    have bound := pow_le_pow_left₀ (pow_pos hc.1 (2*K)).le hc.2.2.2.1 p
    rw [← pow_mul] at bound
    exact ⟨bound.trans ha.1,bound.trans ha.2⟩
  · change promotionThreshold old 2 ≤ q
    exact (Nat.le_add_right _ _).trans threshold

#print axioms calibrated_selected_conditioning

end Hilbert16.CleanRoom.LiftRequest
