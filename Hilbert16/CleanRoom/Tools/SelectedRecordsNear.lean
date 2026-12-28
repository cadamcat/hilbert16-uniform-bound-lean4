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
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.LiftStartFloor
import Hilbert16.CleanRoom.Tools.MeasuredPrecision
import Hilbert16.CleanRoom.Tools.PromotionFinalConditioning
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.CleanRoom.Tools.PromotionReferencePoint
import Hilbert16.CleanRoom.Tools.PromotionReferenceRoom
import Hilbert16.CleanRoom.Tools.PromotionReferenceWidth
import Hilbert16.CleanRoom.Tools.PromotionSelectedCalibration
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # The calibration and the ambient hit at the requested record precision

A selected member whose records are measured to a precision beyond the fixed
conditioning powers calibrates its request to every accuracy below twice that
precision, and its ambient hit is closer to the reference anchor than the
promoted scale to that precision: the scale of the member is below a power of
the reference floor, whose square is below the promoted scale.
Source: `05-elimination.tex:389–400,636–673,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J E : Endpoint source} {C : Segment Y J E} {L : Layout C e r} (R : LiftRequest X I L)

set_option backward.isDefEq.respectTransparency false in
/-- Records measured to a precision beyond the fixed conditioning powers
calibrate the request to every accuracy below twice that precision. -/
theorem calibratedAt_of_selected_records (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b' p ξ)
    (hits : C.Hits) (kept : L.ExogenousAnchorsKept)
    (ref : NumericalWidth) (hwidth : ∀ᶠ a in atTop, ref.value a = R.base (R.referenceIndex a))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * ref.value a)
    (form : R.width.logRemainder I)
    (powers : Powers) (K N precision : ℕ) {ρ : ℕ → ℝ}
    (comparison : ∀ᶠ a in atTop, 0 < ρ a ∧ ref.value a^K ≤ ρ a ∧ ρ a^N ≤ ref.value a)
    (bounds : L.Bounds ρ 3 powers (some (2*N*precision)))
    (error : L.RecordError ρ (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j))
      (2*N*precision))
    (hp : selectedPrecision powers K ≤ precision) {accuracy : ℕ} (hacc : accuracy + 1 < 2*precision) :
    R.CalibratedAt accuracy := by
  let pw := max 1 (K*powers.availableSource)
  have far : pw < 2*precision := by
    have le : pw+1 ≤ selectedPrecision powers K := le_max_right _ _
    omega
  have repowered : L.RecordError ref.value (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j))
      (2*precision) := by
    apply Layout.RecordError.repower (N := N) (ρ := ρ) (q := 2*precision)
    · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using error
    · exact comparison.mono fun _ h => h.1
    · exact comparison.mono fun _ h => h.2.2
  have referenceFloor : ∀ᶠ a in atTop, 0 < ref.value a ∧ ref.value a ≤ 1 ∧ 0 < ρ a ∧ ref.value a^K ≤ ρ a := by
    filter_upwards [comparison] with a ha using ⟨ref.positive a,ref.small a,ha.1,ha.2.1⟩
  have refBounds : L.Bounds ref.value 3 (powers.weakenWidth K) none := by
    apply bounds.weakenWidthWithAccuracy referenceFloor
    exact Eventually.of_forall fun _ _ h => by cases h
  have room := R.reference_room_of_bounds hits kept ref refBounds (le_max_right _ _) far repowered
  exact (R.calibrated_of_selected_reference_room calculus mode hits kept ref hwidth physical form
    (le_max_left _ _) room hacc far repowered).2

/-- The ambient hit within a power of the scale of the member is within that
power of the promoted scale, once the scale of the member is below a power of
the reference floor. -/
theorem near_of_selected_records (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b' p ξ) (cal : R.Calibrated) (ref : NumericalWidth)
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * ref.value a)
    {ρ : ℕ → ℝ} {N precision target : ℕ}
    (comparison : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a^N ≤ ref.value a) (le : target ≤ precision)
    (near : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (R.ambientHit a) (I.anchors.point (R.referenceIndex a)) ≤ K * ρ a^(2*N*precision)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (R.ambientHit a) (I.anchors.point (R.referenceIndex a)) ≤ K * R.referenceTransverse a ^ target := by
  obtain ⟨K,hK,bound⟩ := near
  have magnitude : ∀ᶠ a in atTop, |R.physicalWidth (R.referenceIndex a)| = ref.value a := by
    filter_upwards [physical] with a ha
    rw [ha,abs_mul,abs_of_pos (ref.positive a)]
    cases p.sign <;> norm_num [lateralSign]
  have changeWidth := R.comparable_reference_of_calibration calculus mode cal ref magnitude
  refine ⟨K,hK,?_⟩
  filter_upwards [bound,changeWidth,comparison] with a hb hc hp
  have step : ρ a^(2*N) ≤ R.referenceTransverse a := by
    rw [Nat.mul_comm,pow_mul]
    exact (pow_le_pow_left₀ (pow_pos hp.1 N).le hp.2 2).trans hc.2.2.2.2
  have powP : ρ a^(2*N*precision) ≤ R.referenceTransverse a^precision := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos hp.1 _).le step precision
  have powT : R.referenceTransverse a^precision ≤ R.referenceTransverse a^target :=
    pow_le_pow_of_le_one hc.1.le hc.2.1 le
  exact hb.trans (mul_le_mul_of_nonneg_left (powP.trans powT) hK.le)

#print axioms calibratedAt_of_selected_records
#print axioms near_of_selected_records

end Hilbert16.CleanRoom.LiftRequest
