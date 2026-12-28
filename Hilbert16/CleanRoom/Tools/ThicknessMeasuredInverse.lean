import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.Tools.CorrectedLowerTangentCenter
import Hilbert16.CleanRoom.Tools.FinalThicknessComparisonBall
import Hilbert16.CleanRoom.Tools.InverseRecordImageCut
import Hilbert16.CleanRoom.Tools.InverseRecordPowerCost
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.ThicknessInverseRecordTangents
/-! # The measured inverse of the actual corrected thickness

All independent exogenous directions are compared with the lower
member at fixed physical input. The comparison and corrected
anchor put the projected tangent in its given inverse room. The
full lifted inverse Jacobian bound absorbs the remaining error.
One fixed power image restriction then provides the measured
inverse records at the requested precision on the actual chart.
Source: `05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
  {old new : Powers} {order lowerOrder precision replay accuracy pw : ℕ}

/-- The measured source power for the two actual inverses and the
chronological comparison is fixed from their given profiles. -/
def measuredSource (old new : Powers) (pw : ℕ) : ℕ :=
  max pw (max old.tangentSource new.tangentSource)

set_option maxHeartbeats 6000000 in
/-- The same corrected member has the required inverse-record
accuracy on a power image room fixed before accuracy. Only the
lower member's precision and the replay depth are increased. -/
theorem measured_inverse_of_thickness_from_final {radiusPower : ℕ} (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1) (records : M.records = R.liftSlots L.records)
    (extra : M.exogenous = R.liftSlots L.exogenous)
    (one : 1 ≤ order) (lowerOne : 1 ≤ lowerOrder)
    (lower : L.Bounds R.referenceWidth lowerOrder old (some precision))
    (upper : M.Bounds (V.hitScale R.ambientReferenceWidth) order new none)
    (corrected : R.Corrected M R.ambientReferenceWidth old new replay)
    (chron : R.Chronological V)
    (compare : R.compareAt V D E R.ambientReferenceWidth radiusPower order replay)
    (large : old.tangentSource < replay) (enough : precision ≤ replay)
    (depth : accuracy + old.record 1 + old.inverseDerivative 1 + new.inverseDerivative 1 ≤ precision) :
    M.Bounds (V.hitScale R.ambientReferenceWidth) order (new.recordImage (measuredSource old new radiusPower)) (some accuracy) := by
  let w := V.hitScale R.ambientReferenceWidth
  let pw := radiusPower
  let radius := measuredSource old new pw
  have retain := chron.1
  have clock := chron.2.1
  obtain ⟨time,kept,strict,width,move⟩ := corrected.lower_tangent_center calculus thick extra clock large
  obtain ⟨pos,lim⟩ := R.selected_width_limits calculus
  have lowerUnit : ∀ᶠ i in atTop, 0 < R.referenceWidth i ∧ R.referenceWidth i ≤ 1 :=
    pos.and (lim.eventually (gt_mem_nhds zero_lt_one) |>.mono fun _ h => h.le)
  have unit : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1 := by
    change ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceWidth i ∧ V.hitScale R.ambientReferenceWidth i ≤ 1
    rw [width]
    exact strict.tendsto_atTop.eventually lowerUnit
  obtain ⟨c₁,K₁,hc₁,hK₁,lowerAll⟩ := lower.inverse_tangent_room lowerOne lowerUnit
  obtain ⟨c₂,K₂,hc₂,hK₂,upperAll⟩ := upper.inverse_tangent_room one unit
  obtain ⟨c₃,K₃,hc₃,hK₃,compareAll⟩ := final_tangent_on_ball corrected.1.1 kept thick extra clock one compare
  let c := min c₂ (min c₃ (c₁ / 2))
  have hc : 0 < c := lt_min hc₂ (lt_min hc₃ (half_pos hc₁))
  have contract (v : Space (X.n+e)) : ‖R.dropParameter v‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => norm_le_pi_norm v (R.dropPosition j)
  refine upper.record_accuracy_from_source one unit ⟨c,K₁+K₃*(1+K₁*K₁)*K₂,hc,by positivity,?_⟩
  filter_upwards [unit,strict.tendsto_atTop.eventually lowerAll,upperAll,compareAll,move.balls hc₁] with i hu hl htop hcmp hmove z hz
  have width_i : w i = R.referenceWidth (time i) := congrFun width i
  have sub (d : ℝ) (power : ℕ) (coef : c ≤ d) (hd : 0 ≤ d) (le : power ≤ radius) :
      ball (M.anchor i) (c*w i^radius) ⊆ ball (M.anchor i) (d*w i^power) :=
    ball_subset_ball (mul_le_mul coef (pow_le_pow_of_le_one hu.1.le hu.2 le) (pow_nonneg hu.1.le _) hd)
  have topMem := sub c₂ new.tangentSource (min_le_left _ _) hc₂.le
    ((le_max_right _ _).trans (le_max_right _ _)) hz
  have cmpMem := sub c₃ pw ((min_le_right _ _).trans (min_le_left _ _)) hc₃.le (le_max_left _ _) hz
  have dropMem : R.dropParameter z ∈ ball (R.dropParameter (M.anchor i)) (c₁ / 2 * R.referenceWidth (time i)^old.tangentSource) := by
    have room := sub (c₁ / 2) old.tangentSource ((min_le_right _ _).trans (min_le_right _ _)) (half_pos hc₁).le
      ((le_max_left _ _).trans (le_max_right _ _)) hz
    rw [mem_ball,dist_eq_norm,← width_i,← map_sub]
    exact (contract _).trans_lt (by rwa [← dist_eq_norm])
  obtain ⟨dom,inv,topLoss,_,_⟩ := htop z topMem
  obtain ⟨_,there,tangentHigh⟩ := hcmp z cmpMem
  have tangent (v : Space (X.n+e)) (j : Fin (J.n+J.k)) :
      |M.tangent i z v (R.ambientSlot j) -
        L.tangent (time i) (R.dropParameter z) (R.dropParameter v) j| ≤ K₃*w i^precision*‖v‖ :=
    (tangentHigh v j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hu.1.le hu.2 enough) hK₃.le) (norm_nonneg _))
  obtain ⟨_,lowerInv,oldLoss,oldRec,small⟩ := hl _ (hmove dropMem)
  rw [← width_i] at oldLoss oldRec small
  have bound := inverse_record_tangent_comparison (R := R) (M := M) (i := i) (t := time i)
    (x := z) (y := R.dropParameter z) retain
    (fun j => congrArg (fun f : Fin e ↪ Fin (I.n+I.k) => f j) extra)
    (fun j => congrArg (fun f : Fin r ↪ Fin (I.n+I.k) => f j) records)
    dom there (mul_nonneg hK₃.le (pow_nonneg hu.1.le _)) (mul_nonneg hK₁.le (pow_nonneg hu.1.le _))
    tangent inv lowerInv (small precision rfl)
  refine ⟨dom,bound.trans ?_⟩
  calc
    _ ≤ K₁*w i^precision + K₃*w i^precision *
        (1+K₁*(w i^(old.record 1))⁻¹*K₁*(w i^(old.inverseDerivative 1))⁻¹) *
          (K₂*(w i^(new.inverseDerivative 1))⁻¹) := by
      have wPos : 0 < w i := hu.1
      have mulBound : ‖fderiv ℝ (L.output (time i)) (R.dropParameter z)‖ *
          ‖(fderiv ℝ (L.square (time i)) (R.dropParameter z)).inverse‖ ≤
            K₁*(w i^(old.record 1))⁻¹*K₁*(w i^(old.inverseDerivative 1))⁻¹ := by
        rw [mul_assoc (K₁*(w i^(old.record 1))⁻¹)]
        exact mul_le_mul oldRec oldLoss (norm_nonneg _) (by positivity)
      gcongr <;> positivity
    _ ≤ _ := inverse_record_power_cost hu.1 hu.2 hK₁.le hK₃.le hK₁.le hK₂.le depth

set_option maxHeartbeats 6000000 in
/-- The same corrected member has the required inverse-record
accuracy on a power image room fixed before accuracy. Only the
lower member's precision and the replay depth are increased. -/
theorem measured_inverse_of_thickness_at_radius {N trial : ℕ → ℕ} (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1) (records : M.records = R.liftSlots L.records)
    (extra : M.exogenous = R.liftSlots L.exogenous)
    (one : 1 ≤ order) (lowerOne : 1 ≤ lowerOrder)
    (lower : L.Bounds R.referenceWidth lowerOrder old (some precision))
    (upper : M.Bounds (V.hitScale R.ambientReferenceWidth) order new none)
    (corrected : R.Corrected M R.ambientReferenceWidth old new replay)
    (compare : R.Comparisons V R.ambientReferenceWidth N trial order replay)
    (large : old.tangentSource < replay) (enough : precision ≤ replay)
    (depth : accuracy + old.record 1 + old.inverseDerivative 1 + new.inverseDerivative 1 ≤ precision) :
    M.Bounds (V.hitScale R.ambientReferenceWidth) order (new.recordImage (measuredSource old new (N C.shape.length))) (some accuracy) :=
  measured_inverse_of_thickness_from_final calculus thick records extra one lowerOne lower upper corrected
    compare.1 compare.2.1 large enough depth

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem measured_inverse_of_thickness (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1) (records : M.records = R.liftSlots L.records)
    (extra : M.exogenous = R.liftSlots L.exogenous)
    (one : 1 ≤ order) (lowerOne : 1 ≤ lowerOrder)
    (lower : L.Bounds R.referenceWidth lowerOrder old (some precision))
    (upper : M.Bounds (V.hitScale R.ambientReferenceWidth) order new none)
    (corrected : R.Corrected M R.ambientReferenceWidth old new replay)
    (compare : R.Comparisons V R.ambientReferenceWidth (fun _ => pw) (fun _ => pw) order replay)
    (large : old.tangentSource < replay) (enough : precision ≤ replay)
    (depth : accuracy + old.record 1 + old.inverseDerivative 1 + new.inverseDerivative 1 ≤ precision) :
    M.Bounds (V.hitScale R.ambientReferenceWidth) order (new.recordImage (measuredSource old new pw)) (some accuracy) :=
  measured_inverse_of_thickness_at_radius (N := fun _ => pw) (trial := fun _ => pw) calculus thick records extra one lowerOne lower upper corrected compare large enough depth

#print axioms measured_inverse_of_thickness_from_final
#print axioms measured_inverse_of_thickness_at_radius
#print axioms measured_inverse_of_thickness

end Hilbert16.CleanRoom.LiftRequest
