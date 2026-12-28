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
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.PowerRecordOnSlice
import Hilbert16.CleanRoom.Tools.PromotionCalibratedStart
import Hilbert16.CleanRoom.Tools.PromotionCalibrationOnSlice
import Hilbert16.CleanRoom.Tools.PromotionLogRoom
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.CleanRoom.Tools.PromotionSelectedLogRoom
import Hilbert16.EliminationNormalization.LeadingNormalization
/-! # Calibration at the selected completed references

The reference width is the physical transverse absolute value.
The selected record error and fixed exogenous coordinates place
the actual corrected point inside its prescribed power room.
The logarithmic bound transfers the reference calibration to
any fixed requested accuracy. Source:
`05-elimination.tex:120–131,383–401,636–673,838–861`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Set Filter Metric Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J E : Endpoint source} {C : Segment Y J E} {L : Layout C e r} (R : LiftRequest X I L)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The selected reference room and the arbitrary-precision
measured discrepancy give the required physical promotion
calibration, on the actual same completed-hit clock. -/
theorem calibrated_of_selected_reference_room (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b' p ξ)
    (hits : C.Hits) (kept : L.ExogenousAnchorsKept)
    (ref : NumericalWidth) (hwidth : ∀ᶠ a in atTop, ref.value a = R.base (R.referenceIndex a))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * ref.value a)
    (form : R.width.logRemainder I) {pw : ℕ} (power : 1 ≤ pw)
    (room : RoomIn (I.anchors.point ∘ R.referenceIndex) ref.value pw
      (frozenSlice R.retention.free (I.anchors.point ∘ R.referenceIndex)) I.field.core.realDomain)
    {precision accuracy : ℕ} (large : accuracy+1 < precision) (far : pw < precision)
    (error : L.RecordError ref.value (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) precision) :
    R.Calibrated ∧ R.CalibratedAt accuracy := by
  let x := I.anchors.point ∘ R.referenceIndex
  let ρ := R.base ∘ R.referenceIndex
  let slice := frozenSlice R.retention.free x
  let φ := Real.log ∘ R.width.current I
  have eq (c : ℝ) (a : ℕ) (hw : ref.value a = ρ a) :
      region x ρ pw slice c a = region x ref.value pw slice c a := by
    simp only [region,hw]
  have room' : RoomIn x ρ pw slice I.field.core.realDomain := by
    obtain ⟨c,hc,inside⟩ := room
    refine ⟨c,hc,?_⟩
    filter_upwards [inside,hwidth] with a ha hw y hy
    exact ha ((eq c a hw) ▸ hy)
  obtain ⟨c,hc,domain,logJets⟩ := R.log_room_on_reference calculus form power room'
  let S := region x ref.value pw slice c
  have inside : ∀ᶠ a in atTop, S a ⊆ I.field.core.realDomain := by
    filter_upwards [domain,hwidth] with a ha hw y hy
    exact ha ((eq c a hw).symm ▸ hy)
  have jets : LogJetBound S ref.value 1 φ := by
    obtain ⟨K,hK,N,ev⟩ := logJets
    refine ⟨K,hK,N,?_⟩
    filter_upwards [ev,hwidth] with a ha hw y hy j lo high
    have read := ha y ((eq c a hw).symm ▸ hy) j lo high
    change ‖iteratedFDeriv ℝ j φ y‖ ≤ K * (1 + |Real.log (ρ a)|)^N at read
    have hw' : ref.value a = ρ a := hw
    rwa [← hw'] at read
  obtain ⟨K,hK,shift⟩ := R.ambientHit_error_of_exogenous_kept hits kept error
  have small : Tendsto (fun a => K * ref.value a^(precision-pw)) atTop (𝓝 0) := by
    have h := (ref.tends_zero.pow (precision-pw)).const_mul K
    simpa only [zero_pow (by omega : precision-pw ≠ 0),mul_zero] using h
  have endpoints : ∀ᶠ a in atTop, Convex ℝ (S a) ∧ x a ∈ S a ∧ R.ambientHit a ∈ S a := by
    filter_upwards [shift,small.eventually (gt_mem_nhds hc),R.ambientHit_fixed_reference_free hits] with a hd hs hf
    have hr := ref.positive a
    have rad : 0 < c * ref.value a^pw := by positivity
    refine ⟨(convex_ball _ _).inter (frozenSlice_convex _ _ _),⟨mem_ball_self rad,fun _ => rfl⟩,⟨?_,hf⟩⟩
    apply mem_ball.mpr
    calc dist (R.ambientHit a) (x a) ≤ K*ref.value a^precision := hd
      _ = (K*ref.value a^(precision-pw))*ref.value a^pw := by rw [mul_assoc,← pow_add]; congr 2; omega
      _ < c*ref.value a^pw := mul_lt_mul_of_pos_right hs (pow_pos hr _)
  have diff : ∀ᶠ a in atTop, ∀ y ∈ S a, DifferentiableAt ℝ φ y := by
    obtain ⟨d,v,formEq⟩ := Width.log_current_affine form
    filter_upwards [inside] with a ha y hy
    have domain := ha hy
    have scaleDiff (j : Fin I.m) : DifferentiableAt ℝ (fun z => I.field.scale z j) y := by
      apply (Hilbert16.EliminationNormalization.scaleComponent_analyticOnNhd I.field j y domain).differentiableAt.congr_of_eventuallyEq
      filter_upwards [I.field.core.realDomain_open.mem_nhds domain] with z hz
      exact congrFun (RealPacketField.scale_eq_real I.field z hz) j
    rw [show φ = Real.log ∘ R.width.current I from rfl,formEq]
    exact ((DifferentiableAt.fun_sum fun j _ => (differentiableAt_apply (Fin.castAdd I.k j) y).const_mul (v j)).const_add d).neg.add
      (DifferentiableAt.fun_sum fun j _ => (scaleDiff j).const_mul (R.width.exponent j)).neg
  have gap := LogJetBound.power_record_error_on_room hK.le large ref.positive ref.tends_zero jets diff endpoints shift
  apply R.calibrated_of_eventual_power_log_error mode ref.value accuracy ref.positive ref.tends_zero
    (R.hitScale_limits calculus).1 physical
  filter_upwards [gap,hwidth] with a ha hw
  change |Real.log (R.hitScale a) - Real.log (ref.value a)| ≤ _
  rw [show Real.log (ref.value a) = φ (x a) from congrArg Real.log hw]
  have eqHit : R.hitScale a = R.width.current I (R.ambientHit a) := by rw [LiftRequest.hitScale,mode,Transverse.power,pow_one]
  rw [eqHit]
  exact ha

#print axioms calibrated_of_selected_reference_room

end Hilbert16.CleanRoom.LiftRequest
