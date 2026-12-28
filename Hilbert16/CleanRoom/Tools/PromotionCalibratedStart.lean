import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PrefixBounds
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
import Hilbert16.CleanRoom.Tools.PromotionCalibrationOnSlice
import Hilbert16.CleanRoom.Tools.PromotionLogRoom
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.EliminationNormalization.LeadingNormalization
/-! # Calibration from the actual physical reference and its power room

Reference records are read at the completed active hit. When the
exogenous values are fixed, the measured error lies inside the
already chosen power room of the physical ambient reference.
Integrating the logarithmic derivative on that slice gives the
required arbitrary calibration accuracy. Source:
`05-elimination.tex:120–131,383–401,636–673,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k e r pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

/-- The selected ambient hit and its reference anchor have the same
original independent free entries. -/
theorem ambientHit_fixed_reference_free (hits : C.Hits) :
    ∀ᶠ a in atTop, R.ambientHit a ∈ frozenSlice R.retention.free I.anchors.point (R.referenceIndex a) := by
  filter_upwards [R.project_ambient_hit hits,R.referenceIndex_strictMono.tendsto_atTop.eventually R.starts.project_anchors] with a hx hy
  intro j
  have eq := congrFun (hx.trans hy.symm) (Fin.natAdd X.n j)
  change R.retention.project (R.ambientHit a) (Fin.natAdd X.n j) =
    R.retention.project (I.anchors.point (R.referenceIndex a)) (Fin.natAdd X.n j) at eq
  simpa only [Retention.project,Fin.append_right] using eq

set_option maxHeartbeats 3200000 in
/-- A logarithmic calibration room chosen at the ambient reference
pays any sufficiently accurate measured record discrepancy. -/
theorem calibrated_of_start_room (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {b' : Space l} {p : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b' p ξ)
    (hits : C.Hits) (kept : L.ExogenousAnchorsKept)
    (ref : NumericalWidth) (hwidth : ∀ᶠ a in atTop, ref.value a = R.width.current I (I.anchors.point (R.referenceIndex a)))
    (physical : ∀ᶠ a in atTop, R.physicalWidth (R.referenceIndex a) = lateralSign p.sign * ref.value a)
    (form : R.width.logRemainder I) (power : 1 ≤ pw)
    (room : R.startSegment.HitRoom I R.startSegment.earlier (R.width.current I ∘ I.anchors.point) pw)
    {precision accuracy : ℕ} (large : accuracy+1 < precision) (far : pw < precision)
    (error : L.RecordError ref.value (fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)) precision) :
    R.Calibrated ∧ R.CalibratedAt accuracy := by
  let ρ := R.width.current I ∘ I.anchors.point
  let B := R.startSegment
  let φ := Real.log ∘ R.width.current I
  obtain ⟨c,hc,domain,jet⟩ := B.start_log_width_room calculus R.regular form power room
  have start : B.atStart = id := I.inputAt_self B.earlier
  have scale : B.hitScale ρ = ρ := by rw [Segment.hitScale,Endpoint.indexAt_refl B.earlier,Function.comp_id]
  let S := region I.anchors.point ρ pw (frozenSlice R.retention.free I.anchors.point) c
  have eq (a : ℕ) : B.boxAt I (B.atStart (I.anchors.point a)) (c * B.hitScale ρ a ^ pw) = S a := by
    have read := B.hitSlice_eq B.earlier rfl a
    change {x | B.freezeAt I (B.atStart (I.anchors.point a)) x = x} =
      frozenSlice (fun j => Fin.cast rfl (B.retention.free j)) (B.atStart ∘ I.anchors.point) a at read
    rw [start,Function.id_comp] at read
    rw [start,scale,id_eq]
    change {x | dist x (I.anchors.point a) < c * ρ a^pw ∧ B.freezeAt I (I.anchors.point a) x = x} = _
    ext x
    have fix := Set.ext_iff.mp read x
    exact and_congr_right (fun _ => fix)
  have domain' : ∀ᶠ a in atTop, S a ⊆ I.field.core.realDomain := domain.mono fun a h => (eq a) ▸ h
  have jet' : LogJetBound S ρ 1 φ := by
    have e : (fun a => B.boxAt I (B.atStart (I.anchors.point a)) (c*B.hitScale ρ a^pw)) = S := funext eq
    rwa [e,scale] at jet
  let T := fun a => S (R.referenceIndex a)
  have jets : LogJetBound T ref.value 1 φ := by
    obtain ⟨K,hK,N,ev⟩ := jet'
    refine ⟨K,hK,N,?_⟩
    filter_upwards [R.referenceIndex_strictMono.tendsto_atTop.eventually ev,hwidth] with a ha hw y hy j lo high
    have h := ha y hy j lo high
    simpa only [← hw,ρ,Function.comp_apply] using h
  obtain ⟨K,hK,shift⟩ := R.ambientHit_error_of_exogenous_kept hits kept error
  have small : Tendsto (fun a => K * ref.value a^(precision-pw)) atTop (𝓝 0) := by
    have h := (ref.tends_zero.pow (precision-pw)).const_mul K
    simpa only [zero_pow (by omega : precision-pw ≠ 0),mul_zero] using h
  have endpoints : ∀ᶠ a in atTop, Convex ℝ (T a) ∧ I.anchors.point (R.referenceIndex a) ∈ T a ∧ R.ambientHit a ∈ T a := by
    filter_upwards [hwidth,shift,small.eventually (gt_mem_nhds hc),R.ambientHit_fixed_reference_free hits] with a hw hd hs hf
    have hr := ref.positive a
    change ref.value a = ρ (R.referenceIndex a) at hw
    have rad : 0 < c * ρ (R.referenceIndex a)^pw := by rw [← hw]; positivity
    refine ⟨(convex_ball _ _).inter (frozenSlice_convex _ _ _),⟨mem_ball_self rad,fun _ => rfl⟩,⟨?_,hf⟩⟩
    apply mem_ball.mpr
    rw [← hw]
    calc dist (R.ambientHit a) (I.anchors.point (R.referenceIndex a)) ≤ K*ref.value a^precision := hd
      _ = (K*ref.value a^(precision-pw))*ref.value a^pw := by rw [mul_assoc,← pow_add]; congr 2; omega
      _ < c*ref.value a^pw := mul_lt_mul_of_pos_right hs (pow_pos hr _)
  have diff : ∀ᶠ a in atTop, ∀ y ∈ T a, DifferentiableAt ℝ φ y := by
    obtain ⟨d,v,formEq⟩ := Width.log_current_affine form
    filter_upwards [R.referenceIndex_strictMono.tendsto_atTop.eventually domain'] with a ha y hy
    have inside := ha hy
    have scaleDiff (j : Fin I.m) : DifferentiableAt ℝ (fun y => I.field.scale y j) y := by
      apply (Hilbert16.EliminationNormalization.scaleComponent_analyticOnNhd I.field j y inside).differentiableAt.congr_of_eventuallyEq
      filter_upwards [I.field.core.realDomain_open.mem_nhds inside] with x hx
      exact congrFun (RealPacketField.scale_eq_real I.field x hx) j
    rw [show φ = Real.log ∘ R.width.current I from rfl,formEq]
    exact ((DifferentiableAt.fun_sum fun j _ => (differentiableAt_apply (Fin.castAdd I.k j) y).const_mul (v j)).const_add d).neg.add
      (DifferentiableAt.fun_sum fun j _ => (scaleDiff j).const_mul (R.width.exponent j)).neg
  have gap := LogJetBound.power_record_error_on_room hK.le large ref.positive ref.tends_zero jets diff endpoints shift
  apply R.calibrated_of_eventual_power_log_error mode ref.value accuracy ref.positive ref.tends_zero
    (R.hitScale_limits calculus).1 physical
  filter_upwards [gap,hwidth] with a ha hw
  change |Real.log (R.hitScale a) - Real.log (ref.value a)| ≤ _
  rw [show Real.log (ref.value a) = φ (I.anchors.point (R.referenceIndex a)) from congrArg Real.log hw]
  have eqHit : R.hitScale a = R.width.current I (R.ambientHit a) := by rw [LiftRequest.hitScale,mode,Transverse.power,pow_one]
  rw [eqHit]
  exact ha

#print axioms ambientHit_fixed_reference_free
#print axioms calibrated_of_start_room

end Hilbert16.CleanRoom.LiftRequest
