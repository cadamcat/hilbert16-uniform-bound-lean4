import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorDisks
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonPacketFamily
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourFamily
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Native angular controls for an exact ordinary family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type}

/-- The gap lower bound pays every fixed speed-gap threshold on the
same actual contour. Source: `02-flags.tex:366–387,581–619`. -/
theorem angularGeometry_speedGap_diverges {P : FreePath F} (G : AngularGeometry P) {i j : Fin m}
    (ordered : i < j) : Tendsto (fun u => P.rate i u - P.rate j u) atTop atTop := by
  refine tendsto_atTop.2 fun level => ?_
  filter_upwards [tendsto_atTop.1 (G.gap_diverges i j ordered) (level * G.constant),
    eventually_gt_atTop G.commonStart] with u gap past
  have atRoom : (G.room true i).start < u := (G.common_start true i).trans_lt past
  exact ((le_div_iff₀ G.constant_positive).mpr gap).trans (G.real_gap_bounds true i i j u atRoom ordered).1

/-- An exact ordinary family on its original strip supplies the
ordinary part of the native tests. The retained free rows supply cap
control and the new geometry supplies the numerical comparisons, which are those of the old
family.
Source: `02-flags.tex:305–322,366–387,470–493`;
`04-calculus.tex:46–77,751–812`. -/
theorem nativeTests_controlled_with_threshold (old : ControlledPacketTests F b₁ R₁ ι)
    (E : FlagChartExtension C) (O : ControlledFamily ι n b R.jetOrder)
    (T : ι → PacketTest F n b R) (B : ι → Fin m → ControlledBackground R.taylorOrder)
    (identity : ∀ i, (T i).ordinary = O.test i)
    {stripWidth : ℝ} (widthPositive : 0 < stripWidth)
    (scope : ∀ i, (T i).ordinary.domain = interpolationStrip stripWidth)
    (halfWidth : ∀ i, (T i).ordinary.halfWidth = stripWidth)
    {Jbound slope : ℝ} (Jpositive : 0 < Jbound)
    (ordinaryBound : ∀ i j a, a ≤ R.jetOrder → ∀ u : ℝ,
      ‖realJet a (fun v => ((O.test i).real_reference v j : ℂ)) u‖ ≤ Jbound)
    (derivative : ∀ i z, z ∈ (T i).ordinary.domain → ‖deriv (T i).ordinary.value z‖ ≤ slope)
    (anchor : ∀ i, (T i).path.anchor = (old.test i).path.anchor)
    (window : ∀ i, (old.test i).workingAnchor - R₁.backstep ≤ (T i).workingAnchor - R.backstep)
    (rules : ∀ i, FollowsFreeRules (T i).path)
    (free : ∀ i l, (T i).path.referenceLog (F.freeNode l) = (old.test i).path.referenceLog (F.freeNode l))
    (rooms : ∀ i, ChartTestRooms E (T i))
    (width : ∀ i sign j z, z ∈ ((T i).geometry.room sign j).domain → |z.im| < stripWidth / 2)
    {constant bound : ℝ} {power buffer : ℕ} (error : VanishingModulus)
    (geometry : ∀ i, (T i).geometry.constant ≤ constant ∧ (T i).geometry.polylogPower ≤ power ∧
      (T i).geometry.bufferPower ≤ buffer ∧ ∀ u, (T i).workingAnchor - R.backstep ≤ u →
        (T i).geometry.error.value u ≤ error.value u)
    (background : ∀ i l, (B i l).reference = (fun t => ((T i).path.referenceBackground t l : ℂ)) ∧
      (B i l).domain = {z | |z.im| < stripWidth / 2} ∧ (B i l).constant ≤ bound ∧
      (B i l).value = fun z => E.background ((T i).ordinary.value z) l) :
    ∃ A : ControlledPacketTests F b R ι, A.test = T ∧ CommonFar A A.threshold ∧
      ∀ e ∈ A.threshold.comparisons, e ∈ old.threshold.comparisons := by
  classical
  let H : RateThreshold m := ⟨old.threshold.comparisons.filter (fun e => decide (RateGapExpression e.1))⟩
  have allowed (e : RateExpression m × ℝ) (mem : e ∈ H.comparisons) : RateGapExpression e.1 :=
    of_decide_eq_true (List.mem_filter.mp mem).2
  have listed (e : RateExpression m) (gap : RateGapExpression e) : ∃ t ∈ H.comparisons, t.1 = e := by
    obtain ⟨t, seen, eq⟩ := gap.mem_threshold old
    exact ⟨t, List.mem_filter.mpr ⟨seen, decide_eq_true (eq ▸ gap)⟩, eq.symm⟩
  have strip (i : ι) (z : ℂ) (_ : (T i).geometry.commonStart < z.re)
      (_ : (T i).workingAnchor - R.backstep ≤ z.re)
      (h : |z.im| < (T i).ordinary.halfWidth) : z ∈ (T i).ordinary.domain := by
    rw [scope i]
    rw [halfWidth i] at h
    exact h
  have roomWidth (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (hit : z ∈ ((T i).geometry.room sign j).domain) :
      |z.im| < (T i).ordinary.halfWidth := by
    rw [halfWidth i]
    exact (width i sign j z hit).trans (by linarith [widthPositive])
  let commonBound := max Jbound (max constant bound)
  have disks (i : ι) (sign : Bool) (j : Fin m) (u v : ℝ)
      (hit : (u : ℂ) + Complex.I * v ∈ ((T i).geometry.room sign j).domain) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (w : ℂ) (hw : w ∈ Metric.closedBall ((u : ℂ) + (t : ℂ) * (Complex.I * v)) (stripWidth / 4)) :
      w ∈ (T i).ordinary.domain ∧ ‖deriv (T i).ordinary.value w‖ ≤ max slope 0 := by
    have height : |v| < stripWidth / 2 := by simpa using width i sign j _ hit
    have center : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
    have close := (Complex.abs_im_le_norm (w - ((u : ℂ) + (t : ℂ) * (Complex.I * v)))).trans
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)
    rw [Complex.sub_im, center] at close
    have small : |t * v| ≤ |v| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have total := abs_sub_abs_le_abs_sub w.im (t * v)
    have inside : w ∈ (T i).ordinary.domain := by
      rw [scope i]
      change |w.im| < stripWidth
      linarith only [height, close, small, total, widthPositive]
    exact ⟨inside, (derivative i w inside).trans (le_max_left _ _)⟩
  refine ⟨{
    test := T
    ordinary_forward_strip := strip
    ordinary_room_width := roomWidth
    startFloor := R.backstep
    start_floor := fun i sign j _ => by
      rw [(T i).geometry.common_start sign j, (T i).geometry_backstep]
      exact sub_le_sub_right (T i).working_anchor_after_tuning _
    anchorFloor := old.anchorFloor
    anchor_floor := fun i => by rw [anchor i]; exact old.anchor_floor i
    polylogBound := power
    polylog_bound := fun i => (geometry i).2.1
    bufferBound := buffer
    buffer_bound := fun i => (geometry i).2.2.1
    free_rules := rules
    cap_control := ?_
    commonBound := commonBound
    commonBound_positive := Jpositive.trans_le (le_max_left _ _)
    smallJets := fun _ => ⟨O.smallJetModulus, O.modulus_nonnegative, O.modulus_zero⟩
    threshold := H
    logarithm_comparisons := fun i => listed _ (Or.inl ⟨i, rfl⟩)
    speed_comparisons := fun i => listed _ (Or.inr (Or.inl ⟨i, rfl⟩))
    gap_comparisons := fun i j ordered => listed _ (Or.inr (Or.inr (Or.inl ⟨i, j, ordered, rfl⟩)))
    speed_gap_comparisons := fun i j ordered => listed _ (Or.inr (Or.inr (Or.inr ⟨i, j, ordered, rfl⟩)))
    comparisons_diverge := ?_
    ordinary_jet_bound := fun i j a ha u _ _ => by
      rw [identity i]
      exact (ordinaryBound i j a ha u).trans (le_max_left _ _)
    positive_jet_small := fun _ i j a positive ha u hz _ _ => by
      rw [identity i] at hz ⊢
      exact O.jet_bound i j a positive ha u hz
    backgroundControl := fun i _ _ l => B i l
    background_domain := fun i sign j l z hit => by
      rw [(background i l).2.1]
      exact width i sign j z hit.1
    background_value := fun i sign j l z hz => by
      rw [(background i l).2.2.2]
      exact (rooms i).1 sign j z hz l |>.symm
    background_reference := fun i _ _ l u => congrFun (background i l).1 u
    background_bound := fun i _ _ l => (background i l).2.2.1.trans ((le_max_right _ _).trans (le_max_right _ _))
    geometry_bound := fun i => (geometry i).1.trans ((le_max_left _ _).trans (le_max_right _ _))
    geometry_error := error
    geometry_error_bound := fun i => (geometry i).2.2.2
    individual_return := fun W openW germ i => by
      rw [identity i]
      exact O.individual_return W openW germ i
    ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound T H buffer (fun i => (geometry i).2.2.1)
      slope (fun i _ _ z hz _ _ => derivative i z ((T i).room_ordinary_range hz).1)
    ordinary_room_drift := OrdinaryRoomDrift.of_strip_deriv T slope strip roomWidth
      (fun i z hz _ _ => derivative i z hz)
    ordinary_derivative_taylor := OrdinaryDerivativeTaylor.of_derivativeDisks _ _ R.taylorOrder
      (by positivity) (le_max_right slope 0) (fun i sign j u v hit t ht w hw => disks i sign j u v hit t ht w hw) },
    rfl, allowed, fun e mem => (List.mem_filter.mp mem).1⟩
  · intro d e c next order child run ε positive
    obtain ⟨s, paid⟩ := old.cap_control d e c next order child run ε positive
    obtain ⟨l, rfl⟩ := run e le_rfl order.le
    obtain ⟨g, rfl⟩ := run c order.le le_rfl
    refine ⟨s, fun i u after ready => ?_⟩
    have logE := free i l
    have logC := free i g
    have rateE : (T i).path.rate (F.freeNode l) u = (old.test i).path.rate (F.freeNode l) u :=
      congrArg (fun f : ℝ → ℝ => deriv f u) logE
    have rateC : (T i).path.rate (F.freeNode g) u = (old.test i).path.rate (F.freeNode g) u :=
      congrArg (fun f : ℝ → ℝ => deriv f u) logC
    rw [logE, logC, rateE, rateC]
    exact paid i u after ((window i).trans ready)
  · rintro i ⟨e, value⟩ mem
    have shape : RateGapExpression e := allowed (e, value) mem
    rcases shape with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, l, ordered, rfl⟩ | ⟨j, l, ordered, rfl⟩
    · exact (T i).geometry.reference_diverges j
    · exact (T i).geometry.rate_diverges j
    · simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg] using (T i).geometry.gap_diverges j l ordered
    · simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg] using
        angularGeometry_speedGap_diverges (T i).geometry ordered

/-- An exact ordinary family on its original strip supplies the
ordinary part of the native tests. The retained free rows supply cap
control and the new geometry supplies the numerical comparisons.
Source: `02-flags.tex:305–322,366–387,470–493`;
`04-calculus.tex:46–77,751–812`. -/
theorem nativeTests_controlled_of_ordinaryFamily (old : ControlledPacketTests F b₁ R₁ ι)
    (E : FlagChartExtension C) (O : ControlledFamily ι n b R.jetOrder)
    (T : ι → PacketTest F n b R) (B : ι → Fin m → ControlledBackground R.taylorOrder)
    (identity : ∀ i, (T i).ordinary = O.test i)
    {stripWidth : ℝ} (widthPositive : 0 < stripWidth)
    (scope : ∀ i, (T i).ordinary.domain = interpolationStrip stripWidth)
    (halfWidth : ∀ i, (T i).ordinary.halfWidth = stripWidth)
    {Jbound slope : ℝ} (Jpositive : 0 < Jbound)
    (ordinaryBound : ∀ i j a, a ≤ R.jetOrder → ∀ u : ℝ,
      ‖realJet a (fun v => ((O.test i).real_reference v j : ℂ)) u‖ ≤ Jbound)
    (derivative : ∀ i z, z ∈ (T i).ordinary.domain → ‖deriv (T i).ordinary.value z‖ ≤ slope)
    (anchor : ∀ i, (T i).path.anchor = (old.test i).path.anchor)
    (window : ∀ i, (old.test i).workingAnchor - R₁.backstep ≤ (T i).workingAnchor - R.backstep)
    (rules : ∀ i, FollowsFreeRules (T i).path)
    (free : ∀ i l, (T i).path.referenceLog (F.freeNode l) = (old.test i).path.referenceLog (F.freeNode l))
    (rooms : ∀ i, ChartTestRooms E (T i))
    (width : ∀ i sign j z, z ∈ ((T i).geometry.room sign j).domain → |z.im| < stripWidth / 2)
    {constant bound : ℝ} {power buffer : ℕ} (error : VanishingModulus)
    (geometry : ∀ i, (T i).geometry.constant ≤ constant ∧ (T i).geometry.polylogPower ≤ power ∧
      (T i).geometry.bufferPower ≤ buffer ∧ ∀ u, (T i).workingAnchor - R.backstep ≤ u →
        (T i).geometry.error.value u ≤ error.value u)
    (background : ∀ i l, (B i l).reference = (fun t => ((T i).path.referenceBackground t l : ℂ)) ∧
      (B i l).domain = {z | |z.im| < stripWidth / 2} ∧ (B i l).constant ≤ bound ∧
      (B i l).value = fun z => E.background ((T i).ordinary.value z) l) :
    ∃ A : ControlledPacketTests F b R ι, A.test = T ∧ CommonFar A A.threshold := by
  obtain ⟨A, same, common, _⟩ := nativeTests_controlled_with_threshold old E O T B identity widthPositive scope halfWidth Jpositive ordinaryBound derivative anchor window
      rules free rooms width error geometry background
  exact ⟨A, same, common⟩

#print axioms angularGeometry_speedGap_diverges
#print axioms nativeTests_controlled_of_ordinaryFamily

end Hilbert16.CleanRoom
