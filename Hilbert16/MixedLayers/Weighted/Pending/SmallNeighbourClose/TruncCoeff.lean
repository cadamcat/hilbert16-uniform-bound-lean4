import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallOptimalReplacement
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.Freeze
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.JointCauchy
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.Trunc
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.SlotShift
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Taylor coefficients of neighbouring truncations at a small-damping band point

At a band point after the bin transition with slots below `5/4` of the slot radius and inverse ratio of bin size, the
Taylor coefficients in the extracted small arguments of the stage-true values of the bins `p` and `p + 1` along a word
differ by at most `M₀ 2^{-Q_p}`: Cauchy estimates in the extracted slots and in the word shifts on a fixed polydisc, on
which the inverse ratio moves by at most `1/16` of its size, of the base-level comparison
`smallNeighbour_trueBase_diff`. Source: `08-mixed.tex:737–768,1130–1135,1166–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

theorem smallNeighbour_analyticOnNhd_mixedOutputJet_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  have h := analyticOnNhd_mixedOutputJet_param (X := Unit) C word (F := fun q => f q.2)
    (U := Set.univ ×ˢ U) (isOpen_univ.prod hU) (fun q hq => (hf q.2 hq.2).comp analyticAt_snd)
  intro x hx
  have hmap : AnalyticAt ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => (((), v) : Unit × _)) x :=
    analyticAt_const.prod analyticAt_id
  exact (h ((), x) ⟨trivial, hx⟩).comp hmap

theorem smallNeighbour_mixedOutputJet_sub_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f g : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun y => f y - g y) word x =
      mixedOutputJet C f word x - mixedOutputJet C g word x := by
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      have hF : AnalyticOnNhd ℂ (mixedOutputJet C (fun y => f y - g y) rest) U :=
        smallNeighbour_analyticOnNhd_mixedOutputJet_on hU _ (hf.sub hg) rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        smallNeighbour_analyticOnNhd_mixedOutputJet_on hU f hf rest
      have hH : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        smallNeighbour_analyticOnNhd_mixedOutputJet_on hU g hg rest
      intro x hx
      let F := mixedOutputJet C (fun y => f y - g y) rest
      let G := mixedOutputJet C f rest
      let H := mixedOutputJet C g rest
      have hnear : F =ᶠ[nhds x] (fun y => G y - H y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hright : HasFDerivAt (fun y => G y - H y)
          (fderiv ℂ G x - fderiv ℂ H x) x :=
        ((hG x hx).differentiableAt.hasFDerivAt).sub (hH x hx).differentiableAt.hasFDerivAt
      have hleft := hright.congr_of_eventuallyEq hnear
      have hderiv : fderiv ℂ F x = fderiv ℂ G x - fderiv ℂ H x := hleft.fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ F x e = fderiv ℂ G x e - fderiv ℂ H x e
      rw [hderiv]
      simp

theorem smallNeighbour_smallTaylorCoeff_sub {p n : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => f z - g z) y β =
      smallTaylorCoeff f y β - smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  have hfun : (fun z => f z - g z) = f - g := by
    funext z
    rfl
  rw [hfun]
  rw [iteratedFDeriv_sub_apply (i := (multiIndexList β).length)
    (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)]
  simp only [ContinuousMultilinearMap.sub_apply, sub_div]

theorem smallNeighbour_smallTaylorCoeff_congr {p n : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hfg : f =ᶠ[𝓝 y] g) (β : Fin p → ℕ) :
    smallTaylorCoeff f y β = smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  rw [(hfg.iteratedFDeriv ℂ (multiIndexList β).length).eq_of_nhds]

/-- Shifted points near a band point (early slots perturbed by at most `r`, clocks and coefficient point shifted by
`‖v‖ < r`, `r` below the fixed radius `c₃`) keep the joint wide rooms of every stage and bin, slots below `7/4` of the
slot radius, and an inverse ratio within `1/16` of the band point's. Source: `08-mixed.tex:664–675,1130–1135`. -/
theorem smallNeighbour_shift_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) (ν : ℝ) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ (r : ℝ), 0 ≤ r → r ≤ c₃ →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ (fastChartData A).ordinaryDomain →
      y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      ∀ (early : Fin (Fintype.card (FastSlotIndex g)) → Prop) [DecidablePred early],
      ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot →
      ∀ x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < r →
      (∀ (s : Bool) (q : ℤ), ((smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2),
          fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
        smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν s q ∨ s = false) ∧
      (∀ t, ‖smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t) t‖ ≤ 7 / 4 * κ.slot) ∧
      fastCoefficientPoint (fastChartData A) y.2 + v.2 ∈
        mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
      ‖smallInverseRatio g (fastExtension D)
          (smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2)‖ ≤
        17 / 16 * ‖smallInverseRatio g (fastExtension D) y‖ := by
  classical
  obtain ⟨Ks, hKs0, hKs⟩ := smallSlotShift_sub_le g ν
  have hslot := κ.slot_pos
  have hslotle := κ.slot_le
  have hcut := κ.cutoff_pos
  set β := mixedContourBase (mixedRoomData S) with hβdef
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  set rpt : ℝ := min G.amplitude (min G.inputRadius G.parameterRadius) / (64 * β) with hrpt
  have hrpt0 : 0 < rpt := by
    have := G.amplitude_positive; have := G.input_positive; have := G.parameter_positive
    positivity
  set T : ℝ := 1 + 2 * Ks * κ.slot with hT
  have hT1 : 1 ≤ T := by have := mul_nonneg hKs0 hslot.le; linarith
  set c₃ : ℝ := min (1 / 2) (min rpt (κ.slot / (512 * T))) with hc₃
  have hc₃0 : 0 < c₃ := lt_min (by norm_num) (lt_min hrpt0 (by positivity))
  refine ⟨c₃, hc₃0, ?_⟩
  intro r hr0 hrc y hord hyb hyslot early _ hinvE x hx2 hxslot v hv
  have hrh : r ≤ 1 / 2 := hrc.trans (min_le_left _ _)
  have hrrpt : r ≤ rpt := hrc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrT : r ≤ κ.slot / (512 * T) := hrc.trans ((min_le_right _ _).trans (min_le_right _ _))
  set zf : Fin (Fintype.card (FastSlotIndex g)) → ℂ := fun t => if early t then x.1 t else y.1 t with hzf
  set z' := smallSlotShift g ν v.1 zf with hz'
  have hv1 : ‖v.1‖ ≤ r := (norm_fst_le v).trans hv.le
  have hv2 : ‖v.2‖ < rpt := ((norm_snd_le v).trans_lt hv).trans_le hrrpt
  have hzfy : ∀ t, ‖zf t - y.1 t‖ ≤ r := by
    intro t
    by_cases ht : early t
    · simp only [hzf, ht, if_true]; exact hxslot t
    · simp only [hzf, ht, if_false, sub_self, norm_zero]; exact hr0
  have hTr : T * r ≤ κ.slot / 512 := by
    calc T * r ≤ T * (κ.slot / (512 * T)) := by gcongr
      _ = κ.slot / 512 := by field_simp
  have hrs : r ≤ κ.slot / 512 := le_trans (le_mul_of_one_le_left hr0 hT1) hTr
  have hzfb : ∀ t, ‖zf t‖ ≤ 2 * κ.slot := by
    intro t
    have h1 := norm_le_norm_add_norm_sub' (zf t) (y.1 t)
    have h2 := hzfy t
    have h3 := hyslot t
    linarith
  have hsh := hKs r (2 * κ.slot) hr0 (hrh.trans (by norm_num)) (by positivity) v.1 zf hv1 hzfb
  have hz'y : ∀ t, ‖z' t - y.1 t‖ ≤ T * r := by
    intro t
    have e : z' t - y.1 t = (z' t - zf t) + (zf t - y.1 t) := by ring
    rw [e]
    calc ‖(z' t - zf t) + (zf t - y.1 t)‖ ≤ Ks * r * (2 * κ.slot) + r := (norm_add_le _ _).trans
          (add_le_add (hsh t) (hzfy t))
      _ = T * r := by rw [hT]; ring
  have hz'b : ∀ t, ‖z' t‖ ≤ 7 / 4 * κ.slot := by
    intro t
    have h1 := norm_le_norm_add_norm_sub' (z' t) (y.1 t)
    have h2 := hz'y t
    have h3 := hyslot t
    linarith
  have hinvz : z' (fastPoleRatio g (fastExtension D)).inverseSlot =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot := by
    rw [hz', smallStage_slotShift_inverse g (fastExtension D) ν v.1 zf]
    simp only [hzf, hinvE, if_false]
  set η : ℝ := T * r / (8 * κ.slot) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 4096 := by
    rw [hη, div_le_iff₀ (by positivity)]
    linarith
  have hθd : ∀ c : Fin 2, ‖(1 + smallTheta g c z') - (1 + smallTheta g c y.1)‖ ≤ η := by
    intro c
    rw [add_sub_add_left_eq_sub]
    exact smallStage_theta_sub_le g κ c z' y.1 hz'y
  have hθy : ∀ c : Fin 2, 1 / 2 ≤ ‖1 + smallTheta g c y.1‖ := by
    intro c
    have := (smallNeighbour_theta_bounds g κ c y.1 (by norm_num : (0 : ℝ) ≤ 5 / 4) hyslot).1
    linarith
  have hyb2 : y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := Metric.ball_subset_closedBall hyb
  obtain ⟨_, _, hU4096⟩ := smallStage_ratioUnit_ball g κ y.2 hyb2
  have hU0 : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hU4096
    linarith
  have hpert := smallStage_quotient_perturb hη0 (by linarith)
    (a := y.1 (fastPoleRatio g (fastExtension D)).inverseSlot)
    (a' := y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) (u := g.ratioUnit (fastExtension D) y.2)
    (u' := g.ratioUnit (fastExtension D) y.2) (by simp; positivity) (by simp; positivity) (hθd 1) (hθd 0) (hθy 1)
    (hθy 0) hU0
  have hhz : smallInverseRatio g (fastExtension D) (z', y.2) =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot * (1 + smallTheta g 1 z') /
        (g.ratioUnit (fastExtension D) y.2 * (1 + smallTheta g 0 z')) := by
    rw [smallStage_inverseRatio_eq]
    simp only
    rw [hinvz]
  rw [← hhz, ← smallStage_inverseRatio_eq g (fastExtension D) y] at hpert
  have hhnorm : ‖smallInverseRatio g (fastExtension D) (z', y.2)‖ ≤
      17 / 16 * ‖smallInverseRatio g (fastExtension D) y‖ := by
    have := norm_le_norm_add_norm_sub' (smallInverseRatio g (fastExtension D) (z', y.2))
      (smallInverseRatio g (fastExtension D) y)
    nlinarith [norm_nonneg (smallInverseRatio g (fastExtension D) y)]
  have hθz : ∀ c : Fin 2, ‖smallTheta g c z'‖ ≤ 1 / 2 := fun c => by
    have h1 := smallStage_theta_le g κ c z' hz'b
    have e : 7 / 4 * κ.slot / (8 * κ.slot) = 7 / 32 := by field_simp; ring
    rw [e] at h1
    linarith
  have hone : ∀ c : Fin 2, 1 + smallTheta g c z' ≠ 0 := by
    intro c h0
    have e : smallTheta g c z' = -1 := by linear_combination h0
    have := hθz c
    rw [e, norm_neg, norm_one] at this
    norm_num at this
  have hcover : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G := κ.coefficient_cover y.2 hyb
  have hpt := smallStage_coefficientRoom_add G hcover hv2
  refine ⟨?_, hz'b, hpt, hhnorm⟩
  intro s q
  cases s with
  | false => exact Or.inr rfl
  | true =>
    left
    refine ⟨hord, hpt, fun t => lt_of_le_of_lt (hz'b t) (by linarith), ?_, ?_, fun h => absurd h (by decide),
      by linarith⟩
    · rw [smallStage_numerator_eq g (fastExtension D) (z', y.2)]
      exact mul_ne_zero hU0 (hone 0)
    · rw [smallStage_denominator_eq g (fastExtension D) (z', y.2)]
      exact hone 1

set_option maxHeartbeats 1600000 in
/-- The shifted values are holomorphic at every point whose shifted point lies in the joint wide room. -/
theorem smallNeighbour_valueShift_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (ν : ℝ) (s : Bool) (p : ℤ)
    (q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S))
    (hord : q.1.2 ∈ (fastChartData A).ordinaryDomain)
    (hmem : ((smallSlotShift g ν q.2.1 q.1.1, q.1.2), fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈
      smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν s p) :
    AnalyticAt ℂ (fun q => smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν s p q.1 q.2) q := by
  have h1 := smallBaseValueAt_analyticOnNhd_joint G g I κ (fastChartData A) ν s p _ hmem
  have h2 := smallValue_shiftPoint_analyticAt g (fastChartData A) ν (q := q) hord
  exact AnalyticAt.comp (f := fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
    ((ℂ × ℂ) × MixedCoefficientPoint S) =>
      ((smallSlotShift g ν z.2.1 z.1.1, z.1.2), fastCoefficientPoint (fastChartData A) z.1.2 + z.2.2)) h1 h2

set_option maxHeartbeats 1600000 in
/-- At a band point in the `5/4` slot rooms whose inverse ratio is of bin size, where the inverse slot is late, the
Taylor coefficients in the early small arguments of the stage-true values of the bins `p` and `p + 1` along a word
differ by `M₀ 2^{-Q_p}`. Source: `08-mixed.tex:737–768,1130–1135,1166–1183`. -/
theorem smallNeighbour_trunc_smallTaylorCoeff {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν)
    (early : Fin (Fintype.card (FastSlotIndex g)) → Prop) [DecidablePred early]
    (hinv : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot) :
    ∀ β : Fin (Fintype.card (FastSlotIndex g)) → ℕ, (∀ t, β t ≠ 0 → early t) →
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      ‖smallInverseRatio g (fastExtension D) y‖ ≤
        65 / 64 * (6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound))) *
          (2 : ℝ) ^ (-p) →
      ‖smallTaylorCoeff (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p) y β -
          smallTaylorCoeff (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true (p + 1)) y β‖ ≤
        M₀ * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by
  classical
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Vclock := (ℂ × ℂ) × MixedCoefficientPoint S
  obtain ⟨Kv, hKv, hval⟩ := smallNeighbour_trueBase_diff g G I κ ν hν
  obtain ⟨c₃, hc₃, hroom⟩ := smallNeighbour_shift_room g G κ ν
  obtain ⟨K₀, hK₀, hCauchy⟩ := fastTaylorFalse_jointCauchy C word
  intro β hβ
  set qorder := word.length + ∑ t, β t with hqorder
  refine ⟨K₀ * Kv / c₃ ^ qorder, by positivity, ?_⟩
  intro p y hord hyb hyslot hh
  set r := c₃ with hr_def
  have hr : 0 < r := hc₃
  let freeze : X → X := fun x => ((fun t => if early t then x.1 t else y.1 t), x.2)
  have hfreeze_y : freeze y = y := by
    apply Prod.ext
    · funext t
      simp [freeze]
    · rfl
  have hfreezeAna : ∀ x : X, AnalyticAt ℂ freeze x := by
    intro x
    have hslot : AnalyticAt ℂ (fun x' : X => fun t => if early t then x'.1 t else y.1 t) x := by
      apply analyticAt_pi_iff.mpr
      intro t
      by_cases ht : early t
      · simp only [ht, ite_true]
        exact ((ContinuousLinearMap.proj t).comp
          (ContinuousLinearMap.fst ℂ (Fin (Fintype.card (FastSlotIndex g)) → ℂ) (ComplexSpace n))).analyticAt x
      · simp only [ht, ite_false]
        exact analyticAt_const
    exact hslot.prod analyticAt_snd
  let Ψ : X × Vclock → X × Vclock := fun q => (freeze q.1, q.2)
  have hΨ : ∀ q : X × Vclock, AnalyticAt ℂ Ψ q := by
    intro q
    have hp1 : AnalyticAt ℂ (fun r : X × Vclock => r.1) q := analyticAt_fst
    have hp2 : AnalyticAt ℂ (fun r : X × Vclock => r.2) q := analyticAt_snd
    exact ((hfreezeAna q.1).comp hp1).prod hp2
  let fF : X × Vclock → ℂ := fun q =>
    smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p (freeze q.1) q.2
  let fT : X × Vclock → ℂ := fun q =>
    smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true (p + 1) (freeze q.1) q.2
  let f : X × Vclock → ℂ := fun q => fF q - fT q
  let V : Set (X × Vclock) := {q | AnalyticAt ℂ fF q ∧ AnalyticAt ℂ fT q}
  have hVopen : IsOpen V := (isOpen_analyticAt ℂ fF).inter (isOpen_analyticAt ℂ fT)
  have hf : AnalyticOnNhd ℂ f V := fun q hq => hq.1.sub hq.2
  -- the joint rooms at the shifted points
  have hJcut : ∀ z : X, ‖smallInverseRatio g (fastExtension D) z‖ ≤
      17 / 16 * ‖smallInverseRatio g (fastExtension D) y‖ →
      (fastGevreyDegree κ.gevrey (p + 1) : ℝ) * ‖smallInverseRatio g (fastExtension D) z‖ ≤
        geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio / 4 := by
    intro z hz
    have hgs := κ.gevrey_small
    have hγ := κ.gevrey_pos
    have hp0 : (0 : ℝ) < 2 ^ p := by positivity
    have h2p : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by rw [zpow_neg, mul_inv_cancel₀ hp0.ne']
    have hRpos : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 := div_pos (g.leading_pos 0) (g.leading_pos 1)
    have hEp := Real.exp_pos (3 * κ.backgroundBound)
    have hEm := Real.exp_pos (-3 * κ.backgroundBound)
    have hEE : Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound) = 1 := by
      rw [← Real.exp_add]; simp
    have hQ : (fastGevreyDegree κ.gevrey (p + 1) : ℝ) ≤ κ.gevrey * (2 * 2 ^ p) := by
      unfold fastGevreyDegree
      have e : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by rw [zpow_add₀ two_ne_zero, zpow_one]; ring
      rw [e]
      exact Nat.floor_le (by positivity)
    have hzz : ‖smallInverseRatio g (fastExtension D) z‖ ≤ 17 / 16 * (65 / 64 *
        (6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p)) :=
      hz.trans (by gcongr)
    have hgcut0 : 0 ≤ geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
      have := (smallNeighbour_gevreyBound_nonneg I ν)
      unfold geometricGevreyCutoff
      exact le_min zero_le_one (by
        have hl := Real.log_neg G.ratio_positive G.ratio_small
        have hr := I.disks.radius_positive
        nlinarith)
    calc (fastGevreyDegree κ.gevrey (p + 1) : ℝ) * ‖smallInverseRatio g (fastExtension D) z‖ ≤
          κ.gevrey * (2 * 2 ^ p) * (17 / 16 * (65 / 64 *
            (6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound))) *
              (2 : ℝ) ^ (-p))) := mul_le_mul hQ hzz (norm_nonneg _) (by positivity)
      _ = 13260 / 1024 * (κ.gevrey * Real.exp (3 * κ.backgroundBound)) /
            (g.leadingCoeff 0 / g.leadingCoeff 1) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) *
            (Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound))⁻¹ := by
          field_simp; ring
      _ ≤ geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio / 4 := by
          rw [h2p, hEE, inv_one, mul_one, mul_one, div_le_iff₀ hRpos]
          nlinarith
  have hboxBound : ∀ x : X, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      ∀ v : Vclock, ‖v‖ < r → (x, v) ∈ V ∧ ‖f (x, v)‖ ≤ Kv * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by
    intro x hxOrd hxSlots v hv
    obtain ⟨hmem, hz'b, hpt, hhn⟩ := hroom r hr.le le_rfl y hord hyb hyslot early hinv x hxOrd hxSlots v hv
    have hfr : freeze x = ((fun t => if early t then x.1 t else y.1 t), y.2) := Prod.ext rfl hxOrd
    have hmemS : ∀ q : ℤ, ((smallSlotShift g ν v.1 (freeze x).1, (freeze x).2),
        fastCoefficientPoint (fastChartData A) (freeze x).2 + v.2) ∈
        smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true q := by
      intro q
      rw [hfr]
      rcases hmem true q with h | h
      · exact h
      · exact absurd h (by decide)
    have hordx : (freeze x).2 ∈ (fastChartData A).ordinaryDomain := by rw [hfr]; exact hord
    have hanaF : AnalyticAt ℂ fF (x, v) := by
      have h1 := smallNeighbour_valueShift_analyticAt g G I κ ν true p (freeze x, v) hordx (hmemS p)
      exact AnalyticAt.comp (f := Ψ) h1 (hΨ (x, v))
    have hanaT : AnalyticAt ℂ fT (x, v) := by
      have h1 := smallNeighbour_valueShift_analyticAt g G I κ ν true (p + 1) (freeze x, v) hordx (hmemS (p + 1))
      exact AnalyticAt.comp (f := Ψ) h1 (hΨ (x, v))
    refine ⟨⟨hanaF, hanaT⟩, ?_⟩
    have hfx : f (x, v) = smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p
          ((smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) -
        smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true (p + 1)
          ((smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) := by
      show smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p (freeze x) v -
        smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true (p + 1) (freeze x) v = _
      rw [hfr]
      rfl
    rw [hfx]
    exact hval p _ _ hz'b hpt (hJcut _ hhn)
  have hcoef := hCauchy (Fintype.card (FastSlotIndex g)) n f V hVopen hf y r _ hr hboxBound β
  -- the jet of the difference is the difference of the frozen values
  have hcenterV : (y, (0 : Vclock)) ∈ V :=
    (hboxBound y rfl (fun t => by simpa using hr.le) 0 (by simpa using hr)).1
  let Vr : Bool → ℤ → Set (X × Vclock) := fun s q =>
    {z | AnalyticAt ℂ (fun z : X × Vclock => smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν s q z.1 z.2) z}
  have hVr : ∀ s q, IsOpen (Vr s q) := fun s q => isOpen_analyticAt ℂ _
  have hcenterR : ∀ q : ℤ, (y, (0 : Vclock)) ∈ Vr true q := by
    intro q
    obtain ⟨hmem, -, -, -⟩ := hroom r hr.le le_rfl y hord hyb hyslot early hinv y rfl
      (fun t => by simpa using hr.le) 0 (by simpa using hr)
    have hfy : (fun t => if early t then y.1 t else y.1 t) = y.1 := by funext t; simp
    rw [hfy] at hmem
    rcases hmem true q with h | h
    · exact smallNeighbour_valueShift_analyticAt g G I κ ν true q (y, 0) hord h
    · exact absurd h (by decide)
  have hparam : ∀ q : ℤ, AnalyticAt ℂ (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true q) y := by
    intro q
    have hp := analyticOnNhd_mixedOutputJet_param C word (hVr true q) (fun z hz => hz)
    have hmap : AnalyticAt ℂ (fun x : X => (x, (0 : Vclock))) y := analyticAt_id.prod analyticAt_const
    exact (hp (y, 0) (hcenterR q)).comp (f := fun x : X => (x, (0 : Vclock))) hmap
  have hValueF := hparam p
  have hValueT := hparam (p + 1)
  have hValueFf : AnalyticAt ℂ (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p
      (freeze x)) y := by
    have := hValueF
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hValueTf : AnalyticAt ℂ (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true (p + 1)
      (freeze x)) y := by
    have := hValueT
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hjet_eq : (fun x : X => mixedOutputJet C (fun v => f (x, v)) word 0) =ᶠ[𝓝 y]
      (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p (freeze x) -
        smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true (p + 1) (freeze x)) := by
    have hnb : ∀ᶠ x in 𝓝 y, (x, (0 : Vclock)) ∈ V := by
      have hc : Continuous (fun x : X => (x, (0 : Vclock))) := continuous_id.prodMk continuous_const
      exact hc.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hcenterV)
    filter_upwards [hnb] with x hx
    let Ux : Set Vclock := {v | (x, v) ∈ V}
    have hUx : IsOpen Ux := hVopen.preimage (continuous_const.prodMk continuous_id)
    have hFx : AnalyticOnNhd ℂ (fun v => fF (x, v)) Ux := fun v hv =>
      hv.1.comp (analyticAt_const.prod analyticAt_id)
    have hTx : AnalyticOnNhd ℂ (fun v => fT (x, v)) Ux := fun v hv =>
      hv.2.comp (analyticAt_const.prod analyticAt_id)
    exact smallNeighbour_mixedOutputJet_sub_on (C := C) hUx (fun v => fF (x, v)) (fun v => fT (x, v)) hFx hTx word 0 hx
  rw [smallNeighbour_smallTaylorCoeff_congr hjet_eq β, smallNeighbour_smallTaylorCoeff_sub hValueFf hValueTf β]
    at hcoef
  have hfrF := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early _
    (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p) y β hβ hValueF
  have hfrT := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early _
    (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true (p + 1)) y β hβ hValueT
  change smallTaylorCoeff (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p
    (freeze x)) y β = _ at hfrF
  change smallTaylorCoeff (fun x => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true (p + 1)
    (freeze x)) y β = _ at hfrT
  rw [hfrF, hfrT] at hcoef
  refine hcoef.trans (le_of_eq ?_)
  ring

end Hilbert16.MixedLayers
