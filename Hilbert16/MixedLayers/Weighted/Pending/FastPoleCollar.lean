import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleSlope
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# The sweeps on an active exceptional entering collar
-/

noncomputable section

namespace Hilbert16.MixedLayers

set_option maxHeartbeats 1600000

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ## Elementary estimates for the active collar -/

/-- Beyond a fixed point the seventh power is dominated by the half-exponential. -/
private theorem eventually_pow_seven_le_exp_half :
    ∃ F₀ : ℝ, ∀ y : ℝ, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2) := by
  have hpoly : Tendsto (fun t : ℝ => t ^ 7 * Real.exp (-t)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
  have hdiv : Tendsto (fun y : ℝ => y / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hc := hpoly.comp hdiv
  have hcc : Tendsto (fun y : ℝ => (2 : ℝ) ^ 7 * ((y / 2) ^ 7 * Real.exp (-(y / 2))))
      atTop (nhds ((2 : ℝ) ^ 7 * 0)) := hc.const_mul _
  rw [mul_zero] at hcc
  have hsmall : ∀ᶠ y : ℝ in atTop,
      (2 : ℝ) ^ 7 * ((y / 2) ^ 7 * Real.exp (-(y / 2))) ≤ (1 / (2 : ℝ) ^ 7) :=
    hcc.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hsmall
  refine ⟨max y₀ 0, fun y hy => ?_⟩
  have hy' : y₀ ≤ y := (le_max_left _ _).trans hy
  have h := hy₀ y hy'
  have hkey : y ^ 7 * Real.exp (-(y / 2)) ≤ 1 / (2 : ℝ) ^ 7 := by
    have e : (2 : ℝ) ^ 7 * ((y / 2) ^ 7 * Real.exp (-(y / 2))) =
        y ^ 7 * Real.exp (-(y / 2)) := by
      rw [div_pow]
      field_simp
    rwa [e] at h
  have hpos : 0 < Real.exp (y / 2) := Real.exp_pos _
  have hexp : Real.exp (-(y / 2)) = (Real.exp (y / 2))⁻¹ := Real.exp_neg _
  rw [hexp, ← div_eq_mul_inv, div_le_iff₀ hpos] at hkey
  have hc1 : (1 / (2 : ℝ) ^ 7) ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num
  linarith

/-- An active exceptional constant dominates the owning logarithm: the premise
`exp f / f ^ (K + 3) < D`, with `f` past a fixed point and `K + 3 ≤ 7`, forces
`exp (f/2) < D` and hence `exp f ≤ D ^ 2` and `f ≤ 2 D`. -/
private theorem exceptional_controls_owner {f D K F₀ : ℝ} (hf1 : 1 ≤ f) (hF₀ : F₀ ≤ f)
    (hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2)) (hK : K + 3 ≤ 7)
    (hD : Real.exp f / Real.rpow f (K + 3) < D) :
    Real.exp (f / 2) < D ∧ Real.exp f ≤ D ^ 2 ∧ f ≤ 2 * D := by
  have hrpos : 0 < Real.rpow f (K + 3) := Real.rpow_pos_of_pos (by linarith) _
  have hr7 : Real.rpow f (K + 3) ≤ f ^ 7 := by
    have := Real.rpow_le_rpow_of_exponent_le hf1 hK
    simpa [Real.rpow_natCast] using this
  have hDpos : 0 < D := lt_of_le_of_lt (div_nonneg (Real.exp_pos f).le hrpos.le) hD
  have h1 : Real.exp f < D * Real.exp (f / 2) := by
    rw [div_lt_iff₀ hrpos] at hD
    calc Real.exp f < D * Real.rpow f (K + 3) := hD
      _ ≤ D * f ^ 7 := mul_le_mul_of_nonneg_left hr7 hDpos.le
      _ ≤ D * Real.exp (f / 2) := mul_le_mul_of_nonneg_left (hF₀7 f hF₀) hDpos.le
  have hsplit : Real.exp f = Real.exp (f / 2) * Real.exp (f / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (f / 2) < D := by
    rw [hsplit] at h1
    exact lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le
  refine ⟨h2, ?_, ?_⟩
  · rw [hsplit, sq]
    exact mul_le_mul h2.le h2.le (Real.exp_pos _).le hDpos.le
  · have h3 : f / 2 < Real.log D := by
      rw [Real.lt_log_iff_exp_lt hDpos]; exact h2
    have h4 := Real.log_le_sub_one_of_pos hDpos
    linarith

/-- A reference logarithm increases strictly on the closed real ray. -/
private theorem referenceLog_strictMonoOn {P : FreePath F} (G : AngularGeometry P) (i : Fin m) :
    StrictMonoOn (P.referenceLog i) (Ici G.commonStart) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (P.referenceLog_smooth i).continuous.continuousOn
  · intro u hu
    have hu' : G.commonStart < u := by simpa only [interior_Ici, mem_Ioi] using hu
    exact G.rates_positive true i u (by rwa [G.common_start])

/-- The increments of a later reference logarithm are bounded by those of an
earlier one on a forward subinterval of the ray. -/
private theorem referenceLog_increment_le_of_le {P : FreePath F} (G : AngularGeometry P)
    {i l : Fin m} (hil : i ≤ l) {u v : ℝ} (hu : G.commonStart ≤ u) (huv : u ≤ v) :
    P.referenceLog l v - P.referenceLog l u ≤ P.referenceLog i v - P.referenceLog i u := by
  rcases eq_or_lt_of_le hil with rfl | hlt
  · exact le_rfl
  · have hmono : MonotoneOn (fun s => P.referenceLog i s - P.referenceLog l s) (Ici G.commonStart) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact ((P.referenceLog_smooth i).continuous.sub
          (P.referenceLog_smooth l).continuous).continuousOn
      · exact (((P.referenceLog_smooth i).differentiable (by simp)).sub
          ((P.referenceLog_smooth l).differentiable (by simp))).differentiableOn
      · intro s hs
        have hs' : G.commonStart < s := by simpa only [interior_Ici, mem_Ioi] using hs
        have hd := ((P.referenceLog_smooth i).differentiable (by simp) s).hasDerivAt.sub
          ((P.referenceLog_smooth l).differentiable (by simp) s).hasDerivAt
        change 0 ≤ deriv (P.referenceLog i - P.referenceLog l) s
        rw [hd.deriv]
        have hrr : P.rate l s < P.rate i s :=
          G.real_rate_order true i i l s (by rwa [G.common_start]) hlt
        have hri : P.rate i s = deriv (P.referenceLog i) s := rfl
        have hrl : P.rate l s = deriv (P.referenceLog l) s := rfl
        linarith
    have := hmono (show u ∈ Ici G.commonStart from hu)
      (show v ∈ Ici G.commonStart from hu.trans huv) huv
    linarith

/-- The logged gap of two ordered reference logarithms increases on the ray. -/
private theorem referenceLog_gap_monotoneOn {P : FreePath F} (G : AngularGeometry P)
    {i l : Fin m} (hil : i < l) :
    MonotoneOn (fun s => P.referenceLog i s - P.referenceLog l s) (Ici G.commonStart) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact ((P.referenceLog_smooth i).continuous.sub
      (P.referenceLog_smooth l).continuous).continuousOn
  · exact (((P.referenceLog_smooth i).differentiable (by simp)).sub
      ((P.referenceLog_smooth l).differentiable (by simp))).differentiableOn
  · intro s hs
    have hs' : G.commonStart < s := by simpa only [interior_Ici, mem_Ioi] using hs
    have hd := ((P.referenceLog_smooth i).differentiable (by simp) s).hasDerivAt.sub
      ((P.referenceLog_smooth l).differentiable (by simp) s).hasDerivAt
    change 0 ≤ deriv (P.referenceLog i - P.referenceLog l) s
    rw [hd.deriv]
    have hrr : P.rate l s < P.rate i s :=
      G.real_rate_order true i i l s (by rwa [G.common_start]) hil
    have hri : P.rate i s = deriv (P.referenceLog i) s := rfl
    have hrl : P.rate l s = deriv (P.referenceLog l) s := rfl
    linarith

/-- Each comparison of a chart threshold is monotone in the clock on the closed
real ray: reference logarithms increase, and so do the logged gaps. -/
private theorem chartComparison_monotoneOn {P : FreePath F} (G : AngularGeometry P)
    {e : RateExpression m × ℝ}
    (he : ChartComparison e) :
    MonotoneOn (fun u => e.1.eval P u) (Ici G.commonStart) := by
  rcases he with ⟨i, hi⟩ | ⟨i, l, hil, hi⟩
  · rw [hi]
    exact (referenceLog_strictMonoOn G i).monotoneOn
  · rw [hi]
    have hbase := referenceLog_gap_monotoneOn G (P := P) hil
    intro a ha b hb hab
    have := hbase ha hb hab
    simp only [RateExpression.eval, neg_one_mul]
    linarith

/-! ## Mean value bounds on a real segment -/

/-- Mean value bound on a real segment. -/
private theorem abs_sub_le_of_abs_deriv_le_uIcc {f : ℝ → ℝ} {V u t : ℝ} (hf : Differentiable ℝ f)
    (hV : ∀ s ∈ uIcc u t, |deriv f s| ≤ V) : |f t - f u| ≤ V * |t - u| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f)
    (s := uIcc u t) (fun s _ => (hf s).hasDerivAt.hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hV s hs) (convex_uIcc u t)
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using this

/-- A lower bound for the derivative gives a lower bound for the change. -/
private theorem mul_abs_sub_le_of_le_deriv {F : ℝ → ℝ} {s0 m u t : ℝ} (hF : Differentiable ℝ F)
    (hm : ∀ s, s0 < s → m ≤ deriv F s) (hm0 : 0 ≤ m) (hu : s0 ≤ u) (ht : s0 ≤ t) :
    m * |t - u| ≤ |F t - F u| := by
  rcases lt_trichotomy u t with h | h | h
  · obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_slope F h
      (hF.continuous.continuousOn) (hF.differentiableOn)
    have hξm := hm ξ (by linarith [hξ.1])
    have hpos : 0 < t - u := sub_pos.mpr h
    have hstep : m * (t - u) ≤ deriv F ξ * (t - u) :=
      mul_le_mul_of_nonneg_right hξm hpos.le
    rw [heq] at hstep
    have hcancel : (F t - F u) / (t - u) * (t - u) = F t - F u :=
      div_mul_cancel₀ _ hpos.ne'
    rw [hcancel] at hstep
    have hnn : 0 ≤ m * (t - u) := mul_nonneg hm0 hpos.le
    rw [abs_of_pos hpos, abs_of_nonneg (le_trans hnn hstep)]
    linarith
  · subst h; simp
  · obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_slope F h
      (hF.continuous.continuousOn) (hF.differentiableOn)
    have hξm := hm ξ (by linarith [hξ.1])
    have hpos : 0 < u - t := sub_pos.mpr h
    have hstep : m * (u - t) ≤ deriv F ξ * (u - t) :=
      mul_le_mul_of_nonneg_right hξm hpos.le
    rw [heq] at hstep
    have hcancel : (F u - F t) / (u - t) * (u - t) = F u - F t :=
      div_mul_cancel₀ _ hpos.ne'
    rw [hcancel] at hstep
    have hnn : 0 ≤ m * (u - t) := mul_nonneg hm0 hpos.le
    rw [abs_sub_comm t u, abs_sub_comm (F t) (F u), abs_of_pos hpos,
      abs_of_nonneg (le_trans hnn hstep)]
    linarith

/-- Mean value bound on a real segment from pointwise differentiability. -/
private theorem abs_sub_le_of_abs_derivWithin_le {f : ℝ → ℝ} {V u t : ℝ}
    (hd : ∀ s ∈ uIcc u t, DifferentiableAt ℝ f s)
    (hV : ∀ s ∈ uIcc u t, |deriv f s| ≤ V) : |f t - f u| ≤ V * |t - u| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f)
    (s := uIcc u t) (fun s hs => ((hd s hs).hasDerivAt).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hV s hs) (convex_uIcc u t)
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using this

/-- The logarithm of a later band moves by at most a fixed amount on a segment
where the preceding band's logarithm does. -/
private theorem referenceLog_le_add_of_window {P : FreePath F} (G : AngularGeometry P)
    {p j : Fin m} (hpj : p ≤ j) {u u' bound : ℝ} (hu : G.commonStart < u) (hu' : G.commonStart < u')
    (hbound : 0 ≤ bound)
    (hwin : |P.referenceLog p u' - P.referenceLog p u| ≤ bound) :
    ∀ s ∈ uIcc u u', P.referenceLog j s ≤ P.referenceLog j u + bound := by
  have hmono : MonotoneOn (P.referenceLog j) (Ici G.commonStart) :=
    (referenceLog_strictMonoOn G j).monotoneOn
  intro s hs
  have hs_le : s ≤ max u u' := by
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2.trans (le_max_right _ _)
    · exact h2.trans (le_max_left _ _)
  have hs_ge : G.commonStart ≤ s := by
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hu.le.trans h1
    · exact hu'.le.trans h1
  have hmax_mem : max u u' ∈ Ici G.commonStart := hu.le.trans (le_max_left _ _)
  have hu_le_max : P.referenceLog j s ≤ P.referenceLog j (max u u') :=
    hmono hs_ge hmax_mem hs_le
  have hstep : P.referenceLog j (max u u') ≤ P.referenceLog j u + bound := by
    rcases le_total u' u with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]
      have hinc := referenceLog_increment_le_of_le G hpj hu.le h
      have hnonneg : 0 ≤ P.referenceLog p u' - P.referenceLog p u := by
        have := (referenceLog_strictMonoOn G p).monotoneOn hu.le
          (hu'.le) h
        linarith
      have : P.referenceLog j u' - P.referenceLog j u ≤
          |P.referenceLog p u' - P.referenceLog p u| :=
        le_trans hinc (le_abs_self _)
      linarith
  linarith

/-- A polynomial weight times a decaying exponential is eventually below any
positive number. -/
private theorem eventually_poly_decay (N : ℕ) (K eta : ℝ) (heta : 0 < eta) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → K * ((1 + D) ^ N * Real.exp (-D)) ≤ eta := by
  have hpoly : Tendsto (fun t : ℝ => t ^ N * Real.exp (-t)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
  have hshift : Tendsto (fun D : ℝ => D + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_id
  have h := (hpoly.comp hshift).const_mul (K * Real.exp 1)
  rw [mul_zero] at h
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (h.eventually (Iic_mem_nhds heta))
  refine ⟨max D₀ 1, fun D hD => ?_⟩
  have h1 : D₀ ≤ D := (le_max_left _ _).trans hD
  have hD1 : 1 ≤ D := (le_max_right _ _).trans hD
  have hb := hD₀ D h1
  have hpos : 0 < Real.exp D := Real.exp_pos D
  have e1 : Real.exp (-D) = Real.exp 1 * Real.exp (-(D + 1)) := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : (1 + D) ^ N * Real.exp (-D) = Real.exp 1 * ((D + 1) ^ N * Real.exp (-(D + 1))) := by
    rw [e1]; ring
  rw [e2]
  calc K * (Real.exp 1 * ((D + 1) ^ N * Real.exp (-(D + 1))))
      = K * Real.exp 1 * ((D + 1) ^ N * Real.exp (-(D + 1))) := by ring
    _ ≤ eta := hb


/-! ## The sharp polynomial bound on the owning scale -/

/-- The active exceptional constant controls the owning scale polynomially:
`exp f ≤ 2^7 (1 + D)^8`. -/
private theorem exp_owner_le_poly {f D K F₀ : ℝ} (hf1 : 1 ≤ f) (hF₀ : F₀ ≤ f)
    (hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2)) (hK : K + 3 ≤ 7)
    (hD : Real.exp f / Real.rpow f (K + 3) < D) :
    Real.exp f ≤ (2 : ℝ) ^ 7 * (1 + D) ^ 8 := by
  obtain ⟨hDhalf, -, -⟩ := exceptional_controls_owner hf1 hF₀ hF₀7 hK hD
  have hrpos : 0 < Real.rpow f (K + 3) := Real.rpow_pos_of_pos (by linarith) _
  have hr7 : Real.rpow f (K + 3) ≤ f ^ 7 := by
    have := Real.rpow_le_rpow_of_exponent_le hf1 hK
    simpa [Real.rpow_natCast] using this
  have hDpos : 0 < D := lt_of_le_of_lt (div_nonneg (Real.exp_pos f).le hrpos.le) hD
  have hDgt1 : 1 < D := lt_of_le_of_lt (Real.one_le_exp (by linarith : (0 : ℝ) ≤ f / 2)) hDhalf
  have hf2 : f < 2 * Real.log D := by
    have := (Real.lt_log_iff_exp_lt hDpos).mpr hDhalf
    linarith
  have hlogD : Real.log D ≤ D := Real.log_le_self hDpos.le
  have hlogDpos : 0 < Real.log D := Real.log_pos hDgt1
  have hexp : Real.exp f < D * Real.rpow f (K + 3) := by
    rw [div_lt_iff₀ hrpos] at hD; exact hD
  have hf7 : f ^ 7 ≤ (2 * Real.log D) ^ 7 := pow_le_pow_left₀ (by linarith) hf2.le 7
  have hlog7 : (2 * Real.log D) ^ 7 ≤ (2 * D) ^ 7 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hD8 : D * (2 * D) ^ 7 ≤ (2 : ℝ) ^ 7 * (1 + D) ^ 8 := by
    have e : D * (2 * D) ^ 7 = (2 : ℝ) ^ 7 * D ^ 8 := by rw [mul_pow]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by linarith)
    linarith
  have hfD : f ≤ 2 * D := by linarith [hlogD]
  calc Real.exp f ≤ D * Real.rpow f (K + 3) := hexp.le
    _ ≤ D * f ^ 7 := by gcongr
    _ ≤ D * (2 * Real.log D) ^ 7 := by gcongr
    _ ≤ D * (2 * D) ^ 7 := by gcongr
    _ ≤ (2 : ℝ) ^ 7 * (1 + D) ^ 8 := hD8

/-- The exponential of a fixed multiple of the window logarithm is polynomial in
the exceptional constant. -/
private theorem exp_log_window_le_poly (C1 D : ℝ) (hC1 : 0 ≤ C1) (hD : 1 ≤ D) :
    Real.exp (C1 * Real.log (2 + D)) ≤ (3 : ℝ) ^ ⌈C1⌉₊ * (1 + D) ^ ⌈C1⌉₊ := by
  have hpos : 0 < 2 + D := by linarith
  have hone : 1 ≤ 2 + D := by linarith
  have hrw : Real.exp (C1 * Real.log (2 + D)) = (2 + D) ^ C1 := by
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  rw [hrw]
  have step1 : (2 + D) ^ C1 ≤ (2 + D) ^ (⌈C1⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hone (Nat.le_ceil C1)
  have step2 : (2 + D) ^ (⌈C1⌉₊ : ℝ) ≤ (3 * (1 + D)) ^ ⌈C1⌉₊ := by
    rw [Real.rpow_natCast]
    apply pow_le_pow_left₀ (by linarith)
    linarith
  calc (2 + D) ^ C1 ≤ (2 + D) ^ (⌈C1⌉₊ : ℝ) := step1
    _ ≤ (3 * (1 + D)) ^ ⌈C1⌉₊ := step2
    _ = (3 : ℝ) ^ ⌈C1⌉₊ * (1 + D) ^ ⌈C1⌉₊ := by rw [mul_pow]

/-- Readiness of a chart threshold propagates forward from the segment ends. -/
private theorem ready_of_min_le {P : FreePath F} (G : AngularGeometry P) {H : RateThreshold m}
    (hH : ∀ e ∈ H.comparisons, ChartComparison e) {u u' v : ℝ}
    (hu : G.commonStart < u) (hu' : G.commonStart < u')
    (hv : min u u' ≤ v) (h1 : H.Ready P u) (h2 : H.Ready P u') : H.Ready P v := by
  have hvC : G.commonStart < v := lt_of_lt_of_le (lt_min hu hu') hv
  intro e he
  have hmono := chartComparison_monotoneOn (P := P) G (hH e he)
  rcases le_total u u' with h | h
  · have hmin : min u u' = u := min_eq_left h
    rw [hmin] at hv
    exact le_trans (h1 e he) (hmono (le_of_lt hu) (le_of_lt hvC) hv)
  · have hmin : min u u' = u' := min_eq_right h
    rw [hmin] at hv
    exact le_trans (h2 e he) (hmono (le_of_lt hu') (le_of_lt hvC) hv)

/-! ## The two polynomial bounds on the segment -/

/-- The owning scale is polynomial in the exceptional constant on the segment. -/
private theorem scale_poly_bound {L Lu E Cw : ℝ}
    (hCw : 0 ≤ Cw) (hE : 1 ≤ E) (hL : L ≤ Lu + Cw * Real.log (2 + E))
    (hLu : Real.exp Lu ≤ E ^ 2) :
    Real.exp L ≤ (3 : ℝ) ^ ⌈Cw⌉₊ * (1 + E) ^ ⌈Cw⌉₊ * E ^ 2 := by
  have hexp : Real.exp (Cw * Real.log (2 + E)) ≤ (3 : ℝ) ^ ⌈Cw⌉₊ * (1 + E) ^ ⌈Cw⌉₊ :=
    exp_log_window_le_poly Cw E hCw hE
  have hbase : Real.exp L ≤ Real.exp Lu * Real.exp (Cw * Real.log (2 + E)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hL
  calc Real.exp L ≤ Real.exp Lu * Real.exp (Cw * Real.log (2 + E)) := hbase
    _ ≤ E ^ 2 * ((3 : ℝ) ^ ⌈Cw⌉₊ * (1 + E) ^ ⌈Cw⌉₊) := by
        apply mul_le_mul hLu hexp (by positivity) (by positivity)
    _ = (3 : ℝ) ^ ⌈Cw⌉₊ * (1 + E) ^ ⌈Cw⌉₊ * E ^ 2 := by ring

/-- The owning rate is polynomial in the exceptional constant on the segment. -/
private theorem rate_poly_bound {L Lu E Cw M Mb : ℝ} {pw P : ℕ}
    (hCw : 0 ≤ Cw) (hE : 2 ≤ E) (hPw : P ≤ pw) (hM : M ≤ Mb) (hM0 : 0 < M)
    (hL : L ≤ Lu + Cw * Real.log (2 + E)) (hLu : Lu ≤ 2 * E) (hL1 : 1 ≤ L) :
    M * L * (1 + Real.log L) ^ P ≤ Mb * (1 + E) ^ (pw + 1) * (Cw + 3) ^ (pw + 1) := by
  have hlog2E : Real.log (2 + E) ≤ E := by
    have h1 : Real.log (2 + E) ≤ Real.log (2 * E) := by
      apply Real.log_le_log (by linarith); linarith
    have h2 : Real.log (2 * E) = Real.log 2 + Real.log E :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h4 : Real.log E ≤ E - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hprod : Cw * Real.log (2 + E) ≤ Cw * E :=
    mul_le_mul_of_nonneg_left hlog2E hCw
  have hle : L ≤ Cw * E + 2 * E := by linarith
  have hLpos : 0 < L := by linarith
  have hlogle : 1 + Real.log L ≤ L + 1 := by
    have := Real.log_le_sub_one_of_pos hLpos; linarith
  have hLE : L + 1 ≤ (1 + E) * (Cw + 3) := by
    have hR : (1 + E) * (Cw + 3) = Cw + 3 + E * Cw + 3 * E := by ring
    rw [hR]; nlinarith [hle, hCw, hE]
  have hbase0 : 0 ≤ L + 1 := by linarith
  have hlog0 : 0 ≤ 1 + Real.log L := by
    have := Real.log_nonneg hL1; linarith
  have hlog1 : 1 ≤ 1 + Real.log L := by
    have := Real.log_nonneg hL1; linarith
  have hp1 : (1 + Real.log L) ^ P ≤ (L + 1) ^ pw := by
    calc (1 + Real.log L) ^ P ≤ (1 + Real.log L) ^ pw := pow_le_pow_right₀ hlog1 hPw
      _ ≤ (L + 1) ^ pw := pow_le_pow_left₀ hlog0 hlogle pw
  have h2 : M * L ≤ M * (L + 1) := by nlinarith
  have hstep : M * L * (1 + Real.log L) ^ P ≤ M * (L + 1) * (L + 1) ^ pw := by
    apply mul_le_mul h2 hp1 (by positivity) (by nlinarith)
  have h3 : M * (L + 1) * (L + 1) ^ pw = M * (L + 1) ^ (pw + 1) := by
    rw [pow_succ]; ring
  have hpow : (L + 1) ^ (pw + 1) ≤ ((1 + E) * (Cw + 3)) ^ (pw + 1) :=
    pow_le_pow_left₀ hbase0 hLE _
  have h4 : M * (L + 1) ^ (pw + 1) ≤ Mb * ((1 + E) * (Cw + 3)) ^ (pw + 1) :=
    mul_le_mul hM hpow (by positivity) (by linarith)
  have h5 : Mb * ((1 + E) * (Cw + 3)) ^ (pw + 1) =
      Mb * (1 + E) ^ (pw + 1) * (Cw + 3) ^ (pw + 1) := by rw [mul_pow]; ring
  linarith [hstep, h3, h4, h5]

/-! ## The collar estimate -/

/-- On an active exceptional entering collar every real sweep changes by less than any prescribed amount over the entering window after the common start of the rooms, beyond common thresholds and with one choice for the finite list. Source: `08-mixed.tex:636–644,1529–1534`; `02-flags.tex:901–916`. -/
theorem fastPreChart_pole_collar (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 1 < j →
        j ≤ g.ratioNode →
          ∀ (W : PacketRequest m n k b),
            2 + fastExtraWeight g ≤ W.minimumSideWeight →
              ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (floor : ℝ) (eta : ℝ),
                0 < eta →
                  ∃ (H : RateThreshold m),
                    (∀ e ∈ H.comparisons, ChartComparison e) ∧
                      ∀ (T : PacketTest F n b W),
                        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                          -floor ≤ T.path.anchor →
                          (∀ sign (i : Fin m), 0 < i.val →
                            T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
                          ∀ (i : Fin (fastPoleLattices S ν).count) (u u' : ℝ),
                            T.geometry.commonStart < u →
                              T.geometry.commonStart < u' →
                                H.Ready T.path u →
                                  H.Ready T.path u' →
                                    T.path.scale j u /
                                          (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) <
                                        T.path.enteringExceptional j →
                                      |T.path.referenceLog
                                                ⟨j.val - 1,
                                                  lt_of_le_of_lt (Nat.sub_le j.val (1)) j.isLt⟩
                                                u' -
                                              T.path.referenceLog
                                                ⟨j.val - 1,
                                                  lt_of_le_of_lt (Nat.sub_le j.val (1)) j.isLt⟩
                                                u| ≤
                                          W.collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
                                        |(fastPoleLattices S ν).multiple i *
                                                ((fastPoleRatio g (fastExtension D)).value
                                                    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                                                      (T.input (Complex.ofReal u')))).re -
                                              (fastPoleLattices S ν).multiple i *
                                                ((fastPoleRatio g (fastExtension D)).value
                                                    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                                                      (T.input (Complex.ofReal u)))).re| ≤
                                          eta := by
  classical
  intro ν hν j hjlead hjratio W hW M pw εm floor eta heta
  obtain ⟨Cd, hCd0, Hs, hHs, hslope⟩ :=
    fastPreChart_pole_slope h g Φ κ ν hν j hjlead hjratio W hW M pw εm
  obtain ⟨F₁, hF₁⟩ := eventually_pow_seven_le_exp_half
  set Cw : ℝ := W.collarWindowConstant with hCw_def
  have hCw0 : 0 < Cw := W.collarWindowConstant_positive
  set kCw : ℕ := ⌈Cw⌉₊ with hkCw_def
  set N : ℕ := kCw + pw + 5 with hN_def
  -- the numerical constant, chosen before the threshold
  set Mb : ℝ := |M| + 1 with hMb_def
  have hMb0 : 0 < Mb := by rw [hMb_def]; positivity
  have hMbM : M ≤ Mb := by rw [hMb_def]; linarith [le_abs_self M]
  have hCb0 : 0 < max 1 (Real.exp floor) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCbpos : 0 ≤ max 1 (Real.exp floor) := hCb0.le
  have hp3 : (0 : ℝ) ≤ (Cw + 3) ^ (pw + 1) := pow_nonneg (by linarith) _
  have h3k : (0 : ℝ) ≤ (3 : ℝ) ^ kCw := pow_nonneg (by norm_num) _
  have hA0 : 0 ≤ Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCd0 h3k) hMb0.le) hp3
  set Wfac : ℝ := 2 * Cw * Mb * max 1 (Real.exp floor) with hWfac_def
  set Kgrow : ℝ := Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1) with hKgrow_def
  set Kfin : ℝ := Kgrow * Wfac with hKfin_def
  have hB0 : 0 ≤ Wfac := by
    rw [hWfac_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCw0.le) hMb0.le) hCbpos
  have hKgrow0 : 0 ≤ Kgrow := by rw [hKgrow_def]; exact hA0
  have hKfin0 : 0 ≤ Kfin := by rw [hKfin_def]; positivity
  have hcoef_le_Kgrow : Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1) ≤ Kgrow := by
    rw [hKgrow_def]
  obtain ⟨D₀, hD₀⟩ := eventually_poly_decay (N + 1) Kfin eta heta
  set D₁ : ℝ := max (max D₀ 1) (max (|M| + 1) 2) with hD₁_def
  have hD₁1 : (1 : ℝ) ≤ D₁ := by
    have h1 : (1 : ℝ) ≤ max D₀ 1 := le_max_right _ _
    exact h1.trans (le_max_left _ _)
  have hD₁M : |M| + 1 ≤ D₁ := by
    have h1 : |M| + 1 ≤ max (|M| + 1) 2 := le_max_left _ _
    exact h1.trans (le_max_right _ _)
  have hD₁2 : (2 : ℝ) ≤ D₁ := by
    have h1 : (2:ℝ) ≤ max (|M| + 1) 2 := le_max_right _ _
    exact h1.trans (le_max_right _ _)
  have hD₁D : D₀ ≤ D₁ := (le_max_left _ _).trans (le_max_left _ _)
  set tB : ℝ := max F₁ (2 * Real.log D₁ + 2) with htB_def
  have htBF : F₁ ≤ tB := by rw [htB_def]; exact le_max_left _ _
  have htB2 : 2 * Real.log D₁ + 2 ≤ tB := by rw [htB_def]; exact le_max_right _ _
  refine ⟨thresholdJoin Hs ⟨[(RateExpression.logarithm j, tB)]⟩, ?_, ?_⟩
  · refine thresholdJoin_comparisons hHs ?_
    intro e he
    have he' : e = (RateExpression.logarithm j, tB) := by simpa using he
    left
    exact ⟨j, congrArg Prod.fst he'⟩
  intro T hT hfloor hstartfloor i u u' hu hu' hready hready' hactive hwin
  have hC := hT.testControls
  have hconstM : T.geometry.constant ≤ M := hC.1
  have hMbC : T.geometry.constant ≤ Mb := le_trans hconstM (by rw [hMb_def]; linarith [le_abs_self M])
  have hbufpow : T.geometry.bufferPower ≤ pw := hC.2.1
  have hpoly : T.geometry.polylogPower ≤ pw := hC.2.2.1
  have hCpos := T.geometry.constant_positive
  have hMpos : 0 < M := lt_of_lt_of_le hCpos hconstM
  have hreadyS0 : Hs.Ready T.path u := fun e he => hready e (List.mem_append_left _ he)
  have hreadyS0' : Hs.Ready T.path u' := fun e he => hready' e (List.mem_append_left _ he)
  have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hjlead
  set p : Fin m := ⟨j.val - 1, by omega⟩ with hp_def
  have hpval : p.val = j.val - 1 := rfl
  have hpj : p ≤ j := by rw [Fin.le_def]; omega
  have hsegready : ∀ v : ℝ, min u u' ≤ v → Hs.Ready T.path v :=
    fun v hv => ready_of_min_le T.geometry hHs hu hu' hv hreadyS0 hreadyS0'
  have hF₀7 : ∀ y : ℝ, F₁ ≤ y → y ^ 7 ≤ Real.exp (y / 2) := hF₁
  have hK7 : T.geometry.sidePower + 3 ≤ 7 := by linarith [T.geometry.sidePower_upper]
  have hroom : ∀ v : ℝ, T.geometry.commonStart < v → (T.geometry.room true j).start < v := by
    intro v hv; rw [T.geometry.common_start true j]; exact hv
  have hroomp : ∀ v : ℝ, T.geometry.commonStart < v → (T.geometry.room true p).start < v := by
    intro v hv; rw [T.geometry.common_start true p]; exact hv
  have hreadyB : tB ≤ T.path.referenceLog j u := by
    have hh := hready (RateExpression.logarithm j, tB)
      (List.mem_append_right _ (List.mem_singleton_self _))
    change tB ≤ T.path.referenceLog j u at hh
    exact hh
  have hFu : F₁ ≤ T.path.referenceLog j u := le_trans htBF hreadyB
  have hlogD1 : Real.log D₁ ≤ T.path.referenceLog j u := by
    have hlog0 : 0 ≤ Real.log D₁ := Real.log_nonneg hD₁1
    linarith [htB2, hreadyB]
  have hscaleu : T.path.scale j u = Real.exp (T.path.referenceLog j u) := rfl
  have hfu1 : 1 ≤ T.path.referenceLog j u := by
    have := Real.log_nonneg hD₁1; linarith
  have hDact : Real.exp (T.path.referenceLog j u) /
      (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) <
      T.path.enteringExceptional j := by
    rw [← hscaleu]; exact hactive
  obtain ⟨hDhalf, hDexp, hDf⟩ := exceptional_controls_owner hfu1 hFu hF₀7 hK7 hDact
  have hD₂ : D₁ ≤ T.path.enteringExceptional j := by
    have hrpow_le : (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) ≤
        T.path.referenceLog j u ^ 7 := by
      have := Real.rpow_le_rpow_of_exponent_le hfu1 hK7
      simpa [Real.rpow_natCast] using this
    have hrpow_pos : 0 < (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hq : Real.exp (T.path.referenceLog j u / 2) ≤
        Real.exp (T.path.referenceLog j u) /
          (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3) := by
      apply (le_div_iff₀ hrpow_pos).mpr
      calc Real.exp (T.path.referenceLog j u / 2) *
            (T.path.referenceLog j u).rpow (T.geometry.sidePower + 3)
          ≤ Real.exp (T.path.referenceLog j u / 2) * T.path.referenceLog j u ^ 7 := by gcongr
        _ ≤ Real.exp (T.path.referenceLog j u / 2) * Real.exp (T.path.referenceLog j u / 2) := by
            gcongr
            exact hF₀7 _ hFu
        _ = Real.exp (T.path.referenceLog j u) := by rw [← Real.exp_add]; ring_nf
    have hexpD1 : D₁ ≤ Real.exp (T.path.referenceLog j u / 2) := by
      calc D₁ = Real.exp (Real.log D₁) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (T.path.referenceLog j u / 2) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans hexpD1 (le_trans hq hDact.le)
  have hDconst : T.geometry.constant < T.path.enteringExceptional j := by
    have h1 : T.geometry.constant < |M| + 1 := by have := le_abs_self M; linarith
    have h2 : T.geometry.constant < D₁ := lt_of_lt_of_le h1 hD₁M
    exact lt_of_lt_of_le h2 hD₂
  set E : ℝ := T.path.enteringExceptional j with hE_def
  have hE1 : 1 ≤ E := le_trans hD₁1 hD₂
  have hE2 : 2 ≤ E := le_trans hD₁2 hD₂
  have hEpos : 0 < E := lt_of_lt_of_le one_pos hE1
  have hlogE0 : 0 ≤ Real.log (2 + E) := Real.log_nonneg (by linarith)
  have hbound0 : 0 ≤ Cw * Real.log (2 + E) := mul_nonneg hCw0.le hlogE0
  have hw : |T.path.referenceLog p u' - T.path.referenceLog p u| ≤ Cw * Real.log (2 + E) := by
    simpa [hE_def, hp_def] using hwin
  have hspeedlower : ∀ s : ℝ, T.geometry.commonStart < s →
      Real.exp E * Real.exp (-floor) / T.geometry.constant ≤ T.path.rate p s := by
    intro s hs
    have hel := T.geometry.exceptional_large_speed true j hjpos s (hroom s hs) hDconst
    have hpidx : (⟨j.val - 1, by omega⟩ : Fin m) = p := rfl
    have hpstart : (T.geometry.room true p).start < s := by
      rw [T.geometry.common_start true p]; exact hs
    have hbase : T.path.anchor - floor ≤ T.geometry.commonStart := by
      have := hstartfloor true j hjpos
      rwa [T.geometry.common_start true j] at this
    have hexp : Real.exp (-floor) ≤ Real.exp (s - T.path.anchor) := by
      apply Real.exp_le_exp.mpr; linarith
    calc Real.exp E * Real.exp (-floor) / T.geometry.constant
        ≤ Real.exp E * Real.exp (s - T.path.anchor) / T.geometry.constant := by gcongr
      _ = Real.exp (T.path.enteringExceptional j) * Real.exp (s - T.path.anchor) /
            T.geometry.constant := by rw [hE_def]
      _ ≤ T.path.rate p s := by simpa [hpidx] using hel
  have hwidth : |u' - u| ≤ 2 * Cw * Real.log (2 + E) * Mb * max 1 (Real.exp floor) *
      Real.exp (-E) := by
    have hexpE : Real.exp E * Real.exp (-E) = 1 := by rw [← Real.exp_add]; simp
    have hexpf : Real.exp floor * Real.exp (-floor) = 1 := by rw [← Real.exp_add]; simp
    have hrefp : Differentiable ℝ (T.path.referenceLog p) :=
      (T.path.referenceLog_smooth p).differentiable (by simp)
    have hm0 : 0 ≤ Real.exp E * Real.exp (-floor) / T.geometry.constant := by positivity
    have h := mul_abs_sub_le_of_le_deriv hrefp hspeedlower hm0 hu.le hu'.le
    have hmain : Real.exp E * Real.exp (-floor) / T.geometry.constant * |u' - u| ≤
        Cw * Real.log (2 + E) := by
      calc _ ≤ |T.path.referenceLog p u' - T.path.referenceLog p u| := h
        _ ≤ Cw * Real.log (2 + E) := hw
    -- transfer the bound to the width
    have hc0 : 0 < T.geometry.constant := hCpos
    have hMbge : T.geometry.constant ≤ Mb := le_trans hconstM (by rw [hMb_def]; linarith [le_abs_self M])
    have hstep : |u' - u| ≤ (Cw * Real.log (2 + E)) *
        (T.geometry.constant * Real.exp floor * Real.exp (-E)) := by
      have hid : (Real.exp E * Real.exp (-floor) / T.geometry.constant) *
          (T.geometry.constant * Real.exp floor * Real.exp (-E)) = 1 := by
        field_simp
        calc Real.exp E * Real.exp (-floor) * Real.exp floor * Real.exp (-E)
            = (Real.exp E * Real.exp (-E)) * (Real.exp floor * Real.exp (-floor)) := by ring
          _ = 1 := by rw [hexpE, hexpf, mul_one]
      calc |u' - u| = |u' - u| * ((Real.exp E * Real.exp (-floor) / T.geometry.constant) *
              (T.geometry.constant * Real.exp floor * Real.exp (-E))) := by rw [hid, mul_one]
        _ = (Real.exp E * Real.exp (-floor) / T.geometry.constant * |u' - u|) *
              (T.geometry.constant * Real.exp floor * Real.exp (-E)) := by ring
        _ ≤ (Cw * Real.log (2 + E)) * (T.geometry.constant * Real.exp floor * Real.exp (-E)) := by
            apply mul_le_mul_of_nonneg_right hmain
            positivity
    -- swap the owner constant for Mb and 2
    have hconsole : T.geometry.constant * Real.exp floor ≤ 2 * Mb * max 1 (Real.exp floor) := by
      have hEfloor : Real.exp floor ≤ max 1 (Real.exp floor) := le_max_right _ _
      have hEflpos : 0 < Real.exp floor := Real.exp_pos _
      have hmaxpos : 0 < max 1 (Real.exp floor) := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hconstMb : T.geometry.constant ≤ 2 * Mb := by linarith [hMbge]
      nlinarith [hEflpos, hmaxpos, hconstMb, hMbge, hCpos]
    calc |u' - u| ≤ (Cw * Real.log (2 + E)) *
            (T.geometry.constant * Real.exp floor * Real.exp (-E)) := hstep
      _ ≤ (Cw * Real.log (2 + E)) * (2 * Mb * max 1 (Real.exp floor) * Real.exp (-E)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hepos : 0 < Real.exp (-E) := Real.exp_pos _
          nlinarith [hconsole, hepos]
      _ = 2 * Cw * Real.log (2 + E) * Mb * max 1 (Real.exp floor) * Real.exp (-E) := by ring
  -- the sweep function
  set X : ℝ → ℝ := fun v => (fastPoleLattices S ν).multiple i *
    ((fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
        (T.input (Complex.ofReal v)))).re with hX_def
  show |X u' - X u| ≤ eta
  -- differentiability and the speed bound on the segment
  have hsegC : ∀ s ∈ uIcc u u', T.geometry.commonStart < s := by
    intro s hs
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact lt_of_lt_of_le hu h1
    · exact lt_of_lt_of_le hu' h1
  have hsegmin : ∀ s ∈ uIcc u u', min u u' ≤ s := by
    intro s hs
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact le_trans (min_le_left u u') h1
    · exact le_trans (min_le_right u u') h1
  have hderiv : ∀ s ∈ uIcc u u', DifferentiableAt ℝ X s := fun s hs =>
    (hslope T hT i s (hsegC s hs) (hsegready s (hsegmin s hs))).1
  have hspeed : ∀ s ∈ uIcc u u', |deriv X s| ≤
      Cd * T.path.scale j s * T.path.rate j s := fun s hs =>
    (hslope T hT i s (hsegC s hs) (hsegready s (hsegmin s hs))).2
  -- the polynomial bound of the speed on the segment
  have hvalseg : ∀ s ∈ uIcc u u', Cd * T.path.scale j s * T.path.rate j s ≤
      Kgrow * (1 + E) ^ N := by
    intro s hs
    have hsC := hsegC s hs
    have h1 : T.path.referenceLog j s ≤ T.path.referenceLog j u + Cw * Real.log (2 + E) :=
      referenceLog_le_add_of_window T.geometry hpj hu hu' hbound0 hw s hs
    have hΦpos : 1 < T.path.referenceLog j s :=
      T.geometry.reference_positive true j j s (hroom s hsC)
    have hscale : T.path.scale j s = Real.exp (T.path.referenceLog j s) := rfl
    have hZpoly : Real.exp (T.path.referenceLog j s) ≤
        (3 : ℝ) ^ kCw * (1 + E) ^ kCw * E ^ 2 :=
      scale_poly_bound hCw0.le hE1 h1 hDexp
    have hrate : T.path.rate j s ≤ Mb * (1 + E) ^ (pw + 1) * (Cw + 3) ^ (pw + 1) :=
      (T.geometry.real_rate_bounds true j j s (hroom s hsC)).2.trans
        (rate_poly_bound (P := T.geometry.polylogPower) (M := T.geometry.constant)
          hCw0.le hE2 hpoly hMbC hCpos h1 hDf hΦpos.le)
    -- Step 1: the product bound.
    have hL0 : 0 ≤ T.path.rate j s := (T.geometry.rates_positive true j s (hroom s hsC)).le
    have hZb0 : 0 ≤ (3 : ℝ) ^ kCw * (1 + E) ^ kCw * E ^ 2 := by positivity
    have hstep1 : Cd * T.path.scale j s * T.path.rate j s ≤
        Cd * ((3 : ℝ) ^ kCw * (1 + E) ^ kCw * E ^ 2) *
          (Mb * (1 + E) ^ (pw + 1) * (Cw + 3) ^ (pw + 1)) := by
      rw [hscale]
      have hA : Cd * Real.exp (T.path.referenceLog j s) ≤
          Cd * ((3 : ℝ) ^ kCw * (1 + E) ^ kCw * E ^ 2) :=
        mul_le_mul_of_nonneg_left hZpoly hCd0
      exact (mul_le_mul_of_nonneg_right hA hL0).trans (mul_le_mul_of_nonneg_left hrate
        (mul_nonneg hCd0 hZb0))
    -- Step 2: collect into one coefficient times `(1 + E) ^ (kCw + pw + 1)` times `E ^ 2`.
    have hE2b : E ^ 2 ≤ (1 + E) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hcoef1 : 0 ≤ Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1) := hA0
    have hstep2 : Cd * T.path.scale j s * T.path.rate j s ≤
        (Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1)) * (1 + E) ^ (kCw + pw + 3) := by
      calc Cd * T.path.scale j s * T.path.rate j s
          ≤ Cd * ((3 : ℝ) ^ kCw * (1 + E) ^ kCw * E ^ 2) *
              (Mb * (1 + E) ^ (pw + 1) * (Cw + 3) ^ (pw + 1)) := hstep1
        _ = (Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1)) *
              ((1 + E) ^ kCw * (1 + E) ^ (pw + 1) * E ^ 2) := by ring
        _ ≤ (Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1)) *
              ((1 + E) ^ kCw * (1 + E) ^ (pw + 1) * (1 + E) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hcoef1
            have hbase : 0 ≤ (1 + E) ^ kCw * (1 + E) ^ (pw + 1) :=
              mul_nonneg (pow_nonneg (by linarith) kCw) (pow_nonneg (by linarith) (pw + 1))
            exact mul_le_mul_of_nonneg_left hE2b hbase
        _ = (Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1)) * (1 + E) ^ (kCw + pw + 3) := by
            rw [show kCw + pw + 3 = kCw + (pw + 1) + 2 by omega]
            rw [← pow_add, ← pow_add]
    -- Step 3: the polynomial bound with the fixed constant.
    have hleN : kCw + pw + 3 ≤ N := by rw [hN_def]; omega
    have hstep3 : (Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1)) * (1 + E) ^ (kCw + pw + 3) ≤
        (Cd * (3 : ℝ) ^ kCw * Mb * (Cw + 3) ^ (pw + 1)) * (1 + E) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hleN) hcoef1
    exact hstep2.trans (hstep3.trans (mul_le_mul_of_nonneg_right hcoef_le_Kgrow
      (pow_nonneg (by linarith) N)))
  -- the mean value theorem
  have hfinal := abs_sub_le_of_abs_derivWithin_le (f := X)
    (V := Kgrow * (1 + E) ^ N) hderiv
    (fun s hs => (hspeed s hs).trans (hvalseg s hs))
  have hD₀E : D₀ ≤ E := le_trans hD₁D hD₂
  -- the width carries the exponential decay
  have hwlog : Real.log (2 + E) ≤ (1 + E) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 2 + E)
    linarith
  have hwidth2 : |u' - u| ≤
      (2 * Cw * Mb * max 1 (Real.exp floor)) * ((1 + E) * Real.exp (-E)) := by
    have hlog : Real.log (2 + E) ≤ 1 + E := hwlog
    have hCwM : 0 ≤ Cw * Mb * max 1 (Real.exp floor) :=
      mul_nonneg (mul_nonneg hCw0.le hMb0.le) hCbpos
    have h2 : 0 ≤ 2 * (Cw * Mb * max 1 (Real.exp floor)) * Real.exp (-E) := by positivity
    have hstep : 2 * Cw * Real.log (2 + E) * Mb * max 1 (Real.exp floor) * Real.exp (-E) ≤
        2 * (Cw * Mb * max 1 (Real.exp floor)) * ((1 + E) * Real.exp (-E)) := by
      calc 2 * Cw * Real.log (2 + E) * Mb * max 1 (Real.exp floor) * Real.exp (-E)
          = (2 * (Cw * Mb * max 1 (Real.exp floor)) * Real.exp (-E)) * Real.log (2 + E) := by ring
        _ ≤ (2 * (Cw * Mb * max 1 (Real.exp floor)) * Real.exp (-E)) * (1 + E) :=
            mul_le_mul_of_nonneg_left hlog h2
        _ = 2 * (Cw * Mb * max 1 (Real.exp floor)) * ((1 + E) * Real.exp (-E)) := by ring
    calc |u' - u|
        ≤ 2 * Cw * Real.log (2 + E) * Mb * max 1 (Real.exp floor) * Real.exp (-E) := hwidth
      _ ≤ 2 * (Cw * Mb * max 1 (Real.exp floor)) * ((1 + E) * Real.exp (-E)) := hstep
      _ = 2 * Cw * Mb * max 1 (Real.exp floor) * ((1 + E) * Real.exp (-E)) := by ring
  have hKfinal : Kgrow * (1 + E) ^ N * |u' - u| ≤
      Kfin * ((1 + E) ^ (N + 1) * Real.exp (-E)) := by
    have hN0 : 0 ≤ (1 + E) ^ N := pow_nonneg (by linarith) N
    have hK0 : 0 ≤ Kgrow * (1 + E) ^ N := mul_nonneg hKgrow0 hN0
    have h1 := mul_le_mul_of_nonneg_left hwidth2 hK0
    have hEq : Kgrow * (1 + E) ^ N *
          ((2 * Cw * Mb * max 1 (Real.exp floor)) * ((1 + E) * Real.exp (-E))) =
        Kfin * ((1 + E) ^ (N + 1) * Real.exp (-E)) := by
      rw [hKfin_def, hWfac_def, hKgrow_def]
      have hp : (1 + E) ^ N * (1 + E) = (1 + E) ^ (N + 1) := pow_succ _ _
      rw [show Kfin * ((1 + E) ^ (N + 1) * Real.exp (-E)) = Kfin * ((1 + E) ^ N * (1 + E)) * Real.exp (-E) by
        rw [hp]; ring]
      ring
    exact h1.trans_eq hEq
  calc |X u' - X u| ≤ Kgrow * (1 + E) ^ N * |u' - u| := hfinal
    _ ≤ Kfin * ((1 + E) ^ (N + 1) * Real.exp (-E)) := hKfinal
    _ ≤ eta := hD₀ E hD₀E
