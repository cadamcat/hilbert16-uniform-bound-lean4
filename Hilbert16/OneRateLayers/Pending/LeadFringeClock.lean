import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ClockSectorBounds
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Separation.GoodPhase
set_option maxHeartbeats 1200000

/-!
# The clock on the fringe of the leading band
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The ordinary part of a packet input is the ordinary test value. -/
private theorem complexOrdinaryPart_packetInput {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

/-- A fixed multiple of a high enough exponential is able to dominate any
constant once the base grows: `exp L / (C (1 + L)^5)` eventually exceeds any
prescribed value. -/
private theorem exists_exp_div_pow_ge (C' B : ℝ) (hC' : 0 < C') (hC'1 : 1 ≤ C') :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : ℝ, T ≤ L → B ≤ Real.exp L / (C' * (1 + L) ^ 5) := by
  have hB : Tendsto (fun L : ℝ => Real.exp L / L ^ 6) atTop atTop :=
    Real.tendsto_exp_div_pow_atTop 6
  have hev : ∀ᶠ L : ℝ in atTop, 32 * C' * max B 0 ≤ Real.exp L / L ^ 6 :=
    tendsto_atTop.1 hB (32 * C' * max B 0)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 T₀, le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have h6 : 32 * C' * max B 0 ≤ Real.exp L / L ^ 6 :=
    hT₀ L ((le_max_right _ _).trans hL)
  have hE0 : 0 ≤ Real.exp L / L ^ 6 :=
    div_nonneg (Real.exp_pos L).le (by positivity)
  -- a fifth-power comparison: `L^6 / (C' (1 + L)^5) ≥ 1 / (32 C')`
  have hfac : 1 / (32 * C') ≤ L ^ 6 / (C' * (1 + L) ^ 5) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 + L) ^ 5 ≤ 32 * L ^ 5 := by
      have h2 : 1 + L ≤ 2 * L := by linarith
      have h3 : 0 ≤ 1 + L := by linarith
      calc (1 + L) ^ 5 ≤ (2 * L) ^ 5 := pow_le_pow_left₀ h3 h2 5
        _ = 32 * L ^ 5 := by ring
    have h2 : L ^ 5 ≤ L ^ 6 := by
      calc L ^ 5 = L ^ 5 * 1 := (mul_one _).symm
        _ ≤ L ^ 5 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = L ^ 6 := by ring
    nlinarith [h1, h2]
  have hstep : max B 0 ≤ (Real.exp L / L ^ 6) * (1 / (32 * C')) := by
    rw [← div_eq_mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [h6, mul_comm (32 * C') (max B 0)])
  have hprod : (Real.exp L / L ^ 6) * (1 / (32 * C')) ≤
      (Real.exp L / L ^ 6) * (L ^ 6 / (C' * (1 + L) ^ 5)) :=
    mul_le_mul_of_nonneg_left hfac hE0
  have hEq : (Real.exp L / L ^ 6) * (L ^ 6 / (C' * (1 + L) ^ 5)) =
      Real.exp L / (C' * (1 + L) ^ 5) := by
    field_simp
  calc B ≤ max B 0 := le_max_left _ _
    _ ≤ (Real.exp L / L ^ 6) * (1 / (32 * C')) := hstep
    _ ≤ (Real.exp L / L ^ 6) * (L ^ 6 / (C' * (1 + L) ^ 5)) := hprod
    _ = Real.exp L / (C' * (1 + L) ^ 5) := hEq

/-- Every own scale has positive real part on the domain of its band. -/
private theorem scale_own_re_pos {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale j z).re := by
  refine lt_of_lt_of_le ?_ (G.retained_buffer sign j j z le_rfl hz)
  have hL := G.reference_positive sign j j z.re hz.1
  exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)

/-- On one vertical slice of a band, the owning phase is Lipschitz with
constant `(1 + error) * rate`. -/
private theorem signedPhase_abs_sub_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u : ℝ}
    (hu : (G.room sign j).start < u) {a b : ℝ}
    (ha : a ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u))
    (hb : b ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
    |Hilbert16.Separation.signedPhase G sign j j u b -
        Hilbert16.Separation.signedPhase G sign j j u a| ≤
      (1 + G.error.value u) * P.rate j u * |b - a| := by
  by_cases hab : b = a
  · simp [hab]
  · let φ := Hilbert16.Separation.signedPhase G sign j j u
    let φ' : ℝ → ℝ := fun t =>
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign u t) Complex.I
    let lo := min a b
    let hi := max a b
    have hminmax : lo < hi := by
      rcases lt_trichotomy a b with h | h | h
      · simpa [lo, hi, min_eq_left h.le, max_eq_right h.le] using h
      · exact absurd h.symm hab
      · simpa [lo, hi, min_eq_right h.le, max_eq_left h.le] using h
    have hlower : (G.room sign j).lower u < lo := by
      rw [lt_min_iff]
      exact ⟨ha.1, hb.1⟩
    have hupper : hi < (G.room sign j).upper u := by
      rw [max_lt_iff]
      exact ⟨ha.2, hb.2⟩
    have hseg (t : ℝ) (ht : t ∈ Icc lo hi) :
        t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
      ⟨lt_of_lt_of_le hlower ht.1, lt_of_le_of_lt ht.2 hupper⟩
    have hdom (t : ℝ) (ht : t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
        atHeight sign u t ∈ (G.room sign j).domain :=
      (Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mpr ⟨hu, ht.1, ht.2⟩
    have hcont : ContinuousOn φ (Icc lo hi) := by
      intro t ht
      exact (Hilbert16.Separation.hasDerivAt_signedPhase G (hdom t (hseg t ht))).continuousAt
        |>.continuousWithinAt
    have hderiv : ∀ t ∈ Ioo lo hi, HasDerivAt φ (φ' t) t := by
      intro t ht
      exact Hilbert16.Separation.hasDerivAt_signedPhase G (hdom t (hseg t ⟨ht.1.le, ht.2.le⟩))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hminmax hcont hderiv
    have hc_dom : atHeight sign u c ∈ (G.room sign j).domain :=
      hdom c (hseg c ⟨hc.1.le, hc.2.le⟩)
    have hspeed := G.angular_speed sign j j (atHeight sign u c) le_rfl hc_dom
    rw [Hilbert16.Separation.atHeight_re] at hspeed
    have hφ' : |φ' c| ≤ (1 + G.error.value u) * P.rate j u := by
      have habs : |φ' c - P.rate j u| ≤ G.error.value u * P.rate j u := by
        simpa [φ'] using hspeed
      have hrate_nonneg : 0 ≤ P.rate j u := (G.rates_positive sign j u hu).le
      calc |φ' c| = |(φ' c - P.rate j u) + P.rate j u| := by rw [sub_add_cancel]
        _ ≤ |φ' c - P.rate j u| + |P.rate j u| := abs_add_le _ _
        _ ≤ G.error.value u * P.rate j u + P.rate j u :=
            add_le_add habs (le_of_eq (abs_of_nonneg hrate_nonneg))
        _ = (1 + G.error.value u) * P.rate j u := by ring
    have hmul : φ' c * (hi - lo) = φ hi - φ lo := by
      rw [eq_div_iff (sub_ne_zero.mpr hminmax.ne')] at hslope
      exact hslope
    have hdiff : |φ hi - φ lo| ≤ (1 + G.error.value u) * P.rate j u * (hi - lo) := by
      rw [← hmul, abs_mul, abs_of_pos (sub_pos.mpr hminmax)]
      exact mul_le_mul_of_nonneg_right hφ' (sub_nonneg.mpr hminmax.le)
    have hspan : |b - a| = hi - lo := by
      rcases le_total a b with h | h
      · rw [show lo = a from min_eq_left h, show hi = b from max_eq_right h,
          abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [show lo = b from min_eq_right h, show hi = a from max_eq_left h,
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    have hphase : |φ b - φ a| = |φ hi - φ lo| := by
      rcases le_total a b with h | h
      · rw [show lo = a from min_eq_left h, show hi = b from max_eq_right h]
      · rw [show lo = b from min_eq_right h, show hi = a from max_eq_left h, abs_sub_comm]
    calc |φ b - φ a| = |φ hi - φ lo| := hphase
      _ ≤ (1 + G.error.value u) * P.rate j u * (hi - lo) := hdiff
      _ = (1 + G.error.value u) * P.rate j u * |b - a| := by rw [hspan]

/-- On the fringe of its own band, the cosine of the owning phase is at most a
fixed multiple of `epsilon / rate`, uniformly beyond a small-error threshold. -/
private theorem leadFringe_cos_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {i : Fin m} {z : ℂ} {C' : ℝ}
    (hz : z ∈ (G.room sign i).fringe)
    (herror : G.error.value z.re ≤ 1 / 10)
    (hC'1 : 1 ≤ C') (hconst : G.constant ≤ C') :
    Real.cos (((G.determination sign i).logarithm i z).im) ≤
      (1 + 2 * C') * (G.epsilon i / P.rate i z.re) := by
  let u := z.re
  let v := signedHeight sign z
  let ε := G.epsilon i
  let Λ := P.rate i u
  let good := (G.room sign i).good u
  have hstart : (G.room sign i).start < u := hz.1.1
  have hεpos : 0 < ε := G.epsilon_positive i
  have hΛpos : 0 < Λ := G.rates_positive sign i u hstart
  have herr0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have herr1 : G.error.value u < 1 := by linarith
  have hcw : 0 < (G.room sign i).collarWidth u := (G.room sign i).collar_positive u hstart
  have hgoodpos : 0 < good := ((G.room sign i).collar_small u hstart).1
  have hvpos : 0 < v := by
    have h1 := hz.2.1
    have h2 : good - (G.room sign i).collarWidth u > 0 := by
      have := ((G.room sign i).collar_small u hstart).2
      linarith
    linarith
  have hv_upper : v < (G.room sign i).upper u := hz.1.2.2
  have hgood_mem : atHeight sign u good ∈ (G.room sign i).domain :=
    Hilbert16.Separation.good_height_mem_band (G.room sign i) hstart
  have hgood_bounds := (Hilbert16.Separation.atHeight_mem_band_iff (G.room sign i) u good).mp
    hgood_mem
  have hgood_lower : (G.room sign i).lower u < good := hgood_bounds.2.1
  have hgood_upper : good < (G.room sign i).upper u := hgood_bounds.2.2
  have hz_at : z = atHeight sign u v := (Hilbert16.Separation.atHeight_signedHeight sign z).symm
  have hmono := (Hilbert16.Separation.signedPhase_strictMonoOn G hstart (le_refl i) herr1).monotoneOn
  let φ : ℝ → ℝ := Hilbert16.Separation.signedPhase G sign i i u
  have hphase_good : 0 < φ good ∧ φ good < Real.pi / 2 := by
    have h := G.good_phase sign i u hstart
    simpa [φ, good, u, Hilbert16.Separation.signedPhase] using h
  have hcos_phase : ∀ t : ℝ, Real.cos (φ t) =
      Real.cos (((G.determination sign i).logarithm i (atHeight sign u t)).im) := by
    intro t
    cases sign <;> simp [φ, Hilbert16.Separation.signedPhase, lateralSign, Real.cos_neg]
  have hcos_good : Real.cos (φ good) = ε / Λ := by
    rw [hcos_phase]
    exact G.good_equation sign i u hstart
  by_cases hvg : good ≤ v
  · -- above the good contour: the phase stays in the first quadrant
    have hφ_le : φ good ≤ φ v :=
      hmono ⟨hgood_lower, hgood_upper⟩ ⟨hgood_lower.trans_le hvg, hv_upper⟩ hvg
    have hφ_le_pi2 : φ v ≤ Real.pi / 2 := by
      by_contra h
      push_neg at h
      have hcont : ContinuousOn φ (Icc good v) := by
        intro t ht
        have htmem : atHeight sign u t ∈ (G.room sign i).domain :=
          (Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mpr
            ⟨hstart, hgood_lower.trans_le ht.1, ht.2.trans_lt hv_upper⟩
        exact (Hilbert16.Separation.hasDerivAt_signedPhase G htmem).continuousAt
          |>.continuousWithinAt
      have hpi : Real.pi / 2 ∈ Icc (φ good) (φ v) :=
        ⟨hphase_good.2.le, h.le⟩
      obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hvg hcont hpi
      have htmem : atHeight sign u t ∈ (G.room sign i).domain :=
        (Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mpr
          ⟨hstart, hgood_lower.trans_le ht.1, ht.2.trans_lt hv_upper⟩
      have hpos := scale_own_re_pos G htmem
      have hcos0 : Real.cos (((G.determination sign i).logarithm i (atHeight sign u t)).im) = 0 := by
        rw [← hcos_phase t, hφt, Real.cos_pi_div_two]
      rw [BandDetermination.scale, Complex.exp_re, hcos0, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    have hcos_le : Real.cos (φ v) ≤ Real.cos (φ good) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hphase_good.1.le
        (hφ_le_pi2.trans (by linarith [Real.pi_pos])) hφ_le
    calc Real.cos (((G.determination sign i).logarithm i z).im)
        = Real.cos (φ v) := by rw [hz_at, ← hcos_phase v]
      _ ≤ Real.cos (φ good) := hcos_le
      _ = ε / Λ := hcos_good
      _ ≤ (1 + 2 * C') * (ε / Λ) := by
          have hεΛ : 0 ≤ ε / Λ := div_nonneg hεpos.le hΛpos.le
          have hone : 1 ≤ 1 + 2 * C' := by linarith
          calc ε / Λ = 1 * (ε / Λ) := (one_mul _).symm
            _ ≤ (1 + 2 * C') * (ε / Λ) := mul_le_mul_of_nonneg_right hone hεΛ
  · -- in the thin part of the collar below the good contour
    push_neg at hvg
    have hvgood : v < good := hvg
    have hd_pos : 0 < good - v := by linarith
    have hd_cw : good - v < (G.room sign i).collarWidth u := by
      have := hz.2.1
      linarith
    have hord := (G.room sign i).ordered u hstart
    have hv_mem : v ∈ Ioo ((G.room sign i).lower u) ((G.room sign i).upper u) :=
      ⟨hord.1.trans hz.2.1, hv_upper⟩
    have hgood_mem' : good ∈ Ioo ((G.room sign i).lower u) ((G.room sign i).upper u) :=
      ⟨hgood_lower, hgood_upper⟩
    have hlip := signedPhase_abs_sub_le G hstart (a := v) (b := good) hv_mem hgood_mem'
    have hdiff : |φ v - φ good| ≤ (1 + G.error.value u) * Λ * (good - v) := by
      have := hlip
      rw [abs_sub_comm, abs_of_pos hd_pos] at this
      exact this
    have habs := Real.abs_cos_sub_cos_le (φ v) (φ good)
    have hcos_le : Real.cos (φ v) ≤ ε / Λ + (1 + G.error.value u) * Λ * (good - v) := by
      have h1 := (abs_le.mp habs).2
      rw [hcos_good] at h1
      linarith [h1, hdiff]
    have hcw_up := G.collar_width_upper sign i u hstart
    have hΛcw : Λ * (G.room sign i).collarWidth u ≤ G.constant * ε / Λ := by
      have h2 : Λ * (G.room sign i).collarWidth u ≤ Λ * (G.constant * ε / Λ ^ 2) :=
        mul_le_mul_of_nonneg_left hcw_up hΛpos.le
      have h3 : Λ * (G.constant * ε / Λ ^ 2) = G.constant * ε / Λ := by
        field_simp
      rw [← h3]
      exact h2
    have hterm : (1 + G.error.value u) * Λ * (good - v) ≤ 2 * C' * (ε / Λ) := by
      have h1 : Λ * (good - v) ≤ Λ * (G.room sign i).collarWidth u :=
        mul_le_mul_of_nonneg_left hd_cw.le hΛpos.le
      have hεΛ0 : 0 ≤ ε / Λ := div_nonneg hεpos.le hΛpos.le
      have h1e : 1 + G.error.value u ≤ 2 := by linarith
      have hgc : (1 + G.error.value u) * G.constant ≤ 2 * C' := by
        have hcoef : 0 ≤ G.constant := G.constant_positive.le
        nlinarith [hconst, h1e]
      calc (1 + G.error.value u) * Λ * (good - v)
          = (1 + G.error.value u) * (Λ * (good - v)) := by ring
        _ ≤ (1 + G.error.value u) * (Λ * (G.room sign i).collarWidth u) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ (1 + G.error.value u) * (G.constant * ε / Λ) :=
            mul_le_mul_of_nonneg_left hΛcw (by linarith)
        _ = ((1 + G.error.value u) * G.constant) * (ε / Λ) := by ring
        _ ≤ (2 * C') * (ε / Λ) := mul_le_mul_of_nonneg_right hgc hεΛ0
    have hfinal : Real.cos (φ v) ≤ (1 + 2 * C') * (ε / Λ) := by
      calc Real.cos (φ v) ≤ ε / Λ + 2 * C' * (ε / Λ) :=
            hcos_le.trans (by linarith [hterm])
        _ = (1 + 2 * C') * (ε / Λ) := by ring
    calc Real.cos (((G.determination sign i).logarithm i z).im)
        = Real.cos (φ v) := by rw [hz_at, ← hcos_phase v]
      _ ≤ (1 + 2 * C') * (ε / Λ) := hfinal


/-- The layer plan side weight of a request, multiplied by the transition budget
factor, is at most the plan's budget side weight. -/
private theorem layerBudgetSideWeight_ge_plan {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {S : LayerSpec} {C : LayerCertificate K S} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.layer S C) D) (W : PacketRequest m n k b) :
    (2 + 2 * maxTransitionBudget W) * layerPlanSideWeight A ≤ layerBudgetSideWeight A W := by
  unfold layerBudgetSideWeight
  set X : ℝ := layerPlanSideWeight A + layerPresentationSideWeight A +
    ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l| with hX
  have hX0 : 0 ≤ X := by
    have h1 := layerPlanSideWeight_nonneg A
    have h2 := layerPresentationSideWeight_nonneg A
    have h3 : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hX]; linarith
  have hplan : layerPlanSideWeight A ≤ X := by
    have h2 := layerPresentationSideWeight_nonneg A
    have h3 : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hX]; linarith
  have hD : (1 : ℝ) ≤ 1 + (maxDerivativeLength W : ℝ) := by
    have h : (0 : ℝ) ≤ (maxDerivativeLength W : ℝ) := by positivity
    linarith
  have hP : (1 : ℝ) ≤ 1 + maxPrefixMass W := by linarith [maxPrefixMass_nonneg W]
  have hM3 : (1 : ℝ) ≤ (m : ℝ) + 3 := by
    have h : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith
  have hDP : (1 : ℝ) ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) := by
    nlinarith [hD, hP]
  have hF : (1 : ℝ) ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) *
      ((m : ℝ) + 3) := by
    nlinarith [hDP, hM3]
  have hB0' : 0 ≤ 2 + 2 * maxTransitionBudget W := by
    have h := maxTransitionBudget_nonneg W
    linarith
  calc (2 + 2 * maxTransitionBudget W) * layerPlanSideWeight A
      ≤ (2 + 2 * maxTransitionBudget W) * X := mul_le_mul_of_nonneg_left hplan hB0'
    _ = (2 + 2 * maxTransitionBudget W) * 1 * X := by ring
    _ ≤ (2 + 2 * maxTransitionBudget W) * ((1 + (maxDerivativeLength W : ℝ)) *
          (1 + maxPrefixMass W) * ((m : ℝ) + 3)) * X := by
        have h1 : (2 + 2 * maxTransitionBudget W) * 1 ≤
            (2 + 2 * maxTransitionBudget W) * ((1 + (maxDerivativeLength W : ℝ)) *
              (1 + maxPrefixMass W) * ((m : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left hF hB0'
        exact mul_le_mul_of_nonneg_right h1 hX0
    _ = (2 + 2 * maxTransitionBudget W) * (1 + (maxDerivativeLength W : ℝ)) *
          (1 + maxPrefixMass W) * ((m : ℝ) + 3) * X := by ring

/-- On the fringe of the leading band of every test of a controlled family of a layer plan, beyond one threshold
of the family, the complex clock at the test input lies in any given clock sector, its real part dominates
`A₀ (1 - 1/(4(1+B))) Re Z_i` up to a constant, and its modulus dominates any fixed multiple of `Re Z_i`.
Source: `07-regular.tex:449–457`; `02-flags.tex:581–634`; `04-calculus.tex:141–158`. -/
theorem layer_leadFringe_clock (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (seed : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (threshold slope M : ℝ) :
    ∃ (K₀ : ℝ) (H₀ : RateThreshold m),
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ r sign z, z ∈ ((T.test r).geometry.room sign (layerLeadNode A)).fringe →
        H₀.Ready (T.test r).path z.re →
        flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock
            ((T.test r).input z) ∈ clockSector threshold slope ∧
          layerLeadCoeff A * (1 - 1 / (4 * (1 + maxTransitionBudget
              (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working))) *
              (((T.test r).geometry.determination sign (layerLeadNode A)).scale (layerLeadNode A) z).re - K₀ ≤
            (flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock
              ((T.test r).input z)).re ∧
          M * (((T.test r).geometry.determination sign (layerLeadNode A)).scale (layerLeadNode A) z).re ≤
            ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock
              ((T.test r).input z)‖ ∧
          M ≤ (((T.test r).geometry.determination sign (layerLeadNode A)).scale (layerLeadNode A) z).re := by
  classical
  -- constants fixed by the plan
  set c : Space m := (layerPrimary A).coefficient with hc_def
  set i : Fin m := layerLeadNode A with hi_def
  have hA0 : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  have hciA : c i = layerLeadCoeff A := rfl
  have hlow : ∀ l, l < i → c l = 0 := (layerPrimary A).positive_leading.choose_spec.2
  have hm : 0 < m := layerMap_nodes_pos A
  let last : Fin m := ⟨m - 1, by omega⟩
  let S : ℝ := ∑ l, |layerRatioCoeff A l|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Ctot : ℝ := ∑ l, |c l|
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C' : ℝ := max 1 T.commonBound
  have hC'1 : 1 ≤ C' := le_max_left 1 T.commonBound
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'1
  set W₀ : PacketRequest m n k b :=
    (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working with hW₀
  let B : ℝ := maxTransitionBudget W₀
  have hB0 : 0 ≤ B := maxTransitionBudget_nonneg W₀
  have hδ1 : 1 / (4 * (1 + B)) < 1 := by
    have h1 : (1 : ℝ) ≤ 1 + B := by linarith
    have h4 : (4 : ℝ) ≤ 4 * (1 + B) := by nlinarith
    rw [div_lt_one (by positivity)]
    nlinarith
  -- the clock remainder is bounded on the working room
  have hball : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆
      (layerBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith only [layerChartRadius_pos A])).trans (ball_layerChartRadius A)
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound (layerBaseChartData A)
    (layerChartRadius_pos A) hball
  let Kr : ℝ := max K₀ 0
  have hKr0 : 0 ≤ Kr := le_max_right _ _
  have hKr : K₀ ≤ Kr := le_max_left _ _
  obtain ⟨Tsec, hTsec0, hTsec⟩ := clockSector_of_bounds
    (layerLeadCoeff A * (1 - 1 / (4 * (1 + B))) / C') (2 * layerLeadCoeff A * Real.exp 1) Kr
    threshold slope 5 (by
      have h1 : 0 < 1 - 1 / (4 * (1 + B)) := by linarith
      positivity)
  obtain ⟨Tgrow, hTgrow1, hTgrow⟩ := exists_exp_div_pow_ge C'
    (max (max M 0) (4 * Kr / layerLeadCoeff A)) hC'pos hC'1
  let Emax : ℝ := (layerRequestPlan X C hC A word R').working.maximumJoinEpsilon i
  have hEmax0 : 0 < Emax := (layerRequestPlan X C hC A word R').working.maximumJoinEpsilon_positive i
  let Rspd : ℝ := max 0 (2 * (1 + 2 * C') * Emax * max M 0 / layerLeadCoeff A)
  let D : ℝ := max 1 (16 * (Ctot + 1) / layerLeadCoeff A) + 1
  have hDpos : 0 < D := by
    have h1 : (0 : ℝ) < max 1 (16 * (Ctot + 1) / layerLeadCoeff A) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    linarith
  have hD1 : 1 ≤ D := by
    have h1 : (1 : ℝ) ≤ max 1 (16 * (Ctot + 1) / layerLeadCoeff A) := le_max_left _ _
    linarith
  have hDlog : 0 ≤ Real.log D := Real.log_nonneg hD1
  let gL : ℝ := Real.log D + 1 / 5
  have hgL0 : 0 ≤ gL := by
    rw [show gL = Real.log D + 1 / 5 from rfl]
    linarith
  obtain ⟨uE, huE⟩ : ∃ uE, ∀ u ≥ uE, T.geometry_error.value u ≤ 1 / 10 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num)))
  let L₀ : List (RateExpression m × ℝ) :=
    (.logarithm i, max Tsec Tgrow) :: (.logarithm last, Real.exp uE) ::
      (.speed i, Rspd) :: allGapComparisons m gL
  refine ⟨Kr, ⟨L₀⟩, ?_, ?_⟩
  · intro e he
    dsimp only [L₀] at he
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | rfl | hegap
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons i
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.speed_comparisons i
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨a', b', hab', rfl⟩ := mem_allGapComparisons.mp hegap
      obtain ⟨t, ht, hte⟩ := T.gap_comparisons a' b' hab'
      exact ⟨t, ht, hte.symm⟩
  · intro r sign z hz hReady
    set G : AngularGeometry (T.test r).path := (T.test r).geometry with hG
    set u : ℝ := z.re with hu
    set v : ℝ := signedHeight sign z with hv
    set L : ℝ := (T.test r).path.referenceLog i u with hL
    set Ze : Fin m → ℂ := fun l => (G.determination sign i).scale l z with hZe
    set o : ℂ := (layerChartData A).clock.value ((T.test r).ordinary.value z) with ho
    set q : ℂ := flagComplexClock (layerChartExtension A) (A.clockExpression 0)
      (layerChartData A).clock ((T.test r).input z) with hq
    have hstart : (G.room sign i).start < u := hz.1.1
    have hside : signedHeight sign z ≤ (G.room sign i).side z.re := hz.2.2
    have hu_start : (T.test r).path.start < u := by
      have h1 := hstart
      rw [G.common_start] at h1
      exact lt_of_le_of_lt G.path_start h1
    have hlast : (T.test r).path.smallestNode = last := by
      apply Fin.ext
      have h1 := (T.test r).path.smallest_last
      simp only [last]
      omega
    have hmem1 : ((.logarithm i, max Tsec Tgrow) : RateExpression m × ℝ) ∈ L₀ := by
      dsimp only [L₀]
      exact List.mem_cons_self
    have hmem2 : ((.logarithm last, Real.exp uE) : RateExpression m × ℝ) ∈ L₀ := by
      dsimp only [L₀]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have hmem3 : ((.speed i, Rspd) : RateExpression m × ℝ) ∈ L₀ := by
      dsimp only [L₀]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have huE_le : uE ≤ u := by
      have h1 := hReady (.logarithm last, Real.exp uE) hmem2
      change Real.exp uE ≤ (T.test r).path.referenceLog last u at h1
      rw [← hlast, (T.test r).path.smallest_log u hu_start, Real.exp_le_exp] at h1
      exact h1
    have herr : G.error.value u ≤ 1 / 10 := (T.geometry_error_bound r u ((T.test r).cut_le_re_of_mem_room hz.1)).trans (huE u huE_le)
    have hLsec : Tsec ≤ L := by
      have h1 := hReady (.logarithm i, max Tsec Tgrow) hmem1
      change max Tsec Tgrow ≤ (T.test r).path.referenceLog i u at h1
      exact (le_max_left _ _).trans h1
    have hLgrow : Tgrow ≤ L := by
      have h1 := hReady (.logarithm i, max Tsec Tgrow) hmem1
      change max Tsec Tgrow ≤ (T.test r).path.referenceLog i u at h1
      exact (le_max_right _ _).trans h1
    have hRspd : Rspd ≤ (T.test r).path.rate i u := by
      have h1 := hReady (.speed i, Rspd) hmem3
      change Rspd ≤ (T.test r).path.rate i u at h1
      exact h1
    have hgaps : ∀ l, i < l →
        gL ≤ (T.test r).path.referenceLog i u - (T.test r).path.referenceLog l u := by
      intro l hil
      have hmemg : (gapExpression i l, gL) ∈ L₀ := by
        dsimp only [L₀]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (mem_allGapComparisons.mpr ⟨i, l, hil, rfl⟩)))
      have h1 := hReady (gapExpression i l, gL) hmemg
      change gL ≤ (T.test r).path.referenceLog i u + -1 * (T.test r).path.referenceLog l u at h1
      linarith
    have hL1 : 1 ≤ L := by
      have h1 := G.reference_positive sign i i u hstart
      exact le_of_lt h1
    have hεpos : 0 < G.epsilon i := G.epsilon_positive i
    have hΛpos : 0 < (T.test r).path.rate i u := G.rates_positive sign i u hstart
    have hwpos : 0 < G.sideWeight := G.sideWeight_positive
    have hZpos : ∀ l, i ≤ l → 0 < (Ze l).re := by
      intro l hil
      refine lt_of_lt_of_le ?_ (G.retained_buffer sign i l z hil hz.1)
      have hLl := G.reference_positive sign i l u hstart
      exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    have hZi_pos : 0 < (Ze i).re := hZpos i le_rfl
    -- the clock is the primary sum plus the ordinary remainder
    have hbg : ∀ l, (G.determination sign i).background z l =
        (layerChartExtension A).background ((T.test r).ordinary.value z) l := by
      have h1 := chartBackground_of_evaluation (layerJet X C hC A word) hm (seed r) sign i z hz.1
      exact h1
    have hclock_primary : A.clockExpression 0 = .primary (layer_clock_primary A).choose :=
      (layer_clock_primary A).choose_spec
    have hq_eq : q = (∑ l, (c l : ℂ) * Ze l) + o := by
      rw [hq, ho]
      unfold flagComplexClock
      rw [complexOrdinaryPart_packetInput (T.test r) z]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [flagScales_input_eq_scale (layerChartExtension A) (T.test r) hz.1 hbg l]
      congr 1
      rw [hclock_primary]
      rfl
    have hsecond : ∑ l ∈ Finset.univ.filter (fun l => ¬ i < l), (c l : ℂ) * Ze l =
        (c i : ℂ) * Ze i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro bb hb hbi
        have hbnot : ¬ i < bb := (Finset.mem_filter.mp hb).2
        have hbb : bb < i := lt_of_le_of_ne (le_of_not_gt hbnot) hbi
        rw [hlow bb hbb]
        simp
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (lt_irrefl i : ¬ i < i)⟩) hmem
    have hsplit : (∑ l, (c l : ℂ) * Ze l) =
        (c i : ℂ) * Ze i + ∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun l => i < l), hsecond]
      exact add_comm _ _
    have hsum_re_full : (∑ l, (c l : ℂ) * Ze l).re = ∑ l, c l * (Ze l).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
    have hsum_re_filt : (∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l).re =
        ∑ l ∈ Finset.univ.filter (fun l => i < l), c l * (Ze l).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
    have hq_re : q.re = layerLeadCoeff A * (Ze i).re +
        (∑ l ∈ Finset.univ.filter (fun l => i < l), c l * (Ze l).re) + o.re := by
      rw [hq_eq, hsplit, Complex.add_re, Complex.add_re, hsum_re_filt]
      have : ((c i : ℂ) * Ze i).re = layerLeadCoeff A * (Ze i).re := by
        rw [Complex.mul_re, ← hciA]
        simp
      rw [this]
    -- the side buffer controls the later real parts
    have hsumZ_le : (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) ≤
        (Ze i).re / G.sideWeight := by
      have hsb := G.side_buffer sign i z hz
      have hmu0 : 0 ≤ (T.test r).path.scale i u /
          (G.constant * Real.rpow ((T.test r).path.referenceLog i u) (G.sidePower + 1)) := by
        refine div_nonneg (Real.exp_pos _).le ?_
        exact mul_nonneg G.constant_positive.le (Real.rpow_nonneg (by linarith) _)
      have h1 : G.sideWeight * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) ≤
          (Ze i).re := by linarith only [hsb, hmu0]
      calc (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re)
          = G.sideWeight * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) /
              G.sideWeight := by field_simp
        _ ≤ (Ze i).re / G.sideWeight := div_le_div_of_nonneg_right h1 hwpos.le
    -- the plan side weight dominates the budget weight
    have hbudget : (2 + 2 * B) * layerPlanSideWeight A ≤ G.sideWeight := by
      have h1 : layerBudgetSideWeight A W₀ ≤
          (layerRequestPlan X C hC A word R').working.minimumSideWeight := by
        rw [hW₀]
        exact layerRequestPlan_budgetSideWeight X C hC A word R'
      have h2 : (2 + 2 * B) * layerPlanSideWeight A ≤ layerBudgetSideWeight A W₀ := by
        rw [hW₀]
        exact layerBudgetSideWeight_ge_plan A _
      exact h2.trans (h1.trans (T.test r).side_weight_guard)
    have hwB : 4 * (1 + B) * (1 + 2 * S) ≤ G.sideWeight := by
      have h := hbudget
      have hpl : layerPlanSideWeight A = 2 + 4 * S := rfl
      rw [hpl] at h
      nlinarith only [h, hB0, hS0]
    have hSw : S / G.sideWeight ≤ 1 / (8 * (1 + B)) := by
      have hden : 0 < 4 * (1 + B) * (1 + 2 * S) := by positivity
      have hden2 : 0 < 8 * (1 + B) := by positivity
      have h1 : S / G.sideWeight ≤ S / (4 * (1 + B) * (1 + 2 * S)) :=
        div_le_div_of_nonneg_left hS0 hden hwB
      have h2 : S / (4 * (1 + B) * (1 + 2 * S)) ≤ 1 / (8 * (1 + B)) := by
        rw [div_le_div_iff₀ hden hden2]
        nlinarith only [hB0, hS0]
      exact h1.trans h2
    have hcoef_sum : -(layerLeadCoeff A * S * (Ze i).re / G.sideWeight) ≤
        ∑ l ∈ Finset.univ.filter (fun l => i < l), c l * (Ze l).re := by
      have hpt : ∀ l ∈ Finset.univ.filter (fun l => i < l),
          -(layerLeadCoeff A * S) * (Ze l).re ≤ c l * (Ze l).re := by
        intro l hl
        have hil : i < l := (Finset.mem_filter.mp hl).2
        have hne : l ≠ i := ne_of_gt hil
        have hne' : l ≠ layerLeadNode A := by simpa only [hi_def] using hne
        have hratio : layerRatioCoeff A l = c l / layerLeadCoeff A := by
          simp only [layerRatioCoeff, hne', if_false]
          rfl
        have hle : |layerRatioCoeff A l| ≤ S :=
          Finset.single_le_sum (f := fun l => |layerRatioCoeff A l|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
        have hcle : |c l| ≤ layerLeadCoeff A * S := by
          calc |c l| = layerLeadCoeff A * |c l / layerLeadCoeff A| := by
                rw [abs_div, abs_of_pos hA0]
                field_simp
              _ = layerLeadCoeff A * |layerRatioCoeff A l| := by rw [hratio]
              _ ≤ layerLeadCoeff A * S := mul_le_mul_of_nonneg_left hle hA0.le
        have h1 : -(layerLeadCoeff A * S) ≤ c l := by
          have h2 := neg_abs_le (c l)
          linarith
        exact mul_le_mul_of_nonneg_right h1 (hZpos l hil.le).le
      have hsum' : (layerLeadCoeff A * S) * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) ≤
          (layerLeadCoeff A * S) * ((Ze i).re / G.sideWeight) :=
        mul_le_mul_of_nonneg_left hsumZ_le (mul_nonneg hA0.le hS0)
      calc -(layerLeadCoeff A * S * (Ze i).re / G.sideWeight)
          = -(layerLeadCoeff A * S) * ((Ze i).re / G.sideWeight) := by ring
        _ ≤ -(layerLeadCoeff A * S) * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) := by
            linarith only [hsum']
        _ = ∑ l ∈ Finset.univ.filter (fun l => i < l), -(layerLeadCoeff A * S) * (Ze l).re := by
            rw [Finset.mul_sum]
        _ ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), c l * (Ze l).re :=
            Finset.sum_le_sum hpt
    have ho_norm : ‖o‖ ≤ Kr := by
      have h1 : ‖o‖ ≤ K₀ := by
        rw [ho]
        exact hK₀ _ (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
          (germ_mem_layerPlanRoom X C hC A word _)
          (((T.test r).room_ordinary_range hz.1).2)).1.1
      linarith
    have hreal : layerLeadCoeff A * (1 - 1 / (4 * (1 + B))) * (Ze i).re - Kr ≤ q.re := by
      have h1 : layerLeadCoeff A * S * (Ze i).re / G.sideWeight ≤
          1 / (4 * (1 + B)) * (layerLeadCoeff A * (Ze i).re) := by
        have h2 : layerLeadCoeff A * (S / G.sideWeight) ≤
            layerLeadCoeff A * (1 / (8 * (1 + B))) := mul_le_mul_of_nonneg_left hSw hA0.le
        have h3 : layerLeadCoeff A * (S / G.sideWeight) * (Ze i).re ≤
            layerLeadCoeff A * (1 / (8 * (1 + B))) * (Ze i).re :=
          mul_le_mul_of_nonneg_right h2 hZi_pos.le
        have h4 : 1 / (8 * (1 + B)) ≤ 1 / (4 * (1 + B)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h5 : layerLeadCoeff A * (1 / (8 * (1 + B))) * (Ze i).re ≤
            layerLeadCoeff A * (1 / (4 * (1 + B))) * (Ze i).re := by
          have h6 := mul_le_mul_of_nonneg_right h4 hZi_pos.le
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h6 hA0.le
        calc layerLeadCoeff A * S * (Ze i).re / G.sideWeight
            = layerLeadCoeff A * (S / G.sideWeight) * (Ze i).re := by ring
          _ ≤ layerLeadCoeff A * (1 / (8 * (1 + B))) * (Ze i).re := h3
          _ ≤ layerLeadCoeff A * (1 / (4 * (1 + B))) * (Ze i).re := h5
          _ = 1 / (4 * (1 + B)) * (layerLeadCoeff A * (Ze i).re) := by ring
      have h2 : -Kr ≤ o.re := by
        have h1 : |o.re| ≤ Kr := (Complex.abs_re_le_norm o).trans ho_norm
        exact (abs_le.mp h1).1
      rw [hq_re]
      nlinarith only [hcoef_sum, h2, h1, hZi_pos]
    -- the modulus is not smaller than the leading scale
    have hZi_norm : ‖Ze i‖ = Real.exp (((G.determination sign i).logarithm i z).re) := by
      simp only [hZe, BandDetermination.scale, Complex.norm_exp]
    have hZl_norm : ∀ l, ‖Ze l‖ =
        Real.exp (((G.determination sign i).logarithm l z).re) := by
      intro l
      simp only [hZe, BandDetermination.scale, Complex.norm_exp]
    have hratio_l : ∀ l, i < l → ‖Ze l‖ ≤ ‖Ze i‖ / D := by
      intro l hil
      have hLl := G.angular_real sign i l z hil.le hz.1
      have hLi := G.angular_real sign i i z le_rfl hz.1
      have hgl := hgaps l hil
      have hdiff : ((G.determination sign i).logarithm l z).re -
          ((G.determination sign i).logarithm i z).re ≤ -gL + 2 * G.error.value u := by
        have h1 : ((G.determination sign i).logarithm l z).re ≤
            (T.test r).path.referenceLog l u + G.error.value u := by
          linarith only [(abs_le.mp hLl).2]
        have h2 : (T.test r).path.referenceLog i u - G.error.value u ≤
            ((G.determination sign i).logarithm i z).re := by
          linarith only [(abs_le.mp hLi).1]
        linarith
      have hsmall : Real.exp (-gL + 2 * G.error.value u) ≤ 1 / D := by
        have h2e : 2 * G.error.value u ≤ 1 / 5 := by linarith
        have hlogD : Real.exp (Real.log D) = D := Real.exp_log hDpos
        have hgL : gL = Real.log D + 1 / 5 := rfl
        calc Real.exp (-gL + 2 * G.error.value u) ≤ Real.exp (-Real.log D) := by
              apply Real.exp_le_exp.mpr
              linarith
          _ = 1 / D := by rw [Real.exp_neg, hlogD, one_div]
      have hfac : Real.exp (((G.determination sign i).logarithm l z).re) =
          Real.exp (((G.determination sign i).logarithm i z).re) *
            Real.exp (((G.determination sign i).logarithm l z).re -
              ((G.determination sign i).logarithm i z).re) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖Ze l‖ = Real.exp (((G.determination sign i).logarithm l z).re) := hZl_norm l
        _ = Real.exp (((G.determination sign i).logarithm i z).re) *
            Real.exp (((G.determination sign i).logarithm l z).re -
              ((G.determination sign i).logarithm i z).re) := hfac
        _ ≤ Real.exp (((G.determination sign i).logarithm i z).re) * (1 / D) :=
            mul_le_mul_of_nonneg_left
              ((Real.exp_le_exp.mpr hdiff).trans hsmall) (Real.exp_pos _).le
        _ = ‖Ze i‖ / D := by rw [hZi_norm]; ring
    have hSsum_norm : ‖∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l‖ ≤
        layerLeadCoeff A / 4 * ‖Ze i‖ := by
      have h1 : ‖∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l‖ ≤
          ∑ l ∈ Finset.univ.filter (fun l => i < l), ‖(c l : ℂ) * Ze l‖ := norm_sum_le _ _
      have h2 : ∑ l ∈ Finset.univ.filter (fun l => i < l), ‖(c l : ℂ) * Ze l‖ ≤
          ∑ l ∈ Finset.univ.filter (fun l => i < l), |c l| * (‖Ze i‖ / D) := by
        apply Finset.sum_le_sum
        intro l hl
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hratio_l l (Finset.mem_filter.mp hl).2) (abs_nonneg _)
      have h3 : ∑ l ∈ Finset.univ.filter (fun l => i < l), |c l| * (‖Ze i‖ / D) =
          (∑ l ∈ Finset.univ.filter (fun l => i < l), |c l|) * (‖Ze i‖ / D) :=
        (Finset.sum_mul _ _ _).symm
      have h4 : (∑ l ∈ Finset.univ.filter (fun l => i < l), |c l|) ≤ Ctot := by
        have hsum : (∑ l ∈ Finset.univ.filter (fun l => i < l), |c l|) ≤ ∑ l, |c l| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            simp
          · intro x _ _
            exact abs_nonneg (c x)
        exact hsum
      have hD16 : 16 * (Ctot + 1) / layerLeadCoeff A ≤ D := by
        have h1 : 16 * (Ctot + 1) / layerLeadCoeff A ≤
            max 1 (16 * (Ctot + 1) / layerLeadCoeff A) := le_max_right _ _
        linarith
      have hA0D : 16 * (Ctot + 1) ≤ layerLeadCoeff A * D := by
        have h2 := mul_le_mul_of_nonneg_left hD16 hA0.le
        have h3 : layerLeadCoeff A * (16 * (Ctot + 1) / layerLeadCoeff A) = 16 * (Ctot + 1) :=
          mul_div_cancel₀ _ hA0.ne'
        rwa [h3] at h2
      have hCtotD : Ctot / D ≤ layerLeadCoeff A / 16 := by
        rw [div_le_div_iff₀ hDpos (by norm_num : (0 : ℝ) < 16)]
        nlinarith only [hA0D, hCtot0]
      calc ‖∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l‖
          ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), ‖(c l : ℂ) * Ze l‖ := h1
        _ ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), |c l| * (‖Ze i‖ / D) := h2
        _ = (∑ l ∈ Finset.univ.filter (fun l => i < l), |c l|) * (‖Ze i‖ / D) := h3
        _ ≤ Ctot * (‖Ze i‖ / D) :=
            mul_le_mul_of_nonneg_right h4 (div_nonneg (norm_nonneg _) hDpos.le)
        _ = (Ctot / D) * ‖Ze i‖ := by ring
        _ ≤ (layerLeadCoeff A / 16) * ‖Ze i‖ :=
            mul_le_mul_of_nonneg_right hCtotD (norm_nonneg _)
        _ ≤ layerLeadCoeff A / 4 * ‖Ze i‖ := by
            apply mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hG : Real.exp L / (C' * (1 + L) ^ 5) ≤ (Ze i).re := by
      have hinward := G.inward_buffer sign i z hz.1 hz.2.2
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re :=
        Finset.sum_nonneg fun l hl => (hZpos l (Finset.mem_filter.mp hl).2.le).le
      have hwSum : 0 ≤ G.sideWeight * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) :=
        mul_nonneg G.sideWeight_positive.le hsum_nn
      have hmu : (T.test r).path.scale i u /
          (G.constant * Real.rpow ((T.test r).path.referenceLog i u) (G.sidePower + 1)) ≤
            (Ze i).re := by linarith only [hinward, hwSum]
      have hscale : (T.test r).path.scale i u = Real.exp L := rfl
      rw [hscale] at hmu
      have hrpow : Real.rpow L (G.sidePower + 1) ≤ (1 + L) ^ 5 := by
        have hsp : G.sidePower + 1 ≤ 5 := by linarith only [G.sidePower_upper]
        calc Real.rpow L (G.sidePower + 1) ≤ Real.rpow L 5 :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hsp
          _ = L ^ 5 := Real.rpow_natCast L 5
          _ ≤ (1 + L) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have hden_le : G.constant * Real.rpow L (G.sidePower + 1) ≤ C' * (1 + L) ^ 5 := by
        have hc : G.constant ≤ C' := (T.geometry_bound r).trans (le_max_right 1 T.commonBound)
        calc G.constant * Real.rpow L (G.sidePower + 1)
            ≤ C' * Real.rpow L (G.sidePower + 1) :=
              mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith) _)
          _ ≤ C' * (1 + L) ^ 5 := mul_le_mul_of_nonneg_left hrpow hC'pos.le
      have hden_pos : 0 < G.constant * Real.rpow L (G.sidePower + 1) :=
        mul_pos G.constant_positive (Real.rpow_pos_of_pos (by linarith) _)
      exact (div_le_div_of_nonneg_left (Real.exp_pos L).le hden_pos hden_le).trans hmu
    have hKl : Kr ≤ layerLeadCoeff A / 4 * ‖Ze i‖ := by
      have h1 : 4 * Kr / layerLeadCoeff A ≤ Real.exp L / (C' * (1 + L) ^ 5) :=
        le_trans (le_max_right (max M 0) _) (hTgrow L hLgrow)
      have h2 : 4 * Kr / layerLeadCoeff A ≤ ‖Ze i‖ :=
        h1.trans (hG.trans (Complex.re_le_norm _))
      have h3 : 4 * Kr ≤ layerLeadCoeff A * ‖Ze i‖ := by
        have h4 := mul_le_mul_of_nonneg_right h2 hA0.le
        have h5 : 4 * Kr ≤ ‖Ze i‖ * layerLeadCoeff A := by
          rwa [div_mul_cancel₀ (4 * Kr) hA0.ne'] at h4
        linarith
      calc Kr ≤ layerLeadCoeff A * ‖Ze i‖ / 4 := by linarith
        _ = layerLeadCoeff A / 4 * ‖Ze i‖ := by ring
    have hq_split : q = (layerLeadCoeff A : ℂ) * Ze i +
        ((∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o) := by
      rw [hq_eq, hsplit, hciA]
      ring
    have hnorm_lb : layerLeadCoeff A / 2 * ‖Ze i‖ ≤ ‖q‖ := by
      rw [hq_split]
      have h1 : ‖(∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o‖ ≤
          layerLeadCoeff A / 2 * ‖Ze i‖ := by
        have h2 := norm_add_le
          (∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) o
        linarith only [h2, hSsum_norm, ho_norm, hKl]
      have h3 : ‖(layerLeadCoeff A : ℂ) * Ze i‖ = layerLeadCoeff A * ‖Ze i‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
      have h4 := norm_add_le ((layerLeadCoeff A : ℂ) * Ze i +
        ((∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o))
        (-((∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o))
      rw [add_neg_cancel_right, norm_neg, h3] at h4
      linarith
    -- the clock lies in the requested sector
    have hq_re_lb : layerLeadCoeff A * (1 - 1 / (4 * (1 + B))) / C' * Real.exp L / (1 + L) ^ 5 -
        Kr ≤ q.re := by
      have h1 : layerLeadCoeff A * (1 - 1 / (4 * (1 + B))) / C' * Real.exp L / (1 + L) ^ 5 ≤
          layerLeadCoeff A * (1 - 1 / (4 * (1 + B))) * (Ze i).re := by
        calc layerLeadCoeff A * (1 - 1 / (4 * (1 + B))) / C' * Real.exp L / (1 + L) ^ 5
            = layerLeadCoeff A * (1 - 1 / (4 * (1 + B))) *
                (Real.exp L / (C' * (1 + L) ^ 5)) := by field_simp
          _ ≤ layerLeadCoeff A * (1 - 1 / (4 * (1 + B))) * (Ze i).re := by
              apply mul_le_mul_of_nonneg_left hG
              have h2 : (0 : ℝ) < 4 * (1 + B) := by positivity
              nlinarith only [hA0.le, hδ1.le]
      linarith only [h1, hreal]
    have hq_norm_ub : ‖q‖ ≤ 2 * layerLeadCoeff A * Real.exp 1 * Real.exp L + Kr := by
      have hZi_le : ‖Ze i‖ ≤ Real.exp (L + 1) := by
        rw [hZi_norm]
        apply Real.exp_le_exp.mpr
        have hLi := G.angular_real sign i i z le_rfl hz.1
        linarith only [(abs_le.mp hLi).2, herr]
      have h1 : ‖(layerLeadCoeff A : ℂ) * Ze i‖ ≤ layerLeadCoeff A * Real.exp (L + 1) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
        exact mul_le_mul_of_nonneg_left hZi_le hA0.le
      have h2 : ‖(∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o‖ ≤
          layerLeadCoeff A / 2 * ‖Ze i‖ := by
        have h3 := norm_add_le
          (∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) o
        linarith only [h3, hSsum_norm, ho_norm, hKl]
      have h4 : ‖q‖ ≤ ‖(layerLeadCoeff A : ℂ) * Ze i‖ +
          ‖(∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o‖ := by
        rw [hq_split]
        exact norm_add_le _ _
      have h5 : ‖(∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o‖ ≤
          layerLeadCoeff A / 2 * Real.exp (L + 1) :=
        h2.trans (mul_le_mul_of_nonneg_left hZi_le (by positivity))
      have h6 : Real.exp (L + 1) = Real.exp 1 * Real.exp L := by
        rw [Real.exp_add]
        ring
      have h7 : layerLeadCoeff A * Real.exp (L + 1) +
          layerLeadCoeff A / 2 * Real.exp (L + 1) ≤
          2 * layerLeadCoeff A * Real.exp 1 * Real.exp L + Kr := by
        rw [h6]
        have h8 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        have h9 : (0 : ℝ) ≤ Real.exp 1 * Real.exp L :=
          mul_nonneg (Real.exp_pos 1).le (Real.exp_pos L).le
        nlinarith only [hA0.le, h8, h9, hKr0]
      linarith only [h4, h1, h5, h7]
    have hq_mem : q ∈ clockSector threshold slope :=
      hTsec L hLsec q hq_re_lb hq_norm_ub
    -- the modulus dominates any fixed multiple of the leading real part
    have hcos : Real.cos (((G.determination sign i).logarithm i z).im) ≤
        (1 + 2 * C') * (G.epsilon i / (T.test r).path.rate i u) := by
      have hconst : G.constant ≤ C' := (T.geometry_bound r).trans (le_max_right 1 T.commonBound)
      exact leadFringe_cos_bound G hz herr hC'1 hconst
    have hratio_re : (Ze i).re ≤
        (1 + 2 * C') * (G.epsilon i / (T.test r).path.rate i u) * ‖Ze i‖ := by
      have h1 : (Ze i).re = Real.cos (((G.determination sign i).logarithm i z).im) * ‖Ze i‖ := by
        rw [hZi_norm]
        show (Complex.exp ((G.determination sign i).logarithm i z)).re =
          Real.cos (((G.determination sign i).logarithm i z).im) *
            Real.exp (((G.determination sign i).logarithm i z).re)
        rw [Complex.exp_re]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hcos (norm_nonneg _)
    have hmod : M * (Ze i).re ≤ ‖q‖ := by
      by_cases hM : M ≤ 0
      · have h1 : M * (Ze i).re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM hZi_pos.le
        linarith only [h1, norm_nonneg q]
      · have hMpos : 0 < M := lt_of_not_ge hM
        have hspd : 2 * (1 + 2 * C') * G.epsilon i * M / layerLeadCoeff A ≤
            (T.test r).path.rate i u := by
          have hε_le : G.epsilon i ≤ Emax := (T.test r).join_epsilon_guard i
          have h1 : 2 * (1 + 2 * C') * G.epsilon i * max M 0 / layerLeadCoeff A ≤ Rspd := by
            have h3 : 2 * (1 + 2 * C') * G.epsilon i * max M 0 ≤
                2 * (1 + 2 * C') * Emax * max M 0 := by
              have hk : 0 ≤ 2 * (1 + 2 * C') := by positivity
              have hm : 0 ≤ max M 0 := le_max_right _ _
              have hkm : 0 ≤ 2 * (1 + 2 * C') * max M 0 := mul_nonneg hk hm
              have hmain := mul_le_mul_of_nonneg_left hε_le hkm
              calc 2 * (1 + 2 * C') * G.epsilon i * max M 0
                  = (2 * (1 + 2 * C') * max M 0) * G.epsilon i := by ring
                _ ≤ (2 * (1 + 2 * C') * max M 0) * Emax := hmain
                _ = 2 * (1 + 2 * C') * Emax * max M 0 := by ring
            have h4 := div_le_div_of_nonneg_right h3 hA0.le
            exact h4.trans (by
              dsimp only [Rspd]
              exact le_max_right 0 _)
          have h2 : Rspd ≤ (T.test r).path.rate i u := hRspd
          simpa only [max_eq_left hMpos.le] using h1.trans h2
        have hspd2 : 2 * (1 + 2 * C') * G.epsilon i * M ≤
            (T.test r).path.rate i u * layerLeadCoeff A := by
          have h3 := mul_le_mul_of_nonneg_right hspd hA0.le
          have h4 : 2 * (1 + 2 * C') * G.epsilon i * M ≤
              (T.test r).path.rate i u * layerLeadCoeff A := by
            rwa [div_mul_cancel₀ (2 * (1 + 2 * C') * G.epsilon i * M) hA0.ne'] at h3
          linarith
        calc M * (Ze i).re
            ≤ M * ((1 + 2 * C') * (G.epsilon i / (T.test r).path.rate i u) * ‖Ze i‖) :=
              mul_le_mul_of_nonneg_left hratio_re hMpos.le
          _ = (M * (1 + 2 * C') * G.epsilon i / (T.test r).path.rate i u) * ‖Ze i‖ := by ring
          _ ≤ (layerLeadCoeff A / 2) * ‖Ze i‖ := by
              apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [div_le_iff₀ hΛpos]
              nlinarith only [hspd2]
          _ ≤ ‖q‖ := hnorm_lb
    have hgrow : M ≤ (Ze i).re := by
      have h1 : max M 0 ≤ Real.exp L / (C' * (1 + L) ^ 5) :=
        le_trans (le_max_left (max M 0) _) (hTgrow L hLgrow)
      exact (le_max_left M 0).trans (h1.trans hG)
    exact ⟨hq_mem, hreal, hmod, hgrow⟩


end Hilbert16.OneRateLayers
