import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.Separation.GoodPhase
/-! # Phases of the scales on the outer leading fringe -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A determination scale has positive real part on the own band. -/
private theorem fringePhase_scale_re_pos {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale j z).re := by
  refine lt_of_lt_of_le ?_ (G.retained_buffer sign j j z le_rfl hz)
  have hL := G.reference_positive sign j j z.re hz.1
  exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)

/-- On one vertical slice of a band, the owning phase is Lipschitz with
constant `(1 + error) * rate`. -/
private theorem fringePhase_signedPhase_abs_sub_le {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F}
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
fixed multiple of `epsilon / rate`, and the owning phase lies in `[-π/2, π/2]`
once the rate is large against `epsilon`. -/
private theorem fringePhase_bounds {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {i : Fin m} {z : ℂ} {C' : ℝ}
    (hz : z ∈ (G.room sign i).fringe)
    (herror : G.error.value z.re ≤ 1 / 10)
    (hC'1 : 1 ≤ C') (hconst : G.constant ≤ C')
    (hΛ : 40 * C' * G.epsilon i ≤ P.rate i z.re) :
    |((G.determination sign i).logarithm i z).im| ≤ Real.pi / 2 ∧
      Real.cos (((G.determination sign i).logarithm i z).im) ≤
        (1 + 2 * C') * (G.epsilon i / P.rate i z.re) := by
  let u := z.re
  let v := signedHeight sign z
  let ε := G.epsilon i
  let Λ := P.rate i u
  let good := (G.room sign i).good u
  have hΛ' : 40 * C' * ε ≤ Λ := hΛ
  have herror' : G.error.value u ≤ 1 / 10 := herror
  have hstart : (G.room sign i).start < u := hz.1.1
  have hεpos : 0 < ε := G.epsilon_positive i
  have hΛpos : 0 < Λ := G.rates_positive sign i u hstart
  have herr0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have herr1 : G.error.value u < 1 := by linarith
  have hgoodpos : 0 < good := ((G.room sign i).collar_small u hstart).1
  have hv_upper : v < (G.room sign i).upper u := hz.1.2.2
  have hgood_mem : atHeight sign u good ∈ (G.room sign i).domain :=
    Hilbert16.Separation.good_height_mem_band (G.room sign i) hstart
  have hgood_bounds :=
    (Hilbert16.Separation.atHeight_mem_band_iff (G.room sign i) u good).mp hgood_mem
  have hgood_lower : (G.room sign i).lower u < good := hgood_bounds.2.1
  have hgood_upper : good < (G.room sign i).upper u := hgood_bounds.2.2
  have hz_at : z = atHeight sign u v :=
    (Hilbert16.Separation.atHeight_signedHeight sign z).symm
  have hmono :=
    (Hilbert16.Separation.signedPhase_strictMonoOn G hstart (le_refl i) herr1).monotoneOn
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
  have key : Real.cos (φ v) ≤ (1 + 2 * C') * (ε / Λ) ∧ -(1 / 20) ≤ φ v ∧
      φ v ≤ Real.pi / 2 := by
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
        have hpos := fringePhase_scale_re_pos G htmem
        have hcos0 : Real.cos (((G.determination sign i).logarithm i (atHeight sign u t)).im) = 0 := by
          rw [← hcos_phase t, hφt, Real.cos_pi_div_two]
        rw [BandDetermination.scale, Complex.exp_re, hcos0, mul_zero] at hpos
        exact absurd hpos (lt_irrefl 0)
      have hcos_le : Real.cos (φ v) ≤ Real.cos (φ good) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hphase_good.1.le
          (hφ_le_pi2.trans (by linarith [Real.pi_pos])) hφ_le
      have hεΛ0 : 0 ≤ ε / Λ := div_nonneg hεpos.le hΛpos.le
      have hone : 1 ≤ 1 + 2 * C' := by linarith
      have hcosv : Real.cos (φ v) ≤ (1 + 2 * C') * (ε / Λ) := by
        calc Real.cos (φ v) ≤ Real.cos (φ good) := hcos_le
          _ = ε / Λ := hcos_good
          _ ≤ (1 + 2 * C') * (ε / Λ) := by nlinarith
      exact ⟨hcosv, by linarith [hphase_good.1], hφ_le_pi2⟩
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
      have hlip := fringePhase_signedPhase_abs_sub_le G hstart (a := v) (b := good) hv_mem
        hgood_mem'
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
      have hC2 : 2 * C' * (ε / Λ) ≤ 1 / 20 := by
        rw [show 2 * C' * (ε / Λ) = (2 * C' * ε) / Λ by ring, div_le_iff₀ hΛpos]
        linarith
      have hlow : -(1 / 20) ≤ φ v := by
        have h1 := (abs_le.mp hdiff).1
        linarith [hterm, hC2, hphase_good.1]
      have hup : φ v ≤ Real.pi / 2 := by
        have hmv : φ v ≤ φ good := hmono hv_mem hgood_mem' hvgood.le
        linarith [hphase_good.2, hmv]
      exact ⟨hfinal, hlow, hup⟩
  obtain ⟨hcosv, hlow, hup⟩ := key
  have hθφ : φ v = lateralSign sign * ((G.determination sign i).logarithm i z).im := by
    rw [hz_at]
    rfl
  have hcosθ : Real.cos (((G.determination sign i).logarithm i z).im) = Real.cos (φ v) := by
    rw [hz_at, ← hcos_phase v]
  have hlat : |lateralSign sign| = 1 := by
    cases sign <;> simp [lateralSign]
  have hθabs : |((G.determination sign i).logarithm i z).im| ≤ Real.pi / 2 := by
    have h1 : |lateralSign sign * ((G.determination sign i).logarithm i z).im| ≤ Real.pi / 2 := by
      rw [← hθφ]
      exact abs_le.mpr ⟨by linarith [Real.two_le_pi], hup⟩
    rwa [abs_mul, hlat, one_mul] at h1
  exact ⟨hθabs, by rw [hcosθ]; exact hcosv⟩

/-- Half the circle constant is at most `8/5`: a Taylor bound for the cosine at `4/5`
gives `cos (8/5) < 0`, and the cosine is nonnegative on `[-π/2, π/2]`. -/
private theorem fringePhase_half_pi_le : Real.pi / 2 ≤ 8 / 5 := by
  have hb : |Real.cos (4 / 5) - (1 - (4 / 5 : ℝ) ^ 2 / 2)| ≤ |(4 / 5 : ℝ)| ^ 4 * (5 / 96) :=
    Real.cos_bound (by norm_num [abs_of_pos])
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at hb
  have hb' := abs_le.mp hb
  norm_num at hb'
  have hcos2 : Real.cos (8 / 5) = 2 * Real.cos (4 / 5) ^ 2 - 1 := by
    rw [show (8 / 5 : ℝ) = 2 * (4 / 5) by norm_num, Real.cos_two_mul]
  have hneg : Real.cos (8 / 5) < 0 := by
    rw [hcos2]
    nlinarith [hb'.1, hb'.2]
  by_contra h
  push_neg at h
  have h0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (x := 8 / 5) (by linarith [Real.pi_pos]) h.le
  linarith

/-- Two real numbers: the imaginary part of the owning logarithm is at most `π/2` in
modulus, the dependent logarithm's imaginary part is controlled by the angular
error and the rate ratio, and this gives the bound `2`. -/
private theorem fringePhase_imag_bound {θ0 θl t Λi Λl e : ℝ}
    (hΛi : 0 < Λi) (hΛl : 0 < Λl) (hrate : Λl < Λi) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10)
    (hθ0 : |θ0| ≤ Real.pi / 2)
    (hA : |θ0 - t * Λi| ≤ e * |t| * Λi)
    (hB : |θl - t * Λl| ≤ e * |t| * Λl) :
    |θl| ≤ 2 := by
  have hA' : |t * Λi| - |θ0| ≤ |θ0 - t * Λi| := by
    have := abs_sub_abs_le_abs_sub (t * Λi) θ0
    rwa [abs_sub_comm] at this
  rw [abs_mul, abs_of_pos hΛi] at hA'
  have hB' : |θl| - |t * Λl| ≤ |θl - t * Λl| := abs_sub_abs_le_abs_sub θl (t * Λl)
  rw [abs_mul, abs_of_pos hΛl] at hB'
  have hX0 : 0 ≤ |t| * Λi := mul_nonneg (abs_nonneg t) hΛi.le
  have hYX : |t| * Λl ≤ |t| * Λi := mul_le_mul_of_nonneg_left hrate.le (abs_nonneg t)
  have h4 : 0 ≤ (1 + e) * (|t| * Λi - |t| * Λl) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hYX)
  have hk : 0 ≤ (11 / 9 * (1 - e) - (1 + e)) * (|t| * Λi) :=
    mul_nonneg (by linarith) hX0
  have hθ0' : |θ0| ≤ 8 / 5 := hθ0.trans fringePhase_half_pi_le
  nlinarith [hA', hB', hA, hB, hθ0', h4, hk, he0, he1]

/-- On the fringe of the outer leading band `i`, beyond one threshold of the family: the leading
scale is at least `M` times its real part (the owning phase is close to `π/2`), and the node
logarithms of the dependent nodes from `i` on have imaginary parts at most `2`.

Proof sketch: `M Re Z_i ≤ ‖Z_i‖`: copy `leadFringe_cos_bound` and `signedPhase_abs_sub_le`
(private in `OneRateLayers/Pending/LeadFringeClock.lean:83–298`) and the `hcos`, `hratio_re`, `hmod`
steps there (`cos (Im log_i) ≤ (1 + 2C') ε_i / Λ_i`, readiness on `(.speed i, R)`,
`T.speed_comparisons`, `join_epsilon_guard`). Phases: the scales at the input are the determination's
(`flagScales_input_eq_scale_local`, `hrooms`), so by `dependency_identity` of the band determination
and the chart backgrounds, `nodeScaleLog E l (input z) = (det sign i).logarithm l z` for dependent
`l`. From the proof of `leadFringe_cos_bound`, the signed phase `φ = lateralSign · Im log_i` lies in
`[φ(good) − 2C'ε_i/Λ_i, π/2]` with `0 < φ(good)`; with `Λ_i ≥ 40 C' ε_max` it gives `|Im log_i| ≤ 8/5`.
`angular_imaginary` at `l = i` gives `|z.im| Λ_i ≤ |Im log_i| / (1 − error)`, and at `l ≥ i` with
`real_rate_order` (`Λ_l ≤ Λ_i`): `|Im log_l| ≤ (1 + error) |z.im| Λ_l ≤ 2` for `error ≤ 1/20`.
Source: `02-flags.tex:355–404,581–634`; `07-regular.tex:449–457`. -/
theorem additive_leadFringe_phase (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (M : ℝ) :
    ∃ H₀ : RateThreshold m, (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i' z, z ∈ ((T.test i').geometry.room sign (additiveOuterLeadNode hmodel G)).fringe →
        H₀.Ready (T.test i').path z.re →
        M * (flagScales (additiveChartExtension G) ((T.test i').input z)
            (additiveOuterLeadNode hmodel G)).re ≤
          ‖flagScales (additiveChartExtension G) ((T.test i').input z) (additiveOuterLeadNode hmodel G)‖ ∧
        ∀ l : Fin m, additiveOuterLeadNode hmodel G ≤ l → l ∉ Set.range F.freeNode →
          |(nodeScaleLog (additiveChartExtension G) l ((T.test i').input z)).im| ≤ 2 := by
  generalize hi0 : additiveOuterLeadNode hmodel G = i0
  obtain ⟨C', hC'1, hC'⟩ : ∃ C' : ℝ, 1 ≤ C' ∧ T.commonBound ≤ C' :=
    ⟨max 1 T.commonBound, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Emax, hEmax⟩ : ∃ E : ℝ, ∀ i' : ι, (T.test i').geometry.epsilon i0 ≤ E :=
    ⟨(additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.maximumJoinEpsilon i0,
      fun i' => (T.test i').join_epsilon_guard i0⟩
  obtain ⟨c, hc40, hcM⟩ : ∃ c : ℝ, 40 * C' * Emax ≤ c ∧ M * (1 + 2 * C') * Emax ≤ c :=
    ⟨max (40 * C' * Emax) (M * (1 + 2 * C') * Emax), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u : ℝ, U ≤ u → T.geometry_error.value u ≤ 1 / 10 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num)))
  have hm : 0 < m := Fin.pos i0
  obtain ⟨last, hlast_val⟩ : ∃ l : Fin m, l.val + 1 = m :=
    ⟨⟨m - 1, by omega⟩, Nat.sub_add_cancel hm⟩
  refine ⟨⟨[(RateExpression.speed i0, c), (RateExpression.logarithm last, Real.exp U)]⟩, ?_, ?_⟩
  · intro e he
    simp at he
    rcases he with h | h
    · obtain ⟨t, ht, h'⟩ := T.speed_comparisons i0
      exact ⟨t, ht, by rw [h]; exact h'.symm⟩
    · obtain ⟨t, ht, h'⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, by rw [h]; exact h'.symm⟩
  · intro i' z hz hready
    have hzdom : z ∈ ((T.test i').geometry.room sign i0).domain := hz.1
    have hstart : ((T.test i').geometry.room sign i0).start < z.re := hzdom.1
    have hPstart : (T.test i').path.start < z.re := by
      have h1 := (T.test i').geometry.common_start sign i0
      have h2 := (T.test i').geometry.path_start
      linarith
    have hUz : U ≤ z.re := by
      have hlast_eq : (T.test i').path.smallestNode = last := by
        apply Fin.ext
        have h := (T.test i').path.smallest_last
        omega
      have h := hready (RateExpression.logarithm last, Real.exp U) (by simp)
      change Real.exp U ≤ (T.test i').path.referenceLog last z.re at h
      rw [← hlast_eq, (T.test i').path.smallest_log z.re hPstart, Real.exp_le_exp] at h
      exact h
    have hUe : (T.test i').geometry.error.value z.re ≤ 1 / 10 :=
      (T.geometry_error_bound i' z.re ((T.test i').cut_le_re_of_mem_room hzdom)).trans (hU z.re hUz)
    have hspeed : c ≤ (T.test i').path.rate i0 z.re :=
      hready (RateExpression.speed i0, c) (by simp)
    have hεle : (T.test i').geometry.epsilon i0 ≤ Emax := hEmax i'
    have hΛpos : 0 < (T.test i').path.rate i0 z.re :=
      (T.test i').geometry.rates_positive sign i0 z.re hstart
    have hεΛ : 40 * C' * (T.test i').geometry.epsilon i0 ≤ (T.test i').path.rate i0 z.re := by
      have h1 : 40 * C' * (T.test i').geometry.epsilon i0 ≤ 40 * C' * Emax :=
        mul_le_mul_of_nonneg_left hεle (by linarith)
      linarith
    have hconst : (T.test i').geometry.constant ≤ C' := (T.geometry_bound i').trans hC'
    obtain ⟨hθabs, hcos⟩ := fringePhase_bounds (T.test i').geometry hz hUe hC'1 hconst hεΛ
    have hbg : ∀ l, ((T.test i').geometry.determination sign i0).background z l =
        (additiveChartExtension G).background ((T.test i').ordinary.value z) l :=
      (hrooms i').1 sign i0 z hzdom
    have hflag : ∀ l : Fin m, flagScales (additiveChartExtension G) ((T.test i').input z) l =
        ((T.test i').geometry.determination sign i0).scale l z :=
      fun l => flagScales_input_eq_scale_local (additiveChartExtension G) (T.test i') hzdom hbg l
    have hdet : z ∈ ((T.test i').geometry.determination sign i0).domain :=
      (T.test i').geometry.domain_inside sign i0 hzdom
    refine ⟨?_, ?_⟩
    · have hcos0 : 0 ≤ Real.cos (((T.test i').geometry.determination sign i0).logarithm i0 z).im :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hθabs).1 (abs_le.mp hθabs).2
      have hMc : M * Real.cos (((T.test i').geometry.determination sign i0).logarithm i0 z).im ≤ 1 := by
        rcases le_total M 0 with hM | hM
        · nlinarith [mul_nonneg (neg_nonneg.mpr hM) hcos0]
        · have h1 := mul_le_mul_of_nonneg_left hcos hM
          have h2 : M * ((1 + 2 * C') * ((T.test i').geometry.epsilon i0 /
              (T.test i').path.rate i0 z.re)) ≤ 1 := by
            rw [show M * ((1 + 2 * C') * ((T.test i').geometry.epsilon i0 /
                (T.test i').path.rate i0 z.re)) =
                (M * (1 + 2 * C') * (T.test i').geometry.epsilon i0) /
                (T.test i').path.rate i0 z.re by ring, div_le_one hΛpos]
            have h3 : M * (1 + 2 * C') * (T.test i').geometry.epsilon i0 ≤
                M * (1 + 2 * C') * Emax :=
              mul_le_mul_of_nonneg_left hεle (mul_nonneg hM (by linarith))
            linarith
          linarith
      rw [hflag i0]
      unfold BandDetermination.scale
      rw [Complex.exp_re, Complex.norm_exp]
      have hEpos := Real.exp_pos (((T.test i').geometry.determination sign i0).logarithm i0 z).re
      have := mul_le_mul_of_nonneg_left hMc hEpos.le
      nlinarith [this]
    · intro l hle hl
      have hnode : nodeScaleLog (additiveChartExtension G) l ((T.test i').input z) =
          ((T.test i').geometry.determination sign i0).logarithm l z := by
        unfold nodeScaleLog
        rw [complexOrdinaryPart_test_input_local, ← hbg l]
        simp only [hflag, BandDetermination.scale]
        rw [((T.test i').geometry.determination sign i0).dependency_identity z hdet l hl]
      rw [hnode]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq]
        linarith [hθabs, fringePhase_half_pi_le]
      · have hratelt : (T.test i').path.rate l z.re < (T.test i').path.rate i0 z.re :=
          (T.test i').geometry.real_rate_order sign i0 i0 l z.re hstart hlt
        have hstartl : ((T.test i').geometry.room sign l).start < z.re := by
          have h1 := (T.test i').geometry.common_start sign l
          have h2 := (T.test i').geometry.common_start sign i0
          linarith
        have hΛl : 0 < (T.test i').path.rate l z.re :=
          (T.test i').geometry.rates_positive sign l z.re hstartl
        have hA := (T.test i').geometry.angular_imaginary sign i0 i0 z le_rfl hzdom
        have hB := (T.test i').geometry.angular_imaginary sign i0 l z hle hzdom
        exact fringePhase_imag_bound hΛpos hΛl hratelt
          ((T.test i').geometry.error.nonnegative z.re) hUe hθabs hA hB

end Hilbert16.AdditiveA
