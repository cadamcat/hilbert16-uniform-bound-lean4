import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A linear function of `log` is eventually below any positive multiple of
`exp x / (1 + x) ^ pw`. -/
private lemma eventually_const_mul_log_le_exp_div (C : ℝ) (pw : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ Real.exp x / (1 + x) ^ pw := by
  have hmain : ∀ᶠ x : ℝ in atTop, |C| * 2 ^ pw ≤ Real.exp x / x ^ (pw + 1) :=
    (Real.tendsto_exp_div_pow_atTop (pw + 1)).eventually
      (eventually_ge_atTop (|C| * 2 ^ pw))
  filter_upwards [hmain, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hxpow : 0 < x ^ (pw + 1) := pow_pos hx0 _
  have h1 : |C| * 2 ^ pw * x ^ (pw + 1) ≤ Real.exp x := by
    have h := (le_div_iff₀ hxpow).mp hx
    linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogx : Real.log x ≤ x := Real.log_le_self hx0.le
  have hClog : C * Real.log x ≤ |C| * x := by
    have habs : C * Real.log x ≤ |C * Real.log x| := le_abs_self _
    rw [abs_mul, abs_of_nonneg hlogx0] at habs
    have hmul : |C| * Real.log x ≤ |C| * x := mul_le_mul_of_nonneg_left hlogx (abs_nonneg C)
    linarith
  have hle1 : 1 + x ≤ 2 * x := by linarith
  have h2 : (1 + x) ^ pw ≤ (2 * x) ^ pw := pow_le_pow_left₀ (by linarith) hle1 pw
  have h3 : (2 * x) ^ pw = 2 ^ pw * x ^ pw := mul_pow 2 x pw
  have hb : C * Real.log x * (1 + x) ^ pw ≤ |C| * 2 ^ pw * x ^ (pw + 1) := by
    have hm := mul_le_mul hClog h2 (by positivity) (by positivity)
    calc C * Real.log x * (1 + x) ^ pw
        ≤ |C| * x * (2 * x) ^ pw := hm
      _ = |C| * 2 ^ pw * x ^ (pw + 1) := by rw [h3, pow_succ]; ring
  have hbase : 0 < (1 + x) ^ pw := by positivity
  exact (le_div_iff₀ hbase).mpr (le_trans hb h1)

/-- The logarithm of a polylogarithmically weighted linear function is eventually
below any positive multiple of `exp x / (1 + x) ^ pw`. -/
private lemma exists_log_polylog_le_exp' (M : ℝ) (pw : ℕ) (eps : ℝ) (hM : 0 ≤ M) (heps : 0 < eps) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      Real.log (2 + M * x * (1 + Real.log x) ^ pw) ≤ eps * Real.exp x / (1 + x) ^ pw := by
  set D : ℝ := max (Real.log (2 + M)) ((pw : ℝ) + 1) with hD
  have hM2 : 0 < 2 + M := by linarith
  have hD0 : 0 ≤ D :=
    le_trans (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + M)) (le_max_left _ _)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp
    (eventually_const_mul_log_le_exp_div (2 * D / eps) pw)
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  refine ⟨max x₁ (Real.exp 1 + 1), ?_, ?_⟩
  · have := le_max_right x₁ (Real.exp 1 + 1)
    linarith
  intro x hx
  have hx₁' : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (by linarith)
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have hle : 1 + Real.log x ≤ x := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith
  have hbase0 : 0 ≤ 1 + Real.log x := by linarith
  have hpow : (1 + Real.log x) ^ pw ≤ x ^ pw := pow_le_pow_left₀ hbase0 hle pw
  have hstep1 : M * x * (1 + Real.log x) ^ pw ≤ M * x ^ (pw + 1) := by
    have hm : M * x * (1 + Real.log x) ^ pw ≤ M * x * x ^ pw :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    calc M * x * (1 + Real.log x) ^ pw ≤ M * x * x ^ pw := hm
      _ = M * x ^ (pw + 1) := by rw [pow_succ]; ring
  have hstep2 : 2 + M * x * (1 + Real.log x) ^ pw ≤ 2 + M * x ^ (pw + 1) := by
    linarith [hstep1]
  have hstep3 : 2 + M * x ^ (pw + 1) ≤ (2 + M) * x ^ (pw + 1) := by
    have hx1' : 1 ≤ x ^ (pw + 1) := one_le_pow₀ hx1
    nlinarith [hx1']
  have harg : 0 < 2 + M * x * (1 + Real.log x) ^ pw := by positivity
  have harg2 : 0 < 2 + M * x ^ (pw + 1) := by
    have hx1' : 1 ≤ x ^ (pw + 1) := one_le_pow₀ hx1
    nlinarith [hx1']
  have hxm := hx₁ x hx₁'
  have heq : eps * (2 * D / eps * Real.log x) = 2 * D * Real.log x := by
    field_simp
  have hcross : 2 * D * Real.log x ≤ eps * Real.exp x / (1 + x) ^ pw := by
    have h := mul_le_mul_of_nonneg_left hxm heps.le
    rw [heq] at h
    calc 2 * D * Real.log x ≤ eps * (Real.exp x / (1 + x) ^ pw) := h
      _ = eps * Real.exp x / (1 + x) ^ pw := by rw [mul_div_assoc]
  calc Real.log (2 + M * x * (1 + Real.log x) ^ pw)
      ≤ Real.log (2 + M * x ^ (pw + 1)) := Real.log_le_log harg hstep2
    _ ≤ Real.log ((2 + M) * x ^ (pw + 1)) := Real.log_le_log harg2 hstep3
    _ = Real.log (2 + M) + ((pw : ℝ) + 1) * Real.log x := by
        rw [Real.log_mul (ne_of_gt hM2) (by positivity), Real.log_pow]
        push_cast
        ring
    _ ≤ 2 * D * Real.log x := by
        have h1 : Real.log (2 + M) ≤ D := le_max_left _ _
        have h2' : ((pw : ℝ) + 1) ≤ D := le_max_right _ _
        have h3 : D ≤ D * Real.log x := by
          have hm := mul_le_mul_of_nonneg_left hlogx1 hD0
          simpa using hm
        have h4 : ((pw : ℝ) + 1) * Real.log x ≤ D * Real.log x :=
          mul_le_mul_of_nonneg_right h2' hlogx0
        calc Real.log (2 + M) + ((pw : ℝ) + 1) * Real.log x
            ≤ D * Real.log x + D * Real.log x := add_le_add (le_trans h1 h3) h4
          _ = 2 * D * Real.log x := by ring
    _ ≤ eps * Real.exp x / (1 + x) ^ pw := hcross

/- The angular speed of the node `kb` is polylogarithmic in `ℓ = referenceLog kb u` (`real_rate_bounds`),
while the real part of its scale is at least `exp ℓ / (1 + ℓ) ^ pw` (`retained_buffer`, the node being at or
after the band `j`). The logarithm of a polylogarithm is eventually below any positive multiple of
`exp ℓ / (1 + ℓ) ^ pw`, so it stays below `eps` times that lower bound of the scale's real part beyond a
threshold on `ℓ`. -/
/-- On a band room the logarithm of the angular speed of a node at or after the band is at most any fixed multiple of
the real part of that node's scale, beyond common thresholds. Source: `02-flags.tex:621–633`; `08-mixed.tex:609–613,
1009–1032`. -/
theorem log_rate_le_scale_of_le (j kb : Fin m) (hjk : j ≤ kb) (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) (eps : ℝ) (heps : 0 < eps) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, TestControls M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        Real.log (2 + T.path.rate kb z.re) ≤
          eps * ((T.geometry.determination sign j).scale kb z).re := by
  obtain ⟨x₀, -, hx₀⟩ := exists_log_polylog_le_exp' (max M 0) pw eps (le_max_right _ _) heps
  refine ⟨⟨[(.logarithm kb, x₀)]⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inl ⟨kb, rfl⟩
  intro T hT sign z hz hready
  obtain ⟨hconst, hbuf, hpoly, -⟩ := hT
  set u := z.re with hudef
  have hstart : (T.geometry.room sign j).start < u := hz.1
  have hℓ1 : 1 < T.path.referenceLog kb u := T.geometry.reference_positive sign j kb u hstart
  have hratepos : 0 < T.path.rate kb u := by
    have h := (T.geometry.real_rate_bounds sign j kb u hstart).1
    have hc : 0 < T.geometry.constant := T.geometry.constant_positive
    have : 0 < T.path.referenceLog kb u / T.geometry.constant := by positivity
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le T.geometry.constant_positive hconst
  have hMmax : max M 0 = M := max_eq_left hMpos.le
  have hxq : x₀ ≤ T.path.referenceLog kb u := hready _ (List.mem_singleton_self _)
  set ℓ := T.path.referenceLog kb u with hℓdef
  have hlogℓ0 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1.le
  -- the polylogarithmic bound of the angular speed of node `kb`
  have hrb := (T.geometry.real_rate_bounds sign j kb u hstart).2
  have hpowL : (1 + Real.log ℓ) ^ T.geometry.polylogPower ≤ (1 + Real.log ℓ) ^ pw :=
    pow_le_pow_right₀ (by linarith) hpoly
  have hspeed : T.path.rate kb u ≤ M * ℓ * (1 + Real.log ℓ) ^ pw := by
    calc T.path.rate kb u
        ≤ T.geometry.constant * ℓ * (1 + Real.log ℓ) ^ T.geometry.polylogPower := hrb
      _ ≤ M * ℓ * (1 + Real.log ℓ) ^ pw := by
          have h1 : 0 ≤ (1 + Real.log ℓ) ^ T.geometry.polylogPower := by positivity
          have h2 : T.geometry.constant * ℓ ≤ M * ℓ :=
            mul_le_mul_of_nonneg_right hconst (by linarith : (0 : ℝ) ≤ ℓ)
          calc T.geometry.constant * ℓ * (1 + Real.log ℓ) ^ T.geometry.polylogPower
              ≤ M * ℓ * (1 + Real.log ℓ) ^ T.geometry.polylogPower :=
                mul_le_mul_of_nonneg_right h2 h1
            _ ≤ M * ℓ * (1 + Real.log ℓ) ^ pw :=
                mul_le_mul_of_nonneg_left hpowL (by positivity)
  -- the eventual domination of the logarithm of a polylogarithm by the exponential
  have hlogstep : Real.log (2 + T.path.rate kb u) ≤
      Real.log (2 + M * ℓ * (1 + Real.log ℓ) ^ pw) :=
    Real.log_le_log (by linarith) (by linarith)
  have hfinal : Real.log (2 + T.path.rate kb u) ≤ eps * Real.exp ℓ / (1 + ℓ) ^ pw := by
    calc Real.log (2 + T.path.rate kb u)
        ≤ Real.log (2 + M * ℓ * (1 + Real.log ℓ) ^ pw) := hlogstep
      _ ≤ eps * Real.exp ℓ / (1 + ℓ) ^ pw := by
          have h := hx₀ ℓ hxq
          rwa [hMmax] at h
  -- the retained buffer bounds the real part of the scale from below
  have hZ : Real.exp ℓ / (1 + ℓ) ^ pw ≤ ((T.geometry.determination sign j).scale kb z).re := by
    have h := T.geometry.retained_buffer sign j kb z hjk hz
    have hpos : 0 < (1 + ℓ) ^ T.geometry.bufferPower := by positivity
    calc Real.exp ℓ / (1 + ℓ) ^ pw
        ≤ Real.exp ℓ / (1 + ℓ) ^ T.geometry.bufferPower := by
          apply div_le_div_of_nonneg_left (Real.exp_pos ℓ).le hpos
          exact pow_le_pow_right₀ (by linarith) hbuf
      _ = T.path.scale kb u / (1 + T.path.referenceLog kb u) ^ T.geometry.bufferPower := by
          rw [FreePath.scale, hℓdef]
      _ ≤ ((T.geometry.determination sign j).scale kb z).re := h
  calc Real.log (2 + T.path.rate kb u)
      ≤ eps * Real.exp ℓ / (1 + ℓ) ^ pw := hfinal
    _ = eps * (Real.exp ℓ / (1 + ℓ) ^ pw) := by rw [mul_div_assoc]
    _ ≤ eps * ((T.geometry.determination sign j).scale kb z).re :=
        mul_le_mul_of_nonneg_left hZ heps.le

end Hilbert16.MixedLayers
