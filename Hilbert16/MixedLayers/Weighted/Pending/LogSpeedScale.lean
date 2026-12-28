import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- On a band room the logarithm of the band's angular speed is at most any fixed multiple of the real
part of its scale, beyond common thresholds. Source: `02-flags.tex:621–633`; `08-mixed.tex:609–613`. -/
theorem log_rate_le_scale (j : Fin m) (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) (eps : ℝ) (heps : 0 < eps) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, TestControls M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        Real.log (2 + T.path.rate j z.re) ≤
          eps * ((T.geometry.determination sign j).scale j z).re := by
  let C : ℝ := |M| + 2
  let N : ℕ := 2 * pw + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hK : 0 < C * 2 ^ N := mul_pos hC (by positivity)
  have hpoly := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
  have hsmall : ∀ᶠ x : ℝ in atTop, x ^ N * Real.exp (-x) < eps / (C * 2 ^ N) :=
    hpoly.eventually (gt_mem_nhds (div_pos heps hK))
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 hsmall
  let x₀ := max 1 x₁
  have hlarge (x : ℝ) (hx : x₀ ≤ x) : C * (1 + x) ^ (pw + 1) ≤
      eps * Real.exp x / (1 + x) ^ pw := by
    have hx₁' : x₁ ≤ x := (le_max_right 1 x₁).trans hx
    have hx0 : 1 ≤ x := (le_max_left 1 x₁).trans hx
    have hterm : x ^ N * Real.exp (-x) < eps / (C * 2 ^ N) := hx₁ x hx₁'
    have hscaled : C * 2 ^ N * (x ^ N * Real.exp (-x)) < eps := by
      calc
        C * 2 ^ N * (x ^ N * Real.exp (-x)) <
            C * 2 ^ N * (eps / (C * 2 ^ N)) := mul_lt_mul_of_pos_left hterm hK
        _ = eps := by field_simp
    have hbase : 1 + x ≤ 2 * x := by linarith
    have hpow : (1 + x) ^ N ≤ (2 * x) ^ N :=
      pow_le_pow_left₀ (by linarith) hbase N
    have hscale : C * ((1 + x) ^ N * Real.exp (-x)) ≤
        C * 2 ^ N * (x ^ N * Real.exp (-x)) := by
      calc
        C * ((1 + x) ^ N * Real.exp (-x)) ≤
            C * ((2 * x) ^ N * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (by positivity)) hC.le
        _ = C * 2 ^ N * (x ^ N * Real.exp (-x)) := by rw [mul_pow]; ring
    have hneg : C * (1 + x) ^ N * Real.exp (-x) < eps := by
      calc
        C * (1 + x) ^ N * Real.exp (-x) =
            C * ((1 + x) ^ N * Real.exp (-x)) := by ring
        _ ≤ C * 2 ^ N * (x ^ N * Real.exp (-x)) := hscale
        _ < eps := hscaled
    have hdom : C * (1 + x) ^ N < eps * Real.exp x := by
      have hmul := mul_lt_mul_of_pos_right hneg (Real.exp_pos x)
      have heq : (C * (1 + x) ^ N * Real.exp (-x)) * Real.exp x =
          C * (1 + x) ^ N := by
        calc
          (C * (1 + x) ^ N * Real.exp (-x)) * Real.exp x =
              C * (1 + x) ^ N * (Real.exp (-x) * Real.exp x) := by ring
          _ = C * (1 + x) ^ N := by rw [← Real.exp_add]; simp
      rw [heq] at hmul
      exact hmul
    have hN : N = (pw + 1) + pw := by dsimp [N]; omega
    have hpower : (1 + x) ^ N = (1 + x) ^ (pw + 1) * (1 + x) ^ pw := by
      rw [hN, pow_add]
    apply (le_div_iff₀ (pow_pos (by linarith : 0 < 1 + x) pw)).2
    calc
      C * (1 + x) ^ (pw + 1) * (1 + x) ^ pw =
          C * ((1 + x) ^ (pw + 1) * (1 + x) ^ pw) := by ring
      _ = C * (1 + x) ^ N := by rw [← hpower]
      _ ≤ eps * Real.exp x := hdom.le
  let H : RateThreshold m := ⟨[(RateExpression.logarithm j, x₀)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    have he' : e = (RateExpression.logarithm j, x₀) := by
      simpa [H] using he
    left
    exact ⟨j, congrArg Prod.fst he'⟩
  · intro T hT sign z hz hready
    obtain ⟨hconstant, hbuffer, hpolybound, _herr⟩ := hT
    let G := T.geometry
    let u := z.re
    let ℓ := T.path.referenceLog j u
    let Y := 1 + ℓ
    have hroomstart : (G.room sign j).start < u := by simpa [u] using hz.1
    have hreadyLog : x₀ ≤ ℓ := by
      have h := hready (RateExpression.logarithm j, x₀) (by simp [H])
      exact h
    have hℓ : 1 < ℓ := G.reference_positive sign j j u hroomstart
    have hY : 1 ≤ Y := by dsimp [Y]; linarith
    have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
    have hYpower : 1 ≤ Y ^ (pw + 1) := one_le_pow₀ hY
    have hrateLower : 0 < T.path.rate j u := by
      have h := (G.real_rate_bounds sign j j u hroomstart).1
      have hconstpos := G.constant_positive
      have hlogpos : 0 < ℓ := by linarith
      have : 0 < ℓ / G.constant := div_pos hlogpos hconstpos
      exact this.trans_le h
    have hlognonneg : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    have hplogNonneg : 0 ≤ 1 + Real.log ℓ := by linarith
    have hplogOne : 1 ≤ 1 + Real.log ℓ := by linarith
    have hplogLe : 1 + Real.log ℓ ≤ ℓ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < ℓ by linarith)
      linarith
    have hℓY : ℓ ≤ Y := by dsimp [Y]; linarith
    have hpowLog : (1 + Real.log ℓ) ^ G.polylogPower ≤ Y ^ pw := by
      calc
        (1 + Real.log ℓ) ^ G.polylogPower ≤ (1 + Real.log ℓ) ^ pw :=
          pow_le_pow_right₀ hplogOne hpolybound
        _ ≤ ℓ ^ pw := pow_le_pow_left₀ hplogNonneg hplogLe pw
        _ ≤ Y ^ pw := pow_le_pow_left₀ (by linarith) hℓY pw
    have hrateBound : T.path.rate j u ≤ M * Y ^ (pw + 1) := by
      have hrate := (G.real_rate_bounds sign j j u hroomstart).2
      have hMpos : 0 < M := lt_of_lt_of_le G.constant_positive hconstant
      have hconstMul : G.constant * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right hconstant (by linarith)
      calc
        T.path.rate j u ≤ G.constant * ℓ * (1 + Real.log ℓ) ^ G.polylogPower := hrate
        _ ≤ M * ℓ * (1 + Real.log ℓ) ^ G.polylogPower :=
          mul_le_mul_of_nonneg_right hconstMul (by positivity)
        _ ≤ M * ℓ * Y ^ pw :=
          mul_le_mul_of_nonneg_left hpowLog (mul_nonneg hMpos.le (by linarith))
        _ ≤ M * Y * Y ^ pw :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hℓY hMpos.le) (by positivity)
        _ = M * Y ^ (pw + 1) := by rw [pow_succ]; ring
    have hlogRate : Real.log (2 + T.path.rate j u) ≤ C * Y ^ (pw + 1) := by
      have harg : 0 < 2 + T.path.rate j u := by linarith
      have hlog := Real.log_le_sub_one_of_pos harg
      have hMle : M ≤ |M| := le_abs_self M
      have h2 : 2 ≤ 2 * Y ^ (pw + 1) := by nlinarith
      have hmul : M * Y ^ (pw + 1) ≤ |M| * Y ^ (pw + 1) :=
        mul_le_mul_of_nonneg_right hMle (by positivity)
      have hsum : 2 + T.path.rate j u ≤ C * Y ^ (pw + 1) := by
        calc
          2 + T.path.rate j u = T.path.rate j u + 2 := by ring
          _ ≤ M * Y ^ (pw + 1) + 2 := add_le_add_left hrateBound 2
          _ ≤ |M| * Y ^ (pw + 1) + 2 * Y ^ (pw + 1) := add_le_add hmul h2
          _ = C * Y ^ (pw + 1) := by dsimp [C]; ring
      linarith
    have hlargeℓ : C * Y ^ (pw + 1) ≤ eps * Real.exp ℓ / Y ^ pw := by
      simpa only [Y] using hlarge ℓ hreadyLog
    have hretained := G.retained_buffer sign j j z (le_rfl) hz
    have hpowBuffer : Y ^ G.bufferPower ≤ Y ^ pw := pow_le_pow_right₀ hY hbuffer
    have hquotient : Real.exp ℓ / Y ^ pw ≤ Real.exp ℓ / Y ^ G.bufferPower :=
      div_le_div_of_nonneg_left (Real.exp_pos ℓ).le (pow_pos hYpos _) hpowBuffer
    have hscale : Real.exp ℓ / Y ^ pw ≤
        ((G.determination sign j).scale j z).re := by
      calc
        Real.exp ℓ / Y ^ pw ≤ Real.exp ℓ / Y ^ G.bufferPower := hquotient
        _ = T.path.scale j u / (1 + T.path.referenceLog j u) ^ G.bufferPower := by
          simp [ℓ, Y, u, FreePath.scale]
        _ ≤ ((G.determination sign j).scale j z).re := by
          simpa [G, u] using hretained
    calc
      Real.log (2 + T.path.rate j z.re) ≤ C * Y ^ (pw + 1) := by simpa [u] using hlogRate
      _ ≤ eps * Real.exp ℓ / Y ^ pw := hlargeℓ
      _ = eps * (Real.exp ℓ / Y ^ pw) := by ring
      _ ≤ eps * ((G.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_left hscale heps.le

end Hilbert16.MixedLayers
