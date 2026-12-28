import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem fastPolygon_integral_exp_neg_mul_le_inv {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, Real.exp (-a * s) ≤ a⁻¹ := by
  have ha0 : -a ≠ 0 := by linarith
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (f := Real.exp) (a := (0 : ℝ)) (b := b) (c := -a)
  have hF : (∫ x in (0 : ℝ)..(-a * b), Real.exp x) = Real.exp (-a * b) - 1 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (-a * b),
        HasDerivAt Real.exp (Real.exp x) x := fun x _ => Real.hasDerivAt_exp x
    have hint : IntervalIntegrable Real.exp MeasureTheory.volume 0 (-a * b) :=
      Real.continuous_exp.intervalIntegrable 0 (-a * b)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have heq :
      (-a) * (∫ s in (0 : ℝ)..b, Real.exp (-a * s)) = Real.exp (-a * b) - 1 := by
    calc
      (-a) * (∫ s in (0 : ℝ)..b, Real.exp (-a * s)) =
          (-a) • (∫ s in (0 : ℝ)..b, Real.exp (-a * s)) := by simp [smul_eq_mul]
      _ = ∫ x in (-a) * 0..(-a) * b, Real.exp x := hcomp
      _ = ∫ x in (0 : ℝ)..(-a * b), Real.exp x := by rw [mul_zero]
      _ = Real.exp (-a * b) - 1 := hF
  have hexp : 0 ≤ Real.exp (-a * b) := (Real.exp_pos _).le
  rw [← one_div, le_div_iff₀ ha]
  nlinarith [heq]

private theorem fastPolygon_exp_neg_le_inv {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  simpa [one_div] using (one_div_le_one_div_of_le hx hxe)

private theorem fastPolygon_norm_le_two_re {z : ℂ} (hRe : 0 ≤ z.re)
    (hTilt : 2 * |z.im| < z.re) : ‖z‖ ≤ 2 * z.re := by
  have hIm : |z.im| ≤ z.re / 2 := by linarith
  have hImAbsSq : |z.im| ^ 2 ≤ (z.re / 2) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hIm
  have hImSq : z.im ^ 2 ≤ (z.re / 2) ^ 2 := by simpa [sq_abs] using hImAbsSq
  have hNormSq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hSq : ‖z‖ ^ 2 ≤ (2 * z.re) ^ 2 := by nlinarith [hNormSq, hImSq]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq

private theorem fastPolygon_short_mass {f a p n : ℝ} (hf : 0 < f) (ha : 0 < a)
    (hp : 2 * a < p) (hn0 : 0 ≤ n) (hn : n ≤ 2 * a) :
    ∫ s in (0 : ℝ)..1, n *
      (Real.exp (-(f * (s * a))) + Real.exp (-(f * (p - s * a)))) ≤ 4 / f := by
  let c : ℝ := f * a
  have hc : 0 < c := mul_pos hf ha
  have hI1 :
      ∫ s in (0 : ℝ)..1, Real.exp (-(f * (s * a))) ≤ c⁻¹ := by
    calc
      ∫ s in (0 : ℝ)..1, Real.exp (-(f * (s * a))) =
          ∫ s in (0 : ℝ)..1, Real.exp (-c * s) := by
            apply intervalIntegral.integral_congr
            intro s hs
            congr 1
            dsimp [c]
            ring_nf
      _ ≤ c⁻¹ := fastPolygon_integral_exp_neg_mul_le_inv hc (by norm_num)
  have hI2 :
      ∫ s in (0 : ℝ)..1, Real.exp (-(f * (p - s * a))) ≤ c⁻¹ := by
    have hcontFun : Continuous (fun s : ℝ => Real.exp (-(f * (p - s * a)))) := by fun_prop
    have hcont : IntervalIntegrable
        (fun s : ℝ => Real.exp (-(f * (p - s * a)))) MeasureTheory.volume 0 1 :=
      hcontFun.intervalIntegrable 0 1
    have hconst : IntervalIntegrable (fun _ : ℝ => Real.exp (-(f * a)))
        MeasureTheory.volume 0 1 := intervalIntegrable_const
    have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-(f * (p - s * a))) ≤ Real.exp (-(f * a)) := by
      intro s hs
      have hsa : s * a ≤ a := by
        nlinarith [mul_le_mul_of_nonneg_right hs.2 ha.le]
      have harg : a ≤ p - s * a := by linarith
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left harg hf.le
      linarith
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hcont hconst hpoint
    have hexp := fastPolygon_exp_neg_le_inv (mul_pos hf ha)
    have hmono' :
        (∫ s in (0 : ℝ)..1, Real.exp (-(f * (p - s * a)))) ≤ Real.exp (-(f * a)) := by
      simpa [intervalIntegral.integral_const] using hmono
    exact hmono'.trans (by simpa [c] using hexp)
  have hI1scaled :
      n * (∫ s in (0 : ℝ)..1, Real.exp (-(f * (s * a)))) ≤ 2 / f := by
    calc
      _ ≤ n * c⁻¹ := mul_le_mul_of_nonneg_left hI1 hn0
      _ ≤ (2 * a) * c⁻¹ := mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hc.le)
      _ = 2 / f := by dsimp [c]; field_simp [ne_of_gt hf, ne_of_gt ha] <;> ring
  have hI2scaled :
      n * (∫ s in (0 : ℝ)..1, Real.exp (-(f * (p - s * a)))) ≤ 2 / f := by
    calc
      _ ≤ n * c⁻¹ := mul_le_mul_of_nonneg_left hI2 hn0
      _ ≤ (2 * a) * c⁻¹ := mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hc.le)
      _ = 2 / f := by dsimp [c]; field_simp [ne_of_gt hf, ne_of_gt ha] <;> ring
  have hcont1 : Continuous (fun s : ℝ => Real.exp (-(f * (s * a)))) := by fun_prop
  have hcont2 : Continuous (fun s : ℝ => Real.exp (-(f * (p - s * a)))) := by fun_prop
  have hsum :
      ∫ s in (0 : ℝ)..1,
        n * (Real.exp (-(f * (s * a))) + Real.exp (-(f * (p - s * a)))) =
        n * (∫ s in (0 : ℝ)..1, Real.exp (-(f * (s * a)))) +
          n * (∫ s in (0 : ℝ)..1, Real.exp (-(f * (p - s * a)))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1)]
    ring
  calc
    ∫ s in (0 : ℝ)..1, n *
        (Real.exp (-(f * (s * a))) + Real.exp (-(f * (p - s * a)))) =
        n * (∫ s in (0 : ℝ)..1, Real.exp (-(f * (s * a)))) +
          n * (∫ s in (0 : ℝ)..1, Real.exp (-(f * (p - s * a)))) := hsum
    _ ≤ 2 / f + 2 / f := add_le_add hI1scaled hI2scaled
    _ = 4 / f := by ring

/-- The three sides of an admissible polygon are admissible sides. Source: `08-mixed.tex:261–297`. -/
theorem mixedFastPolygonOK_sides {S : MixedSpec} {L W : ℂ} {σ : ℂ × ℂ} (hσ : MixedFastPolygonOK S L W σ) :
    ∀ i : Fin 3, MixedFastSideOK S L W (mixedFastPolygonVertex L σ i.castSucc) (mixedFastPolygonVertex L σ i.succ) := by
  rcases hσ with ⟨hLlarge, hD1, hD2, hDm, hTilt1, hTilt2, hLong1, hLong2, hSum⟩
  have hf : 0 < S.fastLower := S.fastLower_positive
  have ha : 0 < σ.1.re := by have := abs_nonneg σ.1.im; linarith
  have hb : 0 < σ.2.re := by have := abs_nonneg σ.2.im; linarith
  have hLre : 0 < L.re := by linarith
  have hLnorm : 0 < ‖L‖ := by linarith
  have hLne : L ≠ 0 := norm_pos_iff.mp hLnorm
  have hLreNorm : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hnorm1 : ‖σ.1‖ ≤ 2 * σ.1.re := fastPolygon_norm_le_two_re ha.le hTilt1
  have hnorm2 : ‖σ.2‖ ≤ 2 * σ.2.re := fastPolygon_norm_le_two_re hb.le hTilt2
  let V : Fin 4 → ℂ := ![0, σ.1, L - σ.2, L]
  have hV (j : Fin 4) : L * mixedFastPolygonVertex L σ j = V j := by
    fin_cases j <;> simp [V, mixedFastPolygonVertex] <;> field_simp [hLne] <;> ring
  have hlen (i : Fin 3) :
      L * (mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc) =
        V i.succ - V i.castSucc := by
    calc
      _ = L * mixedFastPolygonVertex L σ i.succ -
          L * mixedFastPolygonVertex L σ i.castSucc := by ring
      _ = _ := by rw [hV, hV]
  have hpath (i : Fin 3) (s : ℝ) :
      L * (mixedFastPolygonVertex L σ i.castSucc + (s : ℂ) *
          (mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc)) =
        V i.castSucc + (s : ℂ) * (V i.succ - V i.castSucc) := by
    calc
      _ = L * mixedFastPolygonVertex L σ i.castSucc + (s : ℂ) *
          (L * mixedFastPolygonVertex L σ i.succ - L * mixedFastPolygonVertex L σ i.castSucc) := by
            push_cast
            ring
      _ = _ := by rw [hV, hV]
  have hlen0 :
      L * (mixedFastPolygonVertex L σ (1 : Fin 4) - mixedFastPolygonVertex L σ 0) = σ.1 := by
    simpa [V] using hlen (0 : Fin 3)
  have hlen1 :
      L * (mixedFastPolygonVertex L σ (2 : Fin 4) - mixedFastPolygonVertex L σ 1) =
        L - σ.1 - σ.2 := by
    calc
      _ = L - σ.2 - σ.1 := by simpa [V] using hlen (1 : Fin 3)
      _ = L - σ.1 - σ.2 := by ring
  have hlen2 :
      L * (mixedFastPolygonVertex L σ (3 : Fin 4) - mixedFastPolygonVertex L σ 2) = σ.2 := by
    simpa [V] using hlen (2 : Fin 3)
  have hpath0 (s : ℝ) :
      L * (mixedFastPolygonVertex L σ 0 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 1 - mixedFastPolygonVertex L σ 0)) = (s : ℂ) * σ.1 := by
    simpa [V] using hpath (0 : Fin 3) s
  have hpath1 (s : ℝ) :
      L * (mixedFastPolygonVertex L σ 1 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 2 - mixedFastPolygonVertex L σ 1)) =
        ((1 - s : ℝ) : ℂ) * σ.1 + (s : ℂ) * (L - σ.2) := by
    have hh : L * (mixedFastPolygonVertex L σ 1 + (s : ℂ) *
        (mixedFastPolygonVertex L σ 2 - mixedFastPolygonVertex L σ 1)) =
          σ.1 + (s : ℂ) * ((L - σ.2) - σ.1) := by
      simpa [V] using hpath (1 : Fin 3) s
    calc
      _ = σ.1 + (s : ℂ) * ((L - σ.2) - σ.1) := hh
      _ = ((1 - s : ℝ) : ℂ) * σ.1 + (s : ℂ) * (L - σ.2) := by push_cast; ring
  have hpath2 (s : ℝ) :
      L * (mixedFastPolygonVertex L σ 2 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 3 - mixedFastPolygonVertex L σ 2)) =
        L - ((1 - s : ℝ) : ℂ) * σ.2 := by
    have hh : L * (mixedFastPolygonVertex L σ 2 + (s : ℂ) *
        (mixedFastPolygonVertex L σ 3 - mixedFastPolygonVertex L σ 2)) =
          (L - σ.2) + (s : ℂ) * (L - (L - σ.2)) := by
      simpa [V] using hpath (2 : Fin 3) s
    calc
      _ = (L - σ.2) + (s : ℂ) * (L - (L - σ.2)) := hh
      _ = L - ((1 - s : ℝ) : ℂ) * σ.2 := by push_cast; ring
  have htail0 (s : ℝ) :
      L * (1 - (mixedFastPolygonVertex L σ 0 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 1 - mixedFastPolygonVertex L σ 0))) = L - (s : ℂ) * σ.1 := by
    calc
      _ = L - L * (mixedFastPolygonVertex L σ 0 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 1 - mixedFastPolygonVertex L σ 0)) := by ring
      _ = _ := by rw [hpath0 s]
  have htail1 (s : ℝ) :
      L * (1 - (mixedFastPolygonVertex L σ 1 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 2 - mixedFastPolygonVertex L σ 1))) =
        ((1 - s : ℝ) : ℂ) * (L - σ.1) + (s : ℂ) * σ.2 := by
    calc
      _ = L - L * (mixedFastPolygonVertex L σ 1 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 2 - mixedFastPolygonVertex L σ 1)) := by ring
      _ = _ := by rw [hpath1 s]; push_cast; ring
  have htail2 (s : ℝ) :
      L * (1 - (mixedFastPolygonVertex L σ 2 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 3 - mixedFastPolygonVertex L σ 2))) =
        ((1 - s : ℝ) : ℂ) * σ.2 := by
    calc
      _ = L - L * (mixedFastPolygonVertex L σ 2 + (s : ℂ) *
          (mixedFastPolygonVertex L σ 3 - mixedFastPolygonVertex L σ 2)) := by ring
      _ = _ := by rw [hpath2 s]; push_cast; ring
  have hW0 : W * (mixedFastPolygonVertex L σ 1 - mixedFastPolygonVertex L σ 0) =
      (W / L) * σ.1 := by
    calc
      _ = (W / L) * (L * (mixedFastPolygonVertex L σ 1 - mixedFastPolygonVertex L σ 0)) := by
        field_simp [hLne]
        <;> ring
      _ = _ := by rw [hlen0]
  have hW1 : W * (mixedFastPolygonVertex L σ 2 - mixedFastPolygonVertex L σ 1) =
      W - W / L * (σ.1 + σ.2) := by
    calc
      _ = (W / L) * (L * (mixedFastPolygonVertex L σ 2 - mixedFastPolygonVertex L σ 1)) := by
        field_simp [hLne]
        <;> ring
      _ = (W / L) * (L - σ.1 - σ.2) := by rw [hlen1]
      _ = W - W / L * (σ.1 + σ.2) := by field_simp [hLne]; ring
  have hW2 : W * (mixedFastPolygonVertex L σ 3 - mixedFastPolygonVertex L σ 2) =
      (W / L) * σ.2 := by
    calc
      _ = (W / L) * (L * (mixedFastPolygonVertex L σ 3 - mixedFastPolygonVertex L σ 2)) := by
        field_simp [hLne]
        <;> ring
      _ = _ := by rw [hlen2]
  have hpA : 2 * σ.1.re < L.re := by nlinarith [hSum, hb]
  have hpB : 2 * σ.2.re < L.re := by nlinarith [hSum, ha]
  have hpa : σ.1.re < L.re - σ.2.re := by nlinarith [hSum, ha, hb]
  have hpb : σ.2.re < L.re - σ.1.re := by nlinarith [hSum, ha, hb]
  let γ0 : ℝ → ℂ := fun s => mixedFastPolygonVertex L σ 0 + (s : ℂ) *
    (mixedFastPolygonVertex L σ 1 - mixedFastPolygonVertex L σ 0)
  let γ1 : ℝ → ℂ := fun s => mixedFastPolygonVertex L σ 1 + (s : ℂ) *
    (mixedFastPolygonVertex L σ 2 - mixedFastPolygonVertex L σ 1)
  let γ2 : ℝ → ℂ := fun s => mixedFastPolygonVertex L σ 2 + (s : ℂ) *
    (mixedFastPolygonVertex L σ 3 - mixedFastPolygonVertex L σ 2)
  have hmass0 :
      ∫ s in (0 : ℝ)..1, ‖L * (mixedFastPolygonVertex L σ 1 - mixedFastPolygonVertex L σ 0)‖ *
        (Real.exp (-S.fastLower * Complex.re (L * γ0 s)) +
          Real.exp (-S.fastLower * Complex.re (L * (1 - γ0 s)))) ≤
        64 / S.fastLower := by
    calc
      _ = ∫ s in (0 : ℝ)..1, ‖σ.1‖ *
          (Real.exp (-(S.fastLower * (s * σ.1.re))) +
            Real.exp (-(S.fastLower * (L.re - s * σ.1.re)))) := by
              apply intervalIntegral.integral_congr
              intro s hs
              simp only [γ0]
              rw [hlen0, hpath0 s, htail0 s]
              simp [Complex.mul_re, Complex.sub_re]
      _ ≤ 4 / S.fastLower := fastPolygon_short_mass hf ha
          (by nlinarith [hSum, hb]) (norm_nonneg _) hnorm1
      _ ≤ 64 / S.fastLower := by
          exact div_le_div_of_nonneg_right (by norm_num) hf.le
  have hmass2 :
      ∫ s in (0 : ℝ)..1, ‖L * (mixedFastPolygonVertex L σ 3 - mixedFastPolygonVertex L σ 2)‖ *
        (Real.exp (-S.fastLower * Complex.re (L * γ2 s)) +
          Real.exp (-S.fastLower * Complex.re (L * (1 - γ2 s)))) ≤
        64 / S.fastLower := by
    let g : ℝ → ℝ := fun r => ‖σ.2‖ *
      (Real.exp (-(S.fastLower * (r * σ.2.re))) +
        Real.exp (-(S.fastLower * (L.re - r * σ.2.re))))
    have hreflect :
        (∫ s in (0 : ℝ)..1, ‖σ.2‖ *
          (Real.exp (-(S.fastLower * (L.re - (1 - s) * σ.2.re))) +
            Real.exp (-(S.fastLower * ((1 - s) * σ.2.re)))) ) =
          ∫ s in (0 : ℝ)..1, ‖σ.2‖ *
            (Real.exp (-(S.fastLower * (s * σ.2.re))) +
              Real.exp (-(S.fastLower * (L.re - s * σ.2.re)))) := by
      calc
        _ = ∫ s in (0 : ℝ)..1, g (1 - s) := by
          apply intervalIntegral.integral_congr
          intro s hs
          dsimp [g]
          rw [add_comm]
        _ = ∫ s in 1 - 1..1 - 0, g s :=
          intervalIntegral.integral_comp_sub_left (f := g) (d := 1) (a := 0) (b := 1)
        _ = _ := by norm_num [g]
    calc
      _ = ∫ s in (0 : ℝ)..1, ‖σ.2‖ *
          (Real.exp (-(S.fastLower * (L.re - (1 - s) * σ.2.re))) +
            Real.exp (-(S.fastLower * ((1 - s) * σ.2.re)))) := by
              apply intervalIntegral.integral_congr
              intro s hs
              simp only [γ2]
              rw [hlen2, hpath2 s, htail2 s]
              simp [Complex.mul_re, Complex.sub_re]
      _ = ∫ s in (0 : ℝ)..1, ‖σ.2‖ *
          (Real.exp (-(S.fastLower * (s * σ.2.re))) +
            Real.exp (-(S.fastLower * (L.re - s * σ.2.re)))) := hreflect
      _ ≤ 4 / S.fastLower := fastPolygon_short_mass hf hb
          (by nlinarith [hSum, ha]) (norm_nonneg _) hnorm2
      _ ≤ 64 / S.fastLower := by
          exact div_le_div_of_nonneg_right (by norm_num) hf.le
  let N : ℝ := ‖L‖
  let M : ℝ := ‖L‖ + 2
  have hNpos : 0 < N := by dsimp [N]; exact hLnorm
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMgeN : N ≤ M := by dsimp [M]; linarith
  have hlogA : 4 * Real.log M < S.fastLower * σ.1.re := by
    have hlong : 4 / S.fastLower * Real.log M < σ.1.re := by simpa [M, N] using hLong1
    calc
      4 * Real.log M = S.fastLower * (4 / S.fastLower * Real.log M) := by
        field_simp [ne_of_gt hf]
      _ < S.fastLower * σ.1.re := mul_lt_mul_of_pos_left hlong hf
  have hlogB : 4 * Real.log M < S.fastLower * σ.2.re := by
    have hlong : 4 / S.fastLower * Real.log M < σ.2.re := by simpa [M, N] using hLong2
    calc
      4 * Real.log M = S.fastLower * (4 / S.fastLower * Real.log M) := by
        field_simp [ne_of_gt hf]
      _ < S.fastLower * σ.2.re := mul_lt_mul_of_pos_left hlong hf
  have hExpLog : Real.exp (-(4 * Real.log M)) = (1 / M) ^ 4 := by
    calc
      Real.exp (-(4 * Real.log M)) = Real.exp ((4 : ℕ) * (-Real.log M)) := by
        congr 1
        norm_num
      _ = Real.exp (-Real.log M) ^ 4 := by rw [Real.exp_nat_mul]
      _ = (1 / M) ^ 4 := by rw [Real.exp_neg, Real.exp_log hMpos]; simp [one_div]
  have hqnorm : ‖L - σ.1 - σ.2‖ ≤ 2 * ‖L‖ := by
    calc
      ‖L - σ.1 - σ.2‖ = ‖L - (σ.1 + σ.2)‖ := by congr 1 <;> ring
      _ ≤ ‖L‖ + ‖σ.1 + σ.2‖ := norm_sub_le _ _
      _ ≤ ‖L‖ + (‖σ.1‖ + ‖σ.2‖) := by linarith [norm_add_le σ.1 σ.2]
      _ ≤ ‖L‖ + 2 * σ.1.re + 2 * σ.2.re := by linarith [hnorm1, hnorm2]
      _ ≤ 2 * ‖L‖ := by nlinarith [hSum, hLreNorm]
  have hInvMN : 1 / M ≤ 1 / N :=
    (div_le_div_iff₀ hMpos hNpos).2 (by dsimp [M, N]; nlinarith)
  have hInvPow : (1 / M) ^ 4 ≤ (1 / N) ^ 4 := by gcongr
  have hN3 : N ≤ N ^ 3 := by
    have hN2 : 1 ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
    calc
      N = N * 1 := by ring
      _ ≤ N * N ^ 2 := mul_le_mul_of_nonneg_left hN2 hNpos.le
      _ = N ^ 3 := by ring
  have hmiddleNumber : ‖L - σ.1 - σ.2‖ * (2 * (1 / M) ^ 4) ≤ 64 / S.fastLower := by
    have hfirst :
        ‖L - σ.1 - σ.2‖ * (2 * (1 / M) ^ 4) ≤ 4 / N ^ 3 := by
      calc
        _ ≤ (2 * N) * (2 * (1 / M) ^ 4) :=
          mul_le_mul_of_nonneg_right hqnorm (by positivity)
        _ = 4 * N * (1 / M) ^ 4 := by ring
        _ ≤ 4 * N * (1 / N) ^ 4 := by gcongr
        _ = 4 / N ^ 3 := by field_simp [ne_of_gt hNpos] <;> ring
    have hlast : 4 / N ^ 3 ≤ 64 / S.fastLower :=
      (div_le_div_iff₀ (by positivity : 0 < N ^ 3) hf).2 (by nlinarith [hN3, hLlarge])
    exact hfirst.trans hlast
  have hmass1 :
      ∫ s in (0 : ℝ)..1, ‖L * (mixedFastPolygonVertex L σ 2 - mixedFastPolygonVertex L σ 1)‖ *
        (Real.exp (-S.fastLower * Complex.re (L * γ1 s)) +
          Real.exp (-S.fastLower * Complex.re (L * (1 - γ1 s)))) ≤
        64 / S.fastLower := by
    have hThetaLower : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        σ.1.re ≤ (1 - s) * σ.1.re + s * (L.re - σ.2.re) := by
      intro s hs
      rcases hs with ⟨hs0, hs1⟩
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hpa) hs0
      calc
        σ.1.re = (1 - s) * σ.1.re + s * σ.1.re := by ring
        _ ≤ (1 - s) * σ.1.re + s * (L.re - σ.2.re) := add_le_add le_rfl hmul
    have hTailLower : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        σ.2.re ≤ (1 - s) * (L.re - σ.1.re) + s * σ.2.re := by
      intro s hs
      rcases hs with ⟨hs0, hs1⟩
      have hs' : 0 ≤ 1 - s := by linarith
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hpb) hs'
      calc
        σ.2.re = (1 - s) * σ.2.re + s * σ.2.re := by ring
        _ ≤ (1 - s) * (L.re - σ.1.re) + s * σ.2.re := add_le_add hmul le_rfl
    have hExp1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-((S.fastLower) * ((1 - s) * σ.1.re + s * (L.re - σ.2.re)))) ≤
          (1 / M) ^ 4 := by
      intro s hs
      have harg := hlogA.trans_le (mul_le_mul_of_nonneg_left (hThetaLower s hs) hf.le)
      calc
        _ ≤ Real.exp (-(4 * Real.log M)) := Real.exp_le_exp.mpr (by linarith)
        _ = (1 / M) ^ 4 := hExpLog
    have hExp2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-((S.fastLower) * ((1 - s) * (L.re - σ.1.re) + s * σ.2.re))) ≤
          (1 / M) ^ 4 := by
      intro s hs
      have harg := hlogB.trans_le (mul_le_mul_of_nonneg_left (hTailLower s hs) hf.le)
      calc
        _ ≤ Real.exp (-(4 * Real.log M)) := Real.exp_le_exp.mpr (by linarith)
        _ = (1 / M) ^ 4 := hExpLog
    calc
      _ = ∫ s in (0 : ℝ)..1, ‖L - σ.1 - σ.2‖ *
          (Real.exp (-(S.fastLower * ((1 - s) * σ.1.re + s * (L.re - σ.2.re)))) +
            Real.exp (-(S.fastLower * ((1 - s) * (L.re - σ.1.re) + s * σ.2.re)))) := by
              apply intervalIntegral.integral_congr
              intro s hs
              simp only [γ1]
              rw [hlen1, hpath1 s, htail1 s]
              simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
      _ ≤ ‖L - σ.1 - σ.2‖ * (2 * (1 / M) ^ 4) := by
          have hcont : Continuous (fun s : ℝ =>
              ‖L - σ.1 - σ.2‖ *
                (Real.exp (-(S.fastLower * ((1 - s) * σ.1.re + s * (L.re - σ.2.re)))) +
                  Real.exp (-(S.fastLower * ((1 - s) * (L.re - σ.1.re) + s * σ.2.re))))) := by
            fun_prop
          have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
            (hcont.intervalIntegrable 0 1)
            (intervalIntegrable_const : IntervalIntegrable
              (fun _ : ℝ => ‖L - σ.1 - σ.2‖ * (2 * (1 / M) ^ 4)) MeasureTheory.volume 0 1)
            (by
              intro s hs
              have hsum :
                  Real.exp (-(S.fastLower * ((1 - s) * σ.1.re + s * (L.re - σ.2.re)))) +
                    Real.exp (-(S.fastLower * ((1 - s) * (L.re - σ.1.re) + s * σ.2.re))) ≤
                    2 * (1 / M) ^ 4 := by
                calc
                  _ ≤ (1 / M) ^ 4 + (1 / M) ^ 4 := add_le_add (hExp1 s hs) (hExp2 s hs)
                  _ = 2 * (1 / M) ^ 4 := by ring
              exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
          calc
            _ ≤ ∫ s in (0 : ℝ)..1, ‖L - σ.1 - σ.2‖ * (2 * (1 / M) ^ 4) := hmono
            _ = ‖L - σ.1 - σ.2‖ * (2 * (1 / M) ^ 4) := by
              simp [intervalIntegral.integral_const]
      _ ≤ 64 / S.fastLower := hmiddleNumber
  intro i
  fin_cases i
  · change MixedFastSideOK S L W (mixedFastPolygonVertex L σ 0)
      (mixedFastPolygonVertex L σ 1)
    simp only [MixedFastSideOK]
    refine ⟨?_, ?_, ?_⟩
    · rw [hW0]
      exact hD1.le
    · intro s hs
      rcases hs with ⟨hs0, hs1⟩
      constructor
      · rw [hpath0 s]
        simp [Complex.mul_re]
        exact mul_nonneg hs0 ha.le
      · rw [htail0 s]
        simp [Complex.sub_re, Complex.mul_re]
        have hsa : s * σ.1.re ≤ σ.1.re := by
          calc
            s * σ.1.re ≤ 1 * σ.1.re := mul_le_mul_of_nonneg_right hs1 ha.le
            _ = σ.1.re := by ring
        linarith
    · simpa only [γ0, neg_mul] using hmass0
  · change MixedFastSideOK S L W (mixedFastPolygonVertex L σ 1)
      (mixedFastPolygonVertex L σ 2)
    simp only [MixedFastSideOK]
    refine ⟨?_, ?_, ?_⟩
    · rw [hW1]
      exact hDm.le
    · intro s hs
      rcases hs with ⟨hs0, hs1⟩
      constructor
      · rw [hpath1 s]
        simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
        have hdiff : 0 ≤ L.re - σ.2.re - σ.1.re := by linarith [hpa]
        have hmul : 0 ≤ s * (L.re - σ.2.re - σ.1.re) := mul_nonneg hs0 hdiff
        have hid : (1 - s) * σ.1.re + s * (L.re - σ.2.re) =
            σ.1.re + s * (L.re - σ.2.re - σ.1.re) := by ring
        rw [hid]
        exact add_nonneg ha.le hmul
      · rw [htail1 s]
        simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
        have hs' : 0 ≤ 1 - s := by linarith
        have hdiff : 0 ≤ L.re - σ.1.re - σ.2.re := by linarith [hpb]
        have hmul : 0 ≤ (1 - s) * (L.re - σ.1.re - σ.2.re) := mul_nonneg hs' hdiff
        have hid : (1 - s) * (L.re - σ.1.re) + s * σ.2.re =
            σ.2.re + (1 - s) * (L.re - σ.1.re - σ.2.re) := by ring
        rw [hid]
        exact add_nonneg hb.le hmul
    · simpa only [γ1, neg_mul] using hmass1
  · change MixedFastSideOK S L W (mixedFastPolygonVertex L σ 2)
      (mixedFastPolygonVertex L σ 3)
    simp only [MixedFastSideOK]
    refine ⟨?_, ?_, ?_⟩
    · rw [hW2]
      exact hD2.le
    · intro s hs
      rcases hs with ⟨hs0, hs1⟩
      constructor
      · rw [hpath2 s]
        simp [Complex.sub_re, Complex.mul_re]
        have hs' : 0 ≤ 1 - s := by linarith
        have hs'le : 1 - s ≤ 1 := by linarith
        have hmul : (1 - s) * σ.2.re ≤ σ.2.re := by
          calc
            (1 - s) * σ.2.re ≤ 1 * σ.2.re := mul_le_mul_of_nonneg_right hs'le hb.le
            _ = σ.2.re := by ring
        linarith
      · rw [htail2 s]
        simp [Complex.mul_re]
        have hs' : 0 ≤ 1 - s := by linarith
        exact mul_nonneg hs' hb.le
    · simpa only [γ2, neg_mul] using hmass2

end Hilbert16.MixedLayers
