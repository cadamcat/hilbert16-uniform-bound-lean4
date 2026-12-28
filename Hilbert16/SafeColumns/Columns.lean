import Hilbert16.Blueprint.FlagCalculus.SafeColumns
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.SafeColumns.Lattice
import Hilbert16.SafeColumns.SlowVariation
/-!
# Common safe columns

A single column avoids all finitely many real lattices with a fixed detuning.
The assumed real shift of the complex continuation keeps it separated on
the whole applicable angular range. Source: 02-flags.tex:842–899.
-/

noncomputable section

namespace Hilbert16.SafeColumns

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Twice differentiable real functions, in the form used for sweeps. -/
theorem differentiable_and_deriv {x : ℝ → ℝ} (hx : ContDiff ℝ (⊤ : ℕ∞) x) :
    Differentiable ℝ x ∧ Differentiable ℝ (deriv x) := by
  have h2 : ContDiff ℝ (1 + 1) x := hx.of_le (by simp)
  obtain ⟨hd, -, hd'⟩ := contDiff_succ_iff_deriv.mp h2
  exact ⟨hd, hd'.differentiable (by norm_num)⟩

/-- Real detuning with slack `η` and a real shift at most `η` give safety:
an imaginary part of size at least one already separates the point from
the real lattice. -/
theorem safe_of_real_detuning (S : PoleSweep) {δ η : ℝ} {z : ℂ} (hδ : δ ≤ 1)
    (hreal : ∀ q : ℤ, δ + η ≤ |S.realValue z.re - (S.offset + S.period * q)|)
    (hshift : |(S.value z).im| < 1 → |(S.value z).re - S.realValue z.re| ≤ η) :
    S.Safe δ z := by
  intro q
  by_cases him : |(S.value z).im| < 1
  · have h1 := hshift him
    have h2 := hreal q
    have h3 : |(S.value z).re - (S.offset + S.period * q)| ≤
        ‖S.value z - ((S.offset + S.period * q : ℝ) : ℂ)‖ := by
      have := Complex.abs_re_le_norm (S.value z - ((S.offset + S.period * q : ℝ) : ℂ))
      simpa only [Complex.sub_re, Complex.ofReal_re] using this
    have h4 : |S.realValue z.re - (S.offset + S.period * q)| ≤
        |(S.value z).re - (S.offset + S.period * q)| +
          |(S.value z).re - S.realValue z.re| := by
      have := abs_sub_le (S.realValue z.re) (S.value z).re (S.offset + S.period * q)
      have e : |S.realValue z.re - (S.value z).re| = |(S.value z).re - S.realValue z.re| :=
        abs_sub_comm _ _
      linarith
    linarith
  · rw [not_lt] at him
    have := Complex.abs_im_le_norm (S.value z - ((S.offset + S.period * q : ℝ) : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith

/-- A real point at which the real detuning holds is safe. -/
theorem safe_real_of_detuning (S : PoleSweep) {δ : ℝ} {u : ℝ}
    (hreal : ∀ q : ℤ, δ ≤ |S.realValue u - (S.offset + S.period * q)|) :
    S.Safe δ (u : ℂ) := by
  intro q
  rw [S.real_agreement u, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hreal q

/-- The fixed detuning used for a finite list of lattices. -/
def detuning {r : ℕ} (period : Fin r → ℝ) : ℝ :=
  1 / (2 + ∑ b, 32 * ((r : ℝ) + 1) / period b)

theorem detuning_spec {r : ℕ} (period : Fin r → ℝ) (hp : ∀ b, 0 < period b) :
    0 < detuning period ∧ detuning period ≤ 1 / 2 ∧
      ∀ b, 32 * ((r : ℝ) + 1) * detuning period ≤ period b := by
  have hsum : 0 ≤ ∑ b, 32 * ((r : ℝ) + 1) / period b :=
    Finset.sum_nonneg fun b _ => div_nonneg (by positivity) (hp b).le
  have hden : 0 < 2 + ∑ b, 32 * ((r : ℝ) + 1) / period b := by linarith
  refine ⟨by unfold detuning; positivity, ?_, ?_⟩
  · unfold detuning
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  · intro b
    unfold detuning
    have hb : 32 * ((r : ℝ) + 1) / period b ≤ ∑ b, 32 * ((r : ℝ) + 1) / period b :=
      Finset.single_le_sum (f := fun b => 32 * ((r : ℝ) + 1) / period b)
        (fun b _ => div_nonneg (by positivity) (hp b).le) (Finset.mem_univ b)
    rw [mul_one_div, div_le_iff₀ hden]
    have : 32 * ((r : ℝ) + 1) = 32 * ((r : ℝ) + 1) / period b * period b := by
      field_simp [(hp b).ne']
    nlinarith [hp b]

/-- Uniform real column selection: if every sweep is uniformly fast,
large and curvature controlled on `[T, ∞)`, then every interval of the
given length beyond `T` contains a common detuned column. -/
theorem exists_detuned_column {r : ℕ} (x : Fin r → ℝ → ℝ) (c h : Fin r → ℝ)
    {T ℓ δ M X C : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hδh : ∀ b, 32 * ((r : ℝ) + 1) * δ ≤ h b)
    (hM : 0 < M) (hMℓ : 32 * ((r : ℝ) + 1) * δ ≤ M * ℓ)
    (hX0 : 0 < X) (hXh : ∀ b, C * h b ≤ X * Real.log 2)
    (hx : ∀ b, Differentiable ℝ (x b)) (hx' : ∀ b, Differentiable ℝ (deriv (x b)))
    (hpos : ∀ b u, T ≤ u → 0 < x b u ∧ 0 < deriv (x b) u)
    (hX : ∀ b u, T ≤ u → X ≤ x b u)
    (hspeed : ∀ b u, T ≤ u → M ≤ deriv (x b) u)
    (hcurv : ∀ b u, T ≤ u → |deriv (deriv (x b)) u / (deriv (x b) u) ^ 2| ≤ C / x b u)
    {a : ℝ} (ha : T ≤ a) :
    ∃ u ∈ Icc a (a + ℓ), ∀ b (k : ℤ), 2 * δ ≤ |x b u - (c b + h b * k)| := by
  refine exists_common_lattice_safe x c h hℓ hδ hM hδh hMℓ hx
    (fun b u hu => hspeed b u (ha.trans hu.1)) ?_
  intro b s hs t ht hst
  exact deriv_le_two_mul_of_curvature hC (hx b) (hx' b) (hpos b) (hX b) hX0 (hcurv b)
    (hXh b) (ha.trans hs.1) (ha.trans ht.1) hst

end Hilbert16.SafeColumns

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.SafeColumns

/-- A single column avoids all finitely many real lattices, and its whole
applicable angular range remains uniformly separated from the poles.
Source: 02-flags.tex:842–865,879–899. -/
theorem flag_common_safe_columns_proof {r : ℕ} (S : SweepData r)
    (length : ℝ) (hlength : 0 < length) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ U : ℝ, ∀ a : ℝ, U ≤ a →
      ∃ u ∈ Set.Icc a (a + length),
        (∀ b, (S.sweep b).Safe (2 * δ) (u : ℂ)) ∧
        ∀ b z, z ∈ S.applicable b → z.re = u → (S.sweep b).Safe δ z := by
  set δ := detuning (fun b => (S.sweep b).period)
  obtain ⟨hδ, hδ2, hδh⟩ := detuning_spec (fun b => (S.sweep b).period)
    (fun b => (S.sweep b).period_positive)
  refine ⟨δ, hδ, hδ2, ?_⟩
  choose C hC hCev using S.curvature
  set Cmax : ℝ := ∑ b, C b
  have hCmax : ∀ b, C b ≤ Cmax := fun b =>
    Finset.single_le_sum (f := C) (fun b _ => (hC b).le) (Finset.mem_univ b)
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun b _ => (hC b).le
  set X : ℝ := 1 + ∑ b, Cmax * (S.sweep b).period / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX0 : 0 < X := by
    have : 0 ≤ ∑ b, Cmax * (S.sweep b).period / Real.log 2 :=
      Finset.sum_nonneg fun b _ => div_nonneg (mul_nonneg hCmax0
        (S.sweep b).period_positive.le) hlog2.le
    linarith
  have hXh : ∀ b, Cmax * (S.sweep b).period ≤ X * Real.log 2 := by
    intro b
    have hb : Cmax * (S.sweep b).period / Real.log 2 ≤
        ∑ b, Cmax * (S.sweep b).period / Real.log 2 :=
      Finset.single_le_sum (f := fun b => Cmax * (S.sweep b).period / Real.log 2)
        (fun b _ => div_nonneg (mul_nonneg hCmax0 (S.sweep b).period_positive.le) hlog2.le)
        (Finset.mem_univ b)
    have : Cmax * (S.sweep b).period = Cmax * (S.sweep b).period / Real.log 2 * Real.log 2 := by
      field_simp
    rw [this]
    nlinarith
  set M : ℝ := 1 + 32 * ((r : ℝ) + 1) * δ / length
  have hM : 0 < M := by positivity
  have hMℓ : 32 * ((r : ℝ) + 1) * δ ≤ M * length := by
    have : M * length = length + 32 * ((r : ℝ) + 1) * δ := by
      simp only [M]; field_simp
    linarith
  have hev : ∀ᶠ u in atTop, (∀ b, X ≤ (S.sweep b).realValue u ∧
      M ≤ deriv (S.sweep b).realValue u ∧
      |deriv (deriv (S.sweep b).realValue) u / (deriv (S.sweep b).realValue u) ^ 2| ≤
        C b / (S.sweep b).realValue u) ∧ S.shift.value u ≤ δ := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all]
      intro b
      exact ((S.diverges b).eventually_ge_atTop X).and
        (((S.derivative_diverges b).eventually_ge_atTop M).and (hCev b))
    · exact S.shift.tends_zero.eventually (ge_mem_nhds hδ)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hev
  refine ⟨U, fun a ha => ?_⟩
  have hdiff := fun b => differentiable_and_deriv ((S.smooth b).of_le le_top)
  obtain ⟨u, hu, hsafe⟩ := exists_detuned_column (fun b => (S.sweep b).realValue)
    (fun b => (S.sweep b).offset) (fun b => (S.sweep b).period) (T := U) (X := X) (C := Cmax)
    hlength hδ hCmax0 hδh hM hMℓ hX0 hXh (fun b => (hdiff b).1) (fun b => (hdiff b).2)
    (fun b u hu => ⟨lt_of_lt_of_le hX0 ((hU u hu).1 b).1,
      lt_of_lt_of_le hM ((hU u hu).1 b).2.1⟩)
    (fun b u hu => ((hU u hu).1 b).1) (fun b u hu => ((hU u hu).1 b).2.1)
    (fun b u hu => by
      have h := ((hU u hu).1 b).2.2
      have hxpos : 0 < (S.sweep b).realValue u := lt_of_lt_of_le hX0 ((hU u hu).1 b).1
      exact h.trans (div_le_div_of_nonneg_right (hCmax b) hxpos.le))
    ha
  refine ⟨u, hu, fun b => safe_real_of_detuning _ (hsafe b), ?_⟩
  intro b z hz hre
  have hua : U ≤ u := ha.trans hu.1
  refine safe_of_real_detuning (S.sweep b) (η := δ) (by linarith) ?_ ?_
  · intro q
    rw [hre]
    have := hsafe b q
    linarith
  · intro him
    have := S.complex_shift b z hz him
    rw [hre] at this ⊢
    exact this.trans (hU u hua).2

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.flag_common_safe_columns_proof
