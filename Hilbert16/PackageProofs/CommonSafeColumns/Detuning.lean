import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.CommonSafeColumns.Lattice
import Hilbert16.PackageProofs.CommonSafeColumns.SlowVariation
noncomputable section

namespace Hilbert16.PackageProofs.CommonSafeColumns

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

end Hilbert16.PackageProofs.CommonSafeColumns
