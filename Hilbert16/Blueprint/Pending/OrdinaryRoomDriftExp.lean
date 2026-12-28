import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Vertical drift of exponential probe families -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem norm_exp_sub_one_le_norm_mul_exp (x : ℂ) :
    ‖Complex.exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp x 1
  simpa using this

/- Proof sketch. Take `C := max 0 M₀ * Real.exp L₀ * max 0 D₀`. Fix `i sign j z` with `z` in the
room and `|z.im| ≤ 1`; write `x := z.re`, `y := z.im`. The room lies in the ordinary domain
(`(test i).full_ordinary_range sign j z hz`), so `hexp` gives `-(δ i) * (x - τ i) ≤ L₀`. By `hval`
and `hreference` the `j`-th coordinate of the drift is
`(c i j : ℂ) * (exp (-(δ i) * (z - τ i)) - exp (-(δ i) * (x - τ i)))` (`Complex.ofReal_exp`), and
`-(δ i) * (z - τ i) = -(δ i) * (x - τ i) - (δ i * y) * Complex.I`, so its norm is
`|c i j| * exp (-(δ i) * (x - τ i)) * ‖exp (-(δ i * y) * I) - 1‖ ≤ M₀ * exp L₀ * (δ i * |y|)`
(`Complex.norm_exp_ofReal_mul_I`, `‖exp (θ I) - 1‖ ≤ |θ|`), and `δ i ≤ D₀`. Bound the sup norm
coordinatewise (`pi_norm_le_iff_of_nonneg`).
source: 04-calculus.tex:49–52,780–783; 03-separation.tex:91–98 (the probe exponentials).
constants: C = max 0 M₀ · exp L₀ · max 0 D₀. -/
/-- A family of exponential probes `b + c_i e^{-δ_i (z - τ_i)}` with real references
`b + c_i e^{-δ_i (u - τ_i)}`, bounded offsets and rates, and an exponent bounded on the ordinary
domains, has a vertical drift constant on its rooms.
Source: 04-calculus.tex:49–52,780–783. -/
theorem OrdinaryRoomDrift.of_exp_ordinary {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (δ τ : ι → ℝ) (c : ι → Space n) (D₀ M₀ L₀ : ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (hδD : ∀ i, δ i ≤ D₀) (hc : ∀ i j, |c i j| ≤ M₀)
    (hexp : ∀ i z, z ∈ (test i).ordinary.domain → -(δ i) * (z.re - τ i) ≤ L₀)
    (hval : ∀ i (z : ℂ), (test i).ordinary.value z =
      fun j => (b j : ℂ) + (c i j : ℂ) * Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ))))
    (hreference : ∀ i, (test i).ordinary.real_reference =
      fun u j => b j + c i j * Real.exp (-(δ i) * (u - τ i))) :
    OrdinaryRoomDrift test := by
  let C := max 0 M₀ * Real.exp L₀ * (max 0 D₀ * Real.exp (max 0 D₀))
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, fun i sign j z hz hf hy => ?_⟩
  have hzdom : z ∈ (test i).ordinary.domain :=
    ((test i).full_ordinary_range sign j z hz hf).1
  have hL : -(δ i) * (z.re - τ i) ≤ L₀ := hexp i z hzdom
  have hC_nonneg : 0 ≤ C * |z.im| := mul_nonneg hC0 (abs_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hC_nonneg]
  intro l
  have hcoord : ((test i).ordinary.value z - fun l => ((test i).ordinary.real_reference z.re l : ℂ)) l =
      (c i l : ℂ) * (Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ))) -
        Complex.exp ((-(δ i) * (z.re - τ i) : ℝ) : ℂ)) := by
    dsimp
    rw [hval i z, hreference i]
    dsimp
    push_cast
    ring
  rw [hcoord, norm_mul]
  set w : ℂ := -(δ i : ℂ) * (z - (τ i : ℂ))
  set u : ℝ := -(δ i) * (z.re - τ i)
  set Δ : ℂ := -((δ i * z.im : ℝ) : ℂ) * Complex.I
  have hw_eq : w = (u : ℂ) + Δ := by
    dsimp [w, u, Δ]
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    nth_rw 1 [hz_eq]
    push_cast
    ring
  have hfactor : Complex.exp w - Complex.exp (u : ℂ) = Complex.exp (u : ℂ) * (Complex.exp Δ - 1) := by
    rw [hw_eq, Complex.exp_add]
    ring
  have hΔ_norm : ‖Δ‖ = δ i * |z.im| := by
    dsimp [Δ]
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ i)]
  have hΔ_le : ‖Δ‖ ≤ max 0 D₀ := by
    rw [hΔ_norm]
    have h1 : δ i ≤ max 0 D₀ := (hδD i).trans (le_max_right 0 D₀)
    have h2 : δ i * |z.im| ≤ max 0 D₀ * 1 := mul_le_mul h1 hy (abs_nonneg _) (le_max_left 0 D₀)
    rwa [mul_one] at h2
  have hsub_norm : ‖Complex.exp Δ - 1‖ ≤ max 0 D₀ * Real.exp (max 0 D₀) * |z.im| := by
    have h_ineq := norm_exp_sub_one_le_norm_mul_exp Δ
    have h_exp_le : Real.exp ‖Δ‖ ≤ Real.exp (max 0 D₀) := Real.exp_le_exp.mpr hΔ_le
    have h_first : ‖Δ‖ ≤ max 0 D₀ * |z.im| := by
      rw [hΔ_norm]
      exact mul_le_mul_of_nonneg_right ((hδD i).trans (le_max_right 0 D₀)) (abs_nonneg _)
    calc
      ‖Complex.exp Δ - 1‖ ≤ ‖Δ‖ * Real.exp ‖Δ‖ := h_ineq
      _ ≤ (max 0 D₀ * |z.im|) * Real.exp (max 0 D₀) :=
        mul_le_mul h_first h_exp_le (Real.exp_pos _).le (mul_nonneg (le_max_left 0 D₀) (abs_nonneg _))
      _ = max 0 D₀ * Real.exp (max 0 D₀) * |z.im| := by ring
  have hexp_u : ‖Complex.exp (u : ℂ)‖ ≤ Real.exp L₀ := by
    dsimp [u]
    rw [Complex.norm_exp_ofReal]
    exact Real.exp_le_exp.mpr hL
  have hdiff_norm : ‖Complex.exp w - Complex.exp (u : ℂ)‖ ≤
      Real.exp L₀ * (max 0 D₀ * Real.exp (max 0 D₀)) * |z.im| := by
    rw [hfactor, norm_mul]
    calc
      ‖Complex.exp (u : ℂ)‖ * ‖Complex.exp Δ - 1‖ ≤
          Real.exp L₀ * (max 0 D₀ * Real.exp (max 0 D₀) * |z.im|) :=
        mul_le_mul hexp_u hsub_norm (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp L₀ * (max 0 D₀ * Real.exp (max 0 D₀)) * |z.im| := by ring
  have hc_norm : ‖(c i l : ℂ)‖ ≤ max 0 M₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hc i l).trans (le_max_right 0 M₀)
  calc
    ‖(c i l : ℂ)‖ * ‖Complex.exp w - Complex.exp (u : ℂ)‖ ≤
        max 0 M₀ * (Real.exp L₀ * (max 0 D₀ * Real.exp (max 0 D₀)) * |z.im|) :=
      mul_le_mul hc_norm hdiff_norm (norm_nonneg _) (le_max_left 0 M₀)
    _ = C * |z.im| := by
      dsimp [C]
      ring

end Hilbert16.Blueprint
