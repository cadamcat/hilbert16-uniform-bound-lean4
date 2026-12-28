import Hilbert16.AdditiveA.Pending.ConjugateGronwall
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Transport along a segment away from the origin -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/- Proof sketch. Fix `s₀ ∈ [0, 1]`. Parametrize `γ s = A + s (B - A)` on `[0, s₀]`; with
`g = f ∘ γ`, `G s = f' (γ s) (B - A)`, `N = μ ∘ γ`, `n s = μ' (γ s) (B - A)` (chain rule through
`Complex.ofReal`), `‖G - n g‖ ≤ ‖B - A‖ C / ‖γ s‖ ‖g‖ ≤ (C ‖B - A‖ / m) ‖g‖`. Apply
`norm_le_of_deriv_sub_mul_le` on `[0, s₀]` with `K = C ‖B - A‖ / m`; then
`K * s₀ ≤ C ‖B - A‖ / m` (monotonicity of `Real.exp`). -/
/-- Transport along a segment on which `|w| ≥ m`, to every point of it. -/
theorem short_leg_transport {f f' μ μ' : ℂ → ℂ} {A B : ℂ} {C m : ℝ} (hm : 0 < m)
    (hC : 0 ≤ C)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, m ≤ ‖A + (s : ℂ) * (B - A)‖)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt f (f' (A + (s : ℂ) * (B - A))) (A + (s : ℂ) * (B - A)))
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt μ (μ' (A + (s : ℂ) * (B - A))) (A + (s : ℂ) * (B - A)))
    (hle : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖f' (A + (s : ℂ) * (B - A)) - μ' (A + (s : ℂ) * (B - A)) * f (A + (s : ℂ) * (B - A))‖ ≤
        C / ‖A + (s : ℂ) * (B - A)‖ * ‖f (A + (s : ℂ) * (B - A))‖) :
    ∀ s₀ ∈ Icc (0 : ℝ) 1,
      ‖f (A + (s₀ : ℂ) * (B - A))‖ ≤
          ‖f A‖ * Real.exp ((μ (A + (s₀ : ℂ) * (B - A)) - μ A).re) *
            Real.exp (C * ‖B - A‖ / m) ∧
        ‖f A‖ ≤ ‖f (A + (s₀ : ℂ) * (B - A))‖ *
          Real.exp (-(μ (A + (s₀ : ℂ) * (B - A)) - μ A).re) * Real.exp (C * ‖B - A‖ / m) := by
  intro s₀ hs₀
  let v : ℂ := B - A
  let γ : ℝ → ℂ := fun s => A + (s : ℂ) * v
  let g : ℝ → ℂ := fun s => f (γ s)
  let G : ℝ → ℂ := fun s => f' (γ s) * v
  let N : ℝ → ℂ := fun s => μ (γ s)
  let n : ℝ → ℂ := fun s => μ' (γ s) * v
  let K : ℝ := C * ‖v‖ / m
  have hs01 : ∀ s ∈ Icc (0 : ℝ) s₀, s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    exact ⟨hs.1, hs.2.trans hs₀.2⟩
  have hγ : ∀ s : ℝ, HasDerivAt γ v s := by
    intro s
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) s
      exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)
    have hmul := hcast.mul_const v
    have hadd := hmul.const_add A
    simpa [γ] using hadd
  have hg : ∀ s ∈ Icc (0 : ℝ) s₀, HasDerivAt g (G s) s := by
    intro s hs
    have hs' := hs01 s hs
    have hcomp := ((hf s hs').hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hγ s)
    simpa [g, G, Function.comp_def, v, mul_comm] using hcomp
  have hN : ∀ s ∈ Icc (0 : ℝ) s₀, HasDerivAt N (n s) s := by
    intro s hs
    have hs' := hs01 s hs
    have hcomp := ((hμ s hs').hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hγ s)
    simpa [N, n, Function.comp_def, v, mul_comm] using hcomp
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC (norm_nonneg _)) hm.le
  have hle' : ∀ s ∈ Icc (0 : ℝ) s₀, ‖G s - n s * g s‖ ≤ K * ‖g s‖ := by
    intro s hs
    have hs' := hs01 s hs
    have hden := hlow s hs'
    have hdiv : C / ‖γ s‖ ≤ C / m := div_le_div_of_nonneg_left hC hm hden
    have herror := hle s hs'
    change ‖f' (γ s) * v - (μ' (γ s) * v) * f (γ s)‖ ≤ K * ‖f (γ s)‖
    calc
      ‖f' (γ s) * v - (μ' (γ s) * v) * f (γ s)‖ =
          ‖f' (γ s) - μ' (γ s) * f (γ s)‖ * ‖v‖ := by
        rw [show f' (γ s) * v - (μ' (γ s) * v) * f (γ s) =
          (f' (γ s) - μ' (γ s) * f (γ s)) * v by ring, norm_mul]
      _ ≤ (C / ‖γ s‖ * ‖f (γ s)‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right herror (norm_nonneg _)
      _ ≤ (C / m * ‖f (γ s)‖) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)) (norm_nonneg _)
      _ = K * ‖g s‖ := by
        simp only [g, K]
        ring
  have hgronwall := norm_le_of_deriv_sub_mul_le (f := g) (F := G) (M := N) (m := n)
    (a := 0) (b := s₀) (K := K) hs₀.1 hK hg hN hle'
  have hfactor : K * s₀ ≤ K := by
    simpa using mul_le_mul_of_nonneg_left hs₀.2 hK
  let D : ℝ := (μ (γ s₀) - μ A).re
  have hforward : ‖f (γ s₀)‖ ≤ ‖f A‖ * Real.exp (D + K) := by
    calc
      ‖f (γ s₀)‖ ≤ ‖f A‖ * Real.exp (D + K * s₀) := by
        simpa [g, N, γ, v, D] using hgronwall.1
      _ ≤ ‖f A‖ * Real.exp (D + K) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (by linarith)
  have hback : ‖f A‖ ≤ ‖f (γ s₀)‖ * Real.exp (-D + K) := by
    calc
      ‖f A‖ ≤ ‖f (γ s₀)‖ * Real.exp (-D + K * s₀) := by
        simpa [g, N, γ, v, D] using hgronwall.2
      _ ≤ ‖f (γ s₀)‖ * Real.exp (-D + K) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · calc
      ‖f (γ s₀)‖ ≤ ‖f A‖ * Real.exp (D + K) := hforward
      _ = ‖f A‖ * Real.exp D * Real.exp K := by rw [Real.exp_add]; ring
  · calc
      ‖f A‖ ≤ ‖f (γ s₀)‖ * Real.exp (-D + K) := hback
      _ = ‖f (γ s₀)‖ * Real.exp (-D) * Real.exp K := by rw [Real.exp_add]; ring

end Hilbert16.AdditiveA
