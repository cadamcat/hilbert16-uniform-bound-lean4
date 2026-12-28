import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.NeighborTransport
import Hilbert16.AdditiveA.Pending.ConjugateGronwall
/-! # Transport along a segment with logarithmic loss -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma log_transport_bound_le {C c₀ u₀ u₁ : ℝ} (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u₁) :
    Real.exp ((C / c₀) * Real.log (u₁ / u₀)) ≤
      Real.exp (2 * C / c₀) * (u₁ / u₀) ^ (2 * C / c₀) := by
  have hdiv : 1 ≤ u₁ / u₀ := (one_le_div hu₀).mpr hu
  have hdiv_pos : 0 < u₁ / u₀ := lt_of_lt_of_le zero_lt_one hdiv
  have hpow1 : Real.exp ((C / c₀) * Real.log (u₁ / u₀)) = (u₁ / u₀) ^ (C / c₀) := by
    rw [mul_comm, Real.rpow_def_of_pos hdiv_pos]
  have hC_le : C / c₀ ≤ 2 * C / c₀ :=
    div_le_div_of_nonneg_right (by linarith) hc₀.le
  have hpow_le : (u₁ / u₀) ^ (C / c₀) ≤ (u₁ / u₀) ^ (2 * C / c₀) :=
    Real.rpow_le_rpow_of_exponent_le hdiv hC_le
  have hexp_ge : 1 ≤ Real.exp (2 * C / c₀) := by
    have : (0 : ℝ) ≤ 2 * C / c₀ := by positivity
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (2 * C / c₀) := Real.exp_le_exp.mpr this
  have hpow_nonneg : 0 ≤ (u₁ / u₀) ^ (2 * C / c₀) := Real.rpow_nonneg (le_of_lt hdiv_pos) _
  calc
    Real.exp ((C / c₀) * Real.log (u₁ / u₀)) = (u₁ / u₀) ^ (C / c₀) := hpow1
    _ ≤ (u₁ / u₀) ^ (2 * C / c₀) := hpow_le
    _ = 1 * (u₁ / u₀) ^ (2 * C / c₀) := (one_mul _).symm
    _ ≤ Real.exp (2 * C / c₀) * (u₁ / u₀) ^ (2 * C / c₀) :=
      mul_le_mul_of_nonneg_right hexp_ge hpow_nonneg

/-- Along a segment whose points stay at modulus at least `c₀ (m + ℓ₀ + s ‖B - A‖)`, the transport loss of a `C/‖ζ‖`
perturbation is the power `((m + ℓ₀ + s₀ ‖B - A‖)/(m + ℓ₀))^{C/c₀}` (instead of the exponential loss of `pathTransport_short`).
Proof sketch: split `[0, s₀]` at the points `s_j` where `m + ℓ₀ + s_j ‖B - A‖ = 2^j (m + ℓ₀)` (finitely many); on each piece the modulus is
`≥ c₀ 2^j (m + ℓ₀)` and the piece has length `≤ 2^j (m + ℓ₀)`, so `pathTransport_short` (with lower bound `c₀ 2^j (m + ℓ₀)`) gives a loss
`≤ e^{C/c₀}` per piece; chain with `PathTransport.trans` (`n` pieces, `n ≤ 1 + log₂ ((m + ℓ₀ + s₀ ‖B-A‖)/(m+ℓ₀))`), and
`e^{(C/c₀)(1 + log₂ t)} ≤ e^{C/c₀} t^{(C/c₀)/log 2}`; state the loss with the constant `e^{2C/c₀}` and exponent `2C/c₀` to absorb `1/log 2 < 2`.
Alternatively prove it directly from the Grönwall estimate `norm_le_of_deriv_sub_mul_le` applied to the reparametrization
`s ↦ A + (e^t - …)` making the rate constant. Source: `06-additive.tex:696–726`. -/
theorem pathTransport_segment_log {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} (hC : 0 ≤ C)
    (hμ : ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ) {A B : ℂ} {m ℓ₀ c₀ : ℝ} (hm : 0 < m) (hℓ₀ : 0 ≤ ℓ₀) (hc₀ : 0 < c₀)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, A + (s : ℂ) * (B - A) ∈ V)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, c₀ * (m + ℓ₀ + s * ‖B - A‖) ≤ ‖A + (s : ℂ) * (B - A)‖) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    PathTransport μ μ' C V A (A + (s₀ : ℂ) * (B - A))
      (Real.exp (2 * C / c₀) * ((m + ℓ₀ + s₀ * ‖B - A‖) / (m + ℓ₀)) ^ (2 * C / c₀)) := by
  let v : ℂ := B - A
  let L : ℝ := ‖v‖
  let u₀ : ℝ := m + ℓ₀
  let u₁ : ℝ := m + ℓ₀ + s₀ * L
  have hu₀ : 0 < u₀ := add_pos_of_pos_of_nonneg hm hℓ₀
  have hL : 0 ≤ L := norm_nonneg v
  have hs₀L : 0 ≤ s₀ * L := mul_nonneg hs₀.1 hL
  have hu : u₀ ≤ u₁ := by linarith
  have hdiv : 1 ≤ u₁ / u₀ := (one_le_div hu₀).mpr hu
  have hdiv_pos : 0 < u₁ / u₀ := lt_of_lt_of_le zero_lt_one hdiv
  have hpow_nonneg : 0 ≤ (u₁ / u₀) ^ (2 * C / c₀) := Real.rpow_nonneg (le_of_lt hdiv_pos) _
  have hexp_pos : 0 < Real.exp (2 * C / c₀) := Real.exp_pos _
  have hγ_nonneg : 0 ≤ Real.exp (2 * C / c₀) * (u₁ / u₀) ^ (2 * C / c₀) :=
    mul_nonneg hexp_pos.le hpow_nonneg
  refine ⟨hγ_nonneg, fun f f' hf hle => ?_⟩
  rcases hs₀L.eq_or_lt with hs₀L_zero | hs₀L_pos
  · have hs₀v : (s₀ : ℂ) * v = 0 := by
      rcases mul_eq_zero.mp hs₀L_zero.symm with h1 | h2
      · simp [h1]
      · have : v = 0 := norm_eq_zero.mp h2; simp [this]
    have hA : A + (s₀ : ℂ) * (B - A) = A := by
      change A + (s₀ : ℂ) * v = A
      rw [hs₀v, add_zero]
    have hratio : (m + ℓ₀ + s₀ * ‖B - A‖) / (m + ℓ₀) = 1 := by
      change u₁ / u₀ = 1
      have : u₁ = u₀ := by linarith [hs₀L_zero.symm]
      rw [this, div_self (ne_of_gt hu₀)]
    have hpow : ((m + ℓ₀ + s₀ * ‖B - A‖) / (m + ℓ₀)) ^ (2 * C / c₀) = 1 := by
      rw [hratio, Real.one_rpow]
    have hexp_ge : 1 ≤ Real.exp (2 * C / c₀) := by
      have : (0 : ℝ) ≤ 2 * C / c₀ := by positivity
      calc
        (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (2 * C / c₀) := Real.exp_le_exp.mpr this
    have hγ_ge : 1 ≤ Real.exp (2 * C / c₀) * ((m + ℓ₀ + s₀ * ‖B - A‖) / (m + ℓ₀)) ^ (2 * C / c₀) := by
      rw [hpow, mul_one]; exact hexp_ge
    rw [hA]
    have hdiff : (μ A - μ A).re = 0 := by simp
    rw [hdiff, Real.exp_zero, mul_one, neg_zero, Real.exp_zero, mul_one]
    exact ⟨le_mul_of_one_le_right (norm_nonneg _) hγ_ge,
           le_mul_of_one_le_right (norm_nonneg _) hγ_ge⟩
  · have hL_pos : 0 < L :=
      lt_of_le_of_ne hL (fun h => by rw [← h] at hs₀L_pos; simp at hs₀L_pos)
    have hu_lt : u₀ < u₁ := by linarith
    have hu_ratio : 1 < u₁ / u₀ := (one_lt_div hu₀).mpr hu_lt
    let T : ℝ := Real.log (u₁ / u₀)
    have hT_pos : 0 < T := Real.log_pos hu_ratio
    have hT_nonneg : 0 ≤ T := hT_pos.le
    have h_exp_T : Real.exp T = u₁ / u₀ := Real.exp_log (by linarith)
    let θ : ℝ → ℝ := fun t => (u₀ / L) * Real.exp t - (u₀ / L)
    let θ' : ℝ → ℝ := fun t => (u₀ / L) * Real.exp t
    have hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t :=
      fun t => ((Real.hasDerivAt_exp t).const_mul (u₀ / L)).sub_const (u₀ / L)
    have hθ_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ θ t := by
      intro t ht
      have : 1 ≤ Real.exp t := by
        calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
      have : 0 ≤ (u₀ / L) * (Real.exp t - 1) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hθ_le_s₀ : ∀ t ∈ Icc 0 T, θ t ≤ s₀ := by
      intro t ht
      have he : Real.exp t ≤ u₁ / u₀ := by
        calc Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr ht.2
          _ = u₁ / u₀ := h_exp_T
      have hmul : (u₀ / L) * Real.exp t ≤ (u₀ / L) * (u₁ / u₀) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      have heq : (u₀ / L) * (u₁ / u₀) = u₁ / L := by
        have : u₀ ≠ 0 := ne_of_gt hu₀
        have : L ≠ 0 := ne_of_gt hL_pos
        field_simp
      rw [heq] at hmul
      have : u₁ / L - u₀ / L = s₀ := by
        dsimp [u₁, u₀]
        calc (m + ℓ₀ + s₀ * L) / L - (m + ℓ₀) / L = (s₀ * L) / L := by ring
          _ = s₀ := mul_div_cancel_right₀ s₀ (ne_of_gt hL_pos)
      linarith
    have hθ_mem : ∀ t ∈ Icc 0 T, θ t ∈ Icc (0 : ℝ) 1 := by
      intro t ht
      exact ⟨hθ_nonneg t ht, (hθ_le_s₀ t ht).trans hs₀.2⟩
    have hθ0 : θ 0 = 0 := by
      dsimp [θ]
      rw [Real.exp_zero, mul_one, sub_self]
    have hθT : θ T = s₀ := by
      dsimp [θ]
      rw [h_exp_T]
      have heq : (u₀ / L) * (u₁ / u₀) = u₁ / L := by
        have : u₀ ≠ 0 := ne_of_gt hu₀
        have : L ≠ 0 := ne_of_gt hL_pos
        field_simp
      rw [heq]
      dsimp [u₁, u₀]
      calc (m + ℓ₀ + s₀ * L) / L - (m + ℓ₀) / L = (s₀ * L) / L := by ring
        _ = s₀ := mul_div_cancel_right₀ s₀ (ne_of_gt hL_pos)
    have hθ'_mul_L : ∀ t : ℝ, θ' t * L = u₀ + θ t * L := by
      intro t
      dsimp [θ', θ]
      have h1 : (u₀ / L) * Real.exp t * L = u₀ * Real.exp t := by
        have : L ≠ 0 := ne_of_gt hL_pos
        field_simp
      have h2 : ((u₀ / L) * Real.exp t - u₀ / L) * L = u₀ * Real.exp t - u₀ := by
        have : L ≠ 0 := ne_of_gt hL_pos
        field_simp
      linarith
    let Γ : ℝ → ℂ := fun t => A + (θ t : ℂ) * v
    have hΓ0 : Γ 0 = A := by
      dsimp [Γ]
      rw [hθ0, Complex.ofReal_zero, zero_mul, add_zero]
    have hΓT : Γ T = A + (s₀ : ℂ) * (B - A) := by
      dsimp [Γ, v]
      rw [hθT]
    have hΓ : ∀ t : ℝ, HasDerivAt Γ ((θ' t : ℂ) * v) t := by
      intro t
      have hcast : HasDerivAt (fun t => (θ t : ℂ)) (θ' t : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hθ t)
      have hmul := hcast.mul_const v
      have hadd := hmul.const_add A
      exact hadd
    let g : ℝ → ℂ := fun t => f (Γ t)
    let G : ℝ → ℂ := fun t => (θ' t : ℂ) * (f' (Γ t) * v)
    let N : ℝ → ℂ := fun t => μ (Γ t)
    let n : ℝ → ℂ := fun t => (θ' t : ℂ) * (μ' (Γ t) * v)
    let K : ℝ := C / c₀
    have hK : 0 ≤ K := div_nonneg hC hc₀.le
    have hg : ∀ t ∈ Icc 0 T, HasDerivAt g (G t) t := by
      intro t ht
      have ht' := hθ_mem t ht
      have hV_t := hV (θ t) ht'
      have hcomp := ((hf (Γ t) hV_t).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hΓ t)
      apply hcomp.congr_deriv
      dsimp [G]
      ring
    have hN : ∀ t ∈ Icc 0 T, HasDerivAt N (n t) t := by
      intro t ht
      have ht' := hθ_mem t ht
      have hV_t := hV (θ t) ht'
      have hcomp := ((hμ (Γ t) hV_t).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hΓ t)
      apply hcomp.congr_deriv
      dsimp [n]
      ring
    have hle' : ∀ t ∈ Icc 0 T, ‖G t - n t * g t‖ ≤ K * ‖g t‖ := by
      intro t ht
      have ht' := hθ_mem t ht
      have hV_t := hV (θ t) ht'
      have herror := hle (Γ t) hV_t
      have hlow_t := hlow (θ t) ht'
      have hθ'_pos : 0 < θ' t := by
        dsimp [θ']
        exact mul_pos (div_pos hu₀ hL_pos) (Real.exp_pos t)
      have hnorm_θ' : ‖(θ' t : ℂ)‖ = θ' t := by
        rw [Complex.norm_real, Real.norm_of_nonneg hθ'_pos.le]
      have h_diff_eq : G t - n t * g t = (θ' t : ℂ) * ((f' (Γ t) - μ' (Γ t) * f (Γ t)) * v) := by
        dsimp [G, n, g]
        ring
      have h_norm_diff : ‖G t - n t * g t‖ = θ' t * ‖f' (Γ t) - μ' (Γ t) * f (Γ t)‖ * L := by
        rw [h_diff_eq, norm_mul, norm_mul, hnorm_θ']
        dsimp [L, v]
        ring
      have h_bound : ‖f' (Γ t) - μ' (Γ t) * f (Γ t)‖ ≤ (C / (c₀ * (θ' t * L))) * ‖g t‖ := by
        have hlow_sub : c₀ * (θ' t * L) ≤ ‖Γ t‖ := by
          have h1 : c₀ * (m + ℓ₀ + θ t * ‖B - A‖) ≤ ‖A + (θ t : ℂ) * (B - A)‖ := hlow_t
          have h2 : m + ℓ₀ + θ t * ‖B - A‖ = θ' t * L := by
            change u₀ + θ t * L = θ' t * L
            exact (hθ'_mul_L t).symm
          have h3 : A + (θ t : ℂ) * (B - A) = Γ t := rfl
          rwa [h2, h3] at h1
        have hpos_den : 0 < c₀ * (θ' t * L) := by
          have : 0 < θ' t * L := mul_pos hθ'_pos hL_pos
          exact mul_pos hc₀ this
        have hdiv_le : C / ‖Γ t‖ ≤ C / (c₀ * (θ' t * L)) :=
          div_le_div_of_nonneg_left hC hpos_den hlow_sub
        exact (herror.trans (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)))
      calc
        ‖G t - n t * g t‖ = θ' t * ‖f' (Γ t) - μ' (Γ t) * f (Γ t)‖ * L := h_norm_diff
        _ = (θ' t * L) * ‖f' (Γ t) - μ' (Γ t) * f (Γ t)‖ := by ring
        _ ≤ (θ' t * L) * ((C / (c₀ * (θ' t * L))) * ‖g t‖) :=
          mul_le_mul_of_nonneg_left h_bound (by positivity)
        _ = (C / c₀) * ‖g t‖ := by
          have : θ' t * L ≠ 0 := ne_of_gt (mul_pos hθ'_pos hL_pos)
          have : c₀ ≠ 0 := ne_of_gt hc₀
          field_simp
        _ = K * ‖g t‖ := rfl
    have hgronwall := norm_le_of_deriv_sub_mul_le (f := g) (F := G) (M := N) (m := n)
      (a := 0) (b := T) hT_nonneg hK hg hN hle'
    have hK_T : K * (T - 0) = (C / c₀) * Real.log (u₁ / u₀) := by
      dsimp [K, T]
      ring
    have hloss_le : Real.exp (K * (T - 0)) ≤
        Real.exp (2 * C / c₀) * (u₁ / u₀) ^ (2 * C / c₀) := by
      rw [hK_T]
      exact log_transport_bound_le hC hc₀ hu₀ hu
    let D : ℝ := (μ (A + (s₀ : ℂ) * (B - A)) - μ A).re
    have hD_eq : (N T - N 0).re = D := by
      dsimp [N, D]
      rw [hΓT, hΓ0]
    constructor
    · calc
        ‖f (A + (s₀ : ℂ) * (B - A))‖ = ‖g T‖ := by rw [show g T = f (Γ T) from rfl, hΓT]
        _ ≤ ‖g 0‖ * Real.exp ((N T - N 0).re + K * (T - 0)) := hgronwall.1
        _ = ‖f A‖ * Real.exp (D + K * (T - 0)) := by rw [show g 0 = f (Γ 0) from rfl, hΓ0, hD_eq]
        _ = ‖f A‖ * Real.exp D * Real.exp (K * (T - 0)) := by rw [Real.exp_add]; ring
        _ ≤ ‖f A‖ * Real.exp D * (Real.exp (2 * C / c₀) * (u₁ / u₀) ^ (2 * C / c₀)) :=
          mul_le_mul_of_nonneg_left hloss_le (by positivity)
    · calc
        ‖f A‖ = ‖g 0‖ := by rw [show g 0 = f (Γ 0) from rfl, hΓ0]
        _ ≤ ‖g T‖ * Real.exp (-(N T - N 0).re + K * (T - 0)) := hgronwall.2
        _ = ‖f (A + (s₀ : ℂ) * (B - A))‖ * Real.exp (-D + K * (T - 0)) := by
          rw [show g T = f (Γ T) from rfl, hΓT, hD_eq]
        _ = ‖f (A + (s₀ : ℂ) * (B - A))‖ * Real.exp (-D) * Real.exp (K * (T - 0)) := by
          rw [Real.exp_add]; ring
        _ ≤ ‖f (A + (s₀ : ℂ) * (B - A))‖ * Real.exp (-D) *
              (Real.exp (2 * C / c₀) * (u₁ / u₀) ^ (2 * C / c₀)) :=
          mul_le_mul_of_nonneg_left hloss_le (by positivity)

end Hilbert16.AdditiveA
