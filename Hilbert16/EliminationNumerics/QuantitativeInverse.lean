import Hilbert16.Blueprint.Elimination.QuantitativeInverse.InverseScaleBounds
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.InverseDerivatives
import Hilbert16.EliminationNumerics.LocalInverse
/-!
# Quantitative local inversion with power-sized balls

The source ball has radius `s r^(a + c + β)` where `β` dominates the forward
derivative exponents through order `max k 2`. On it `L⁻¹ Df` stays within `1/2`
of the identity, so the map is invertible onto the image ball of radius
`s r^(a + 2c + β) / (4 C)`. Inverse derivatives of order `j` cost the power
`(c + β) j²`.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem inv_pow_le_inv_pow_of_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {m n : ℕ} (h : m ≤ n) :
    (r ^ m)⁻¹ ≤ (r ^ n)⁻¹ :=
  inv_anti₀ (pow_pos hr0 _) (pow_le_pow_of_le_one hr0.le hr1 h)

theorem one_le_inv_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (m : ℕ) : 1 ≤ (r ^ m)⁻¹ :=
  one_le_inv₀ (pow_pos hr0 _) |>.2 (pow_le_one₀ hr0.le hr1)

end Hilbert16.EliminationNumerics

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics Filter Metric Set

theorem quantitative_local_inverse_proof (k a c : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) :
    ∃ (sourceExponent imageExponent : ℕ) (inverseExponent : ℕ → ℕ),
    ∀ (n : ℕ) (r : NumericalWidth) (f : ℕ → Space n → Space n)
      (anchor : ℕ → Space n) (B : InverseScaleBounds r f anchor k a c b),
    ∃ (sourceConstant imageConstant inverseConstant : ℝ),
      0 < sourceConstant ∧ 0 < imageConstant ∧ 0 < inverseConstant ∧
      ∀ᶠ q in atTop,
        Metric.ball (anchor q) (sourceConstant * r.value q ^ sourceExponent) ⊆ B.domain q ∧
        Nonempty (PowerInverse (f q) (anchor q) (r.value q)
          (sourceConstant * r.value q ^ sourceExponent)
          (imageConstant * r.value q ^ imageExponent)
          (2 * B.constant) k c inverseExponent inverseConstant) := by
  set K := max k 2 with hKdef
  have hK2 : 2 ≤ K := le_max_right _ _
  have hkK : k ≤ K := le_max_left _ _
  set β := ∑ j ∈ Finset.range (K + 1), b j with hβ
  have hbβ : ∀ j, j ≤ K → b j ≤ β := fun j hj =>
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine ⟨a + c + β, a + c + β + c, fun j => (c + β) * (j * j), ?_⟩
  intro n r f anchor B
  obtain ⟨CΨ, hCΨ, hΨ⟩ := inverse_derivative_bounds (E := Space n) K
  set C' := max B.constant 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  have hCC' : B.constant ≤ C' := le_max_left _ _
  set sC := min B.sourceConstant (1 / (2 * C' ^ 2)) with hsC
  have hsC0 : 0 < sC := lt_min B.sourceConstant_positive (by positivity)
  set κ := inverseKappa CΨ
  set invC := ∑ j ∈ Finset.range (k + 1), κ j ^ j * C' ^ (2 * (j * j)) with hinvC
  have hκ1 : ∀ j, 1 ≤ κ j := one_le_inverseKappa hCΨ
  have hterm0 : ∀ j, 0 ≤ κ j ^ j * C' ^ (2 * (j * j)) := fun j => by
    have := hκ1 j; positivity
  have hterm : ∀ j, j ≤ k → κ j ^ j * C' ^ (2 * (j * j)) ≤ invC := fun j hj =>
    Finset.single_le_sum (f := fun j => κ j ^ j * C' ^ (2 * (j * j))) (fun j _ => hterm0 j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hinvC0 : 0 < invC := by
    have h := hterm 0 (Nat.zero_le _)
    simp only [pow_zero, mul_zero, one_mul] at h
    linarith
  refine ⟨sC, sC / (4 * C'), invC, hsC0, by positivity, hinvC0, Eventually.of_forall ?_⟩
  intro q
  set rq := r.value q with hrq
  have hr0 : 0 < rq := r.positive q
  have hr1 : rq ≤ 1 := r.small q
  set x₀ := anchor q
  set ρ := sC * rq ^ (a + c + β) with hρdef
  have hρ0 : 0 < ρ := by positivity
  set l₀ := B.constant * (rq ^ c)⁻¹
  set l := C' * (rq ^ c)⁻¹ with hldef
  set Λ := C' * (rq ^ β)⁻¹ with hΛdef
  have hc1 := one_le_inv_pow hr0 hr1 c
  have hβ1 := one_le_inv_pow hr0 hr1 β
  have hl1 : 1 ≤ l := one_le_mul_of_one_le_of_one_le hC'1 hc1
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hC'1 hβ1
  have hl₀l : l₀ ≤ l := mul_le_mul_of_nonneg_right hCC' (by positivity)
  have hρa : ρ ≤ B.sourceConstant * rq ^ a :=
    mul_le_mul (min_le_left _ _) (pow_le_pow_of_le_one hr0.le hr1 (by omega)) (by positivity)
      B.sourceConstant_positive.le
  have hball : ball x₀ ρ ⊆ ball x₀ (B.sourceConstant * rq ^ a) := ball_subset_ball hρa
  have hdom : ball x₀ ρ ⊆ B.domain q := hball.trans (B.source_room q)
  have hsmooth : ContDiffOn ℝ K (f q) (ball x₀ ρ) := (B.smooth q).mono hdom
  have hfb : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ ball x₀ ρ, ‖iteratedFDeriv ℝ j (f q) x‖ ≤ Λ := by
    intro j h1 h2 x hx
    calc ‖iteratedFDeriv ℝ j (f q) x‖ ≤ B.constant * (rq ^ b j)⁻¹ :=
          B.forward_bound q j h1 h2 x (hball hx)
      _ ≤ C' * (rq ^ β)⁻¹ :=
          mul_le_mul hCC' (inv_pow_le_inv_pow_of_le hr0 hr1 (hbβ j h2)) (by positivity)
            hC'0.le
  have hsmall : ρ * l * Λ ≤ 1 / 2 := by
    have hpow : rq ^ (a + c + β) * (rq ^ c)⁻¹ * (rq ^ β)⁻¹ = rq ^ a := by
      rw [pow_add, pow_add]; field_simp
    have hra : rq ^ a ≤ 1 := pow_le_one₀ hr0.le hr1
    calc ρ * l * Λ = sC * C' ^ 2 * (rq ^ (a + c + β) * (rq ^ c)⁻¹ * (rq ^ β)⁻¹) := by
          rw [hρdef, hldef, hΛdef]; ring
      _ = sC * C' ^ 2 * rq ^ a := by rw [hpow]
      _ ≤ 1 / (2 * C' ^ 2) * C' ^ 2 * 1 := by
          gcongr
          exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  obtain ⟨g, hgs, hgmaps, hright, hleft, hinj, hcorr, hdg, -⟩ :=
    local_inverse_of_bounds hK2 hρ0 hl1 (B.inverse_bound q) hl₀l hsmooth (B.derivative q) hfb
      hsmall
  have hrad : ρ / (4 * l) = sC / (4 * C') * rq ^ (a + c + β + c) := by
    rw [hρdef, hldef, pow_add rq (a + c + β) c]
    field_simp
  rw [hrad] at hgs hgmaps hright hleft hcorr hdg
  have hnear := (near_identity_of_bounds hK2 (by linarith) ((B.inverse_bound q).trans hl₀l)
    hsmooth (B.derivative q) hfb hsmall).2
  have hder := inverse_iteratedFDeriv_bound (by omega : 1 ≤ K) hCΨ hΨ isOpen_ball isOpen_ball
    hsmooth hgs (fun y hy => hgmaps y hy) (B.linearization q) hl1 hΛ1
    ((B.inverse_bound q).trans hl₀l) hfb hnear hdg
  refine ⟨hdom, ⟨{
    inverse := g
    smooth := hgs.of_le (by exact_mod_cast hkK)
    maps_to := hgmaps
    right_inverse := hright
    left_inverse := hleft
    injective := hinj
    correction := fun y hy => by
      have h := hcorr y hy
      calc ‖g y - x₀‖ ≤ 2 * l₀ * ‖y - f q x₀‖ := h
        _ = 2 * B.constant * (rq ^ c)⁻¹ * ‖y - f q x₀‖ := by ring
    derivative_bound := fun j h1 h2 y hy => by
      have h := hder j (h2.trans hkK) j h1 le_rfl y hy
      have hid : (κ j * (l * Λ) ^ j) ^ j =
          κ j ^ j * C' ^ (2 * (j * j)) * (rq ^ ((c + β) * (j * j)))⁻¹ := by
        have hinv : (rq ^ ((c + β) * (j * j)))⁻¹ = ((rq ^ c)⁻¹ * (rq ^ β)⁻¹) ^ (j * j) := by
          rw [← mul_inv, ← pow_add, inv_pow, ← pow_mul]
        rw [hinv, hldef, hΛdef]
        ring
      calc ‖iteratedFDeriv ℝ j g y‖ ≤ (κ j * (l * Λ) ^ j) ^ j := h
        _ = κ j ^ j * C' ^ (2 * (j * j)) * (rq ^ ((c + β) * (j * j)))⁻¹ := hid
        _ ≤ invC * (rq ^ ((c + β) * (j * j)))⁻¹ :=
            mul_le_mul_of_nonneg_right (hterm j h2) (by positivity) }⟩⟩

#print axioms quantitative_local_inverse_proof

end Hilbert16.Blueprint.Packages
