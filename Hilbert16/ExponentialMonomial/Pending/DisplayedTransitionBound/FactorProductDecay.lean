import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductAlgebra
import Hilbert16.ExponentialMonomial.SubJetBounds
/-! # Support-based decay of a finite factor-product error -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {q : ℕ}

private theorem list_prod_exp_bound {ι : Type*} (L : List ι) (lower : ι → ℝ)
    (D eta u : ℝ) :
    (L.map fun i => D * Real.exp ((-lower i + eta) * u)).prod =
      D ^ L.length * Real.exp ((-(L.map lower).sum + (L.length : ℝ) * eta) * u) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, Nat.cast_succ]
    rw [ih, pow_succ]
    have he : (-(lower a + (L.map lower).sum) + ((L.length : ℝ) + 1) * eta) * u =
        (-lower a + eta) * u + (-(L.map lower).sum + (L.length : ℝ) * eta) * u := by ring
    rw [he, Real.exp_add]
    ring

/-- Each factor contributes its own support lower bound. The product error
therefore uses their sum, exactly the lower bound appearing in coreKidShift. -/
theorem subJetBound_list_prod_exp_error {ι : Type*} {L : List ι}
    {F G : ι → ComplexSpace q → ℂ} {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hF : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (hG : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)}
    (lower : ι → ℝ) {D E eta u T : ℝ}
    (hlower : ∀ i ∈ L, lower i ≤ 0) (hD : 1 ≤ D)
    (hE : 0 ≤ E) (heta : 0 ≤ eta) (hu : 0 ≤ u)
    (hFB : ∀ i ∈ L, SubJetBound (F i) x w (D * Real.exp ((-lower i + eta) * u)))
    (hGB : ∀ i ∈ L, SubJetBound (G i) x w (D * Real.exp ((-lower i + eta) * u)))
    (herr : ∀ i ∈ L, SubJetBound (fun y => F i y - G i y) x w (E * Real.exp (-T * u))) :
    SubJetBound (fun y => (L.map fun i => F i y).prod - (L.map fun i => G i y).prod) x w
      ((L.length : ℝ) * ((2 : ℝ) ^ w.length * D) ^ L.length * E *
        Real.exp (-(T + (L.map lower).sum - (L.length : ℝ) * eta) * u)) := by
  let M := fun i => D * Real.exp ((-lower i + eta) * u)
  have hM1 : ∀ i ∈ L, 1 ≤ M i := by
    intro i hi
    have hexp : 1 ≤ Real.exp ((-lower i + eta) * u) :=
      Real.one_le_exp (mul_nonneg (by linarith [hlower i hi]) hu)
    exact one_le_mul_of_one_le_of_one_le hD hexp
  have hrel : ∀ i ∈ L, SubJetBound (fun y => F i y - G i y) x w
      (M i * (E * Real.exp (-T * u))) := by
    intro i hi
    exact (herr i hi).mono
      (le_mul_of_one_le_left (mul_nonneg hE (Real.exp_nonneg _)) (hM1 i hi))
  have hbound := subJetBound_list_prod_relative_error hU hF hG hx
    (fun i hi => (zero_le_one.trans (hM1 i hi)))
    (mul_nonneg hE (Real.exp_nonneg _)) hFB hGB hrel
  refine hbound.mono (le_of_eq ?_)
  dsimp only [M]
  rw [list_prod_exp_bound]
  have he : Real.exp ((-(L.map lower).sum + (L.length : ℝ) * eta) * u) *
      Real.exp (-T * u) =
      Real.exp (-(T + (L.map lower).sum - (L.length : ℝ) * eta) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_pow]
  calc
    _ = (L.length : ℝ) * ((2 : ℝ) ^ w.length) ^ L.length * D ^ L.length * E *
        (Real.exp ((-(L.map lower).sum + (L.length : ℝ) * eta) * u) * Real.exp (-T * u)) := by ring
    _ = _ := by rw [he]; ring

end Hilbert16.ExponentialMonomial
