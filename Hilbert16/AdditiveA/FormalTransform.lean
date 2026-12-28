import Hilbert16.AdditiveA.FiberParts
import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The formal slow fiber change of the damped additive model

The fiber change `v = T (x, u)` solves `∂_w T + λ u ∂_u T = σ (1 + Z) T + g (T) / w`
with the linear slope `λ = σ (1 + Z) + s / w`. With `h = 1 / w` and
`∂_w = h (D - h ∂_h)` on functions of the formal arguments, the formal change
`T̂ = ∑ h ^ j T̂_j (Y, u)` with `T̂_0 = u` is determined by
`σ (1 + Z) (u ∂_u - 1) T̂_{j+1} = [h ^ j] g (Y, ∑_{i ≤ j} T̂_i h ^ i) - (D - j) T̂_j
  - ∑_{i + k = j} s_i u ∂_u T̂_k`,
where `s_i` are the formal state slope coefficients. The operator `u ∂_u - 1` is
inverted on power series in `u` with no linear term. Only the previous
coefficients are differentiated, so the recursion is triangular.
Source: `06-additive.tex:285–316,351–364,475–560`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The inverse of `u ∂_u - 1` on power series in `u`, normalized to have no
linear term: `∑ c_m u ^ m ↦ -c_0 + ∑_{m ≥ 2} c_m u ^ m / (m - 1)`. -/
def fiberInv (F : ℂ → ℂ) (u : ℂ) : ℂ :=
  -F 0 + ∑' m : ℕ, iteratedDeriv (m + 2) F 0 / ((m + 2).factorial : ℂ) /
    ((m + 1 : ℕ) : ℂ) * u ^ (m + 2)

/-- The truncation `∑_{i ≤ j} T_i h ^ i` of a formal fiber change. -/
def formalTransformTrunc {S : AdditiveASpec} (T : ℕ → FormalPoint S → ℂ → ℂ) (j : ℕ)
    (Y : FormalPoint S) (u h : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (j + 1), T i Y u * h ^ i

/-- The right side of the formal fiber recursion at slow order `j`. -/
def formalTransformRHS (S : AdditiveASpec) (T : ℕ → FormalPoint S → ℂ → ℂ) (j : ℕ)
    (Y : FormalPoint S) (u : ℂ) : ℂ :=
  formalForcing S (fun Y' h => formalTransformTrunc T j Y' u h) j Y -
    (formalEuler S (fun Y' => T j Y' u) Y - (j : ℂ) * T j Y u) -
    ∑ k ∈ Finset.range (j + 1), formalSlope S (j - k) Y * (u * deriv (T k Y) u)

/-- The formal fiber change coefficients `T̂_j (Y, u)`. -/
def formalTransform (S : AdditiveASpec) : ℕ → FormalPoint S → ℂ → ℂ :=
  strongSeq (fun _ _ => 0) (fun n T => if n = 0 then fun _ u => u else
    fun Y u => (formalDiagonal S Y)⁻¹ * fiberInv (formalTransformRHS S T (n - 1) Y) u)

theorem formalTransformRHS_congr (S : AdditiveASpec) {T T' : ℕ → FormalPoint S → ℂ → ℂ}
    (j : ℕ) (hT : ∀ i ≤ j, T i = T' i) : formalTransformRHS S T j = formalTransformRHS S T' j := by
  funext Y u
  have htr : (fun Y' h => formalTransformTrunc T j Y' u h) =
      (fun Y' h => formalTransformTrunc T' j Y' u h) := by
    funext Y' h
    unfold formalTransformTrunc
    exact Finset.sum_congr rfl fun i hi => by
      rw [hT i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  unfold formalTransformRHS
  rw [htr, hT j le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [hT k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

theorem formalTransform_zero (S : AdditiveASpec) (Y : FormalPoint S) (u : ℂ) :
    formalTransform S 0 Y u = u := by
  unfold formalTransform
  rw [strongSeq_eq]
  simp

theorem formalTransform_succ (S : AdditiveASpec) (j : ℕ) (Y : FormalPoint S) (u : ℂ) :
    formalTransform S (j + 1) Y u =
      (formalDiagonal S Y)⁻¹ * fiberInv (formalTransformRHS S (formalTransform S) j Y) u := by
  conv_lhs => unfold formalTransform; rw [strongSeq_eq]
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  rw [formalTransformRHS_congr S j (T' := formalTransform S)]
  intro i hi
  funext Y' u'
  simp only [show i < j + 1 by omega, if_true]
  rfl

/-- The scaled majorant sequence of the formal fiber change: `μ_0 = r` and
`μ_{k+1} = ε (μ_k + ∑_{i ≤ k} θ ^ (k - i) μ_i + ∑_{n ≤ k} B / s ^ n [X ^ k] (∑_{1 ≤ i ≤ k} μ_i X ^ i) ^ n)`. -/
def fiberGevreyMajorant (ε θ B s r : ℝ) : ℕ → ℝ :=
  strongSeq 0 (fun n μ => if n = 0 then r else
    ε * (μ (n - 1) + ∑ i ∈ Finset.range n, θ ^ (n - 1 - i) * μ i +
      ∑ m ∈ Finset.range n, B / s ^ m *
        ((∑ i ∈ Finset.range n, C (if i = 0 then 0 else μ i) * X ^ i) ^ m).coeff (n - 1)))

theorem fiberGevreyMajorant_zero (ε θ B s r : ℝ) : fiberGevreyMajorant ε θ B s r 0 = r := by
  unfold fiberGevreyMajorant
  rw [strongSeq_eq]
  simp

theorem fiberGevreyMajorant_succ (ε θ B s r : ℝ) (k : ℕ) :
    fiberGevreyMajorant ε θ B s r (k + 1) =
      ε * (fiberGevreyMajorant ε θ B s r k +
        ∑ i ∈ Finset.range (k + 1), θ ^ (k - i) * fiberGevreyMajorant ε θ B s r i +
        ∑ m ∈ Finset.range (k + 1), B / s ^ m *
          ((∑ i ∈ Finset.range (k + 1),
            C (if i = 0 then 0 else fiberGevreyMajorant ε θ B s r i) * X ^ i) ^ m).coeff k) := by
  conv_lhs => unfold fiberGevreyMajorant; rw [strongSeq_eq]
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, lt_add_one, if_true]
  congr 1
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_range.mp hi, if_true]; rfl
  · refine Finset.sum_congr rfl fun m _ => ?_
    refine congrArg (fun p : ℝ[X] => B / s ^ m * (p ^ m).coeff k) ?_
    exact Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_range.mp hi, if_true]; rfl

end Hilbert16.AdditiveA
