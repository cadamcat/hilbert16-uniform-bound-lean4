import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.Blueprint.Controls
/-! # Owning-exponent fibers of the actual finite Taylor polynomial -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint
open scoped BigOperators

variable {s : ℕ}

/-- The actual finite set of total exponents of retained colored words. -/
def finiteTaylorExponents (children : Fin s → Finset ℝ) (N : ℕ) : Finset ℝ := by
  classical
  exact Finset.univ.image (finiteTaylorExponent (children := children) (N := N))

/-- Every ordered coloring with the same total exponent contributes its
own exact normalized coefficient to that exponent's finite fiber. -/
def finiteTaylorFiberCoefficient (children : Fin s → Finset ℝ) (N : ℕ)
    (f : ComplexSpace s → ℂ) (y : ComplexSpace s) (value : Fin s → ℝ → ℂ) (a : ℝ) : ℂ := by
  classical
  exact ∑ u : FiniteTaylorIndex children N with finiteTaylorExponent u = a,
    finiteTaylorCoefficient f y value u

/-- Grouping by the actual sum of owning exponents preserves all ordered
colored multiplicities and the original exponential weight. -/
theorem polynomial_weighted_children_grouped (children : Fin s → Finset ℝ) (N : ℕ)
    (f : ComplexSpace s → ℂ) (y : ComplexSpace s) (value : Fin s → ℝ → ℂ) (Z : ℂ) :
    polynomial N f y (fun i => ∑ a : ↥(children i),
      Complex.exp (-(a.val : ℂ) * Z) * value i a.val) =
      ∑ a ∈ finiteTaylorExponents children N,
        Complex.exp (-(a : ℂ) * Z) * finiteTaylorFiberCoefficient children N f y value a := by
  classical
  rw [polynomial_weighted_children]
  have hmap : ∀ u ∈ (Finset.univ : Finset (FiniteTaylorIndex children N)),
      finiteTaylorExponent u ∈ finiteTaylorExponents children N := fun u _ =>
    Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap
    (fun u => Complex.exp (-(finiteTaylorExponent u : ℂ) * Z) *
      finiteTaylorCoefficient f y value u)]
  apply Finset.sum_congr rfl
  intro a _
  unfold finiteTaylorFiberCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [(Finset.mem_filter.mp hu).2]

/-- A lower bound on every retained input child gives the exact linear
degree lower bound for the total exponent, including the empty word. -/
theorem finiteTaylorExponent_ge {children : Fin s → Finset ℝ} {N : ℕ}
    (c : ℝ) (hgap : ∀ i a, a ∈ children i → c ≤ a)
    (u : FiniteTaylorIndex children N) :
    (u.1.val : ℝ) * c ≤ finiteTaylorExponent u := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun q _ => hgap (u.2.1 q) (u.2.2 q).val (u.2.2 q).property)
  simpa [finiteTaylorExponent] using h

/-- A fixed support gap bounds the degree of every word in a fixed
owning-exponent window before evaluating any coefficient or choosing a family. -/
theorem finiteTaylorIndex_degree_lt {children : Fin s → Finset ℝ} {N cutoff : ℕ}
    {c budget : ℝ} (hc : 0 < c) (hgap : ∀ i a, a ∈ children i → c ≤ a)
    (hbudget : budget < (cutoff : ℝ) * c) (u : FiniteTaylorIndex children N)
    (hu : finiteTaylorExponent u ≤ budget) : u.1.val < cutoff := by
  have h := finiteTaylorExponent_ge c hgap u
  by_contra hnot
  have hge : (cutoff : ℝ) ≤ (u.1.val : ℝ) := by exact_mod_cast (Nat.le_of_not_gt hnot)
  nlinarith

end Hilbert16.AnalyticOperations.ArgumentTaylor
