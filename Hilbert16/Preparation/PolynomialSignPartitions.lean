import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Hilbert16.Preparation.Cells
import Hilbert16.Preparation.DefinableRootPartitions
import Hilbert16.Preparation.Statements
/-!
# Constant-sign partitions for polynomial families

A continuous function on a preconnected set is of constant sign if it is
everywhere zero or nowhere zero. A root-compatible analytic partition
therefore gives constant signs when its root window contains all real roots.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology BigOperators

/-- A continuous function on a preconnected set has constant sign if it is identically zero
or never zero there. -/
theorem hasConstantSign_of_isPreconnected {α : Type} [TopologicalSpace α]
    {S : Set α} {f : α → ℝ} (hS : IsPreconnected S) (hf : ContinuousOn f S)
    (hzero : (∀ x ∈ S, f x = 0) ∨ ∀ x ∈ S, f x ≠ 0) :
    HasConstantSign f S := by
  classical
  rcases hzero with hzero | hne
  · exact Or.inr (Or.inl hzero)
  by_cases hneg : ∃ a ∈ S, f a < 0
  · left
    obtain ⟨a, ha, hfa⟩ := hneg
    intro b hb
    by_contra hfb
    have hfb' : 0 ≤ f b := le_of_not_gt hfb
    obtain ⟨x, hx, hfx⟩ := hS.intermediate_value ha hb hf ⟨hfa.le, hfb'⟩
    exact hne x hx hfx
  · right
    right
    intro b hb
    have hfb : ¬ f b < 0 := fun h => hneg ⟨b, hb, h⟩
    exact lt_of_le_of_ne (le_of_not_gt hfb) (hne b hb).symm

/-- Finite-degree polynomial evaluation is continuous when its coefficients are continuous
on the parameter domain. -/
theorem continuousOn_polynomialFamily_eval_fin {n d : ℕ}
    {P : Space n → Polynomial ℝ} {B : Set (Space n)}
    (hcoeff : ∀ k : Fin (d + 1), ContinuousOn (fun x => (P x).coeff k.val) B)
    (hdeg : ∀ x ∈ B, (P x).natDegree ≤ d) :
    ContinuousOn (fun z : Space (n + 1) => (P (Fin.init z)).eval (z (Fin.last n)))
      {z : Space (n + 1) | Fin.init z ∈ B} := by
  have hinit : Continuous (fun z : Space (n + 1) => (Fin.init z : Space n)) :=
    continuous_pi fun i => continuous_apply i.castSucc
  have ht : Continuous (fun z : Space (n + 1) => z (Fin.last n)) :=
    continuous_apply (Fin.last n)
  have hc (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :
      ContinuousOn (fun z : Space (n + 1) => (P (Fin.init z)).coeff k)
        {z : Space (n + 1) | Fin.init z ∈ B} :=
    (hcoeff ⟨k, Finset.mem_range.mp hk⟩).comp hinit.continuousOn (fun _ hz => hz)
  have hsum : ContinuousOn (fun z : Space (n + 1) =>
      ∑ k ∈ Finset.range (d + 1), (P (Fin.init z)).coeff k * z (Fin.last n) ^ k)
        {z : Space (n + 1) | Fin.init z ∈ B} :=
    continuousOn_finsetSum (Finset.range (d + 1))
      (fun k hk => (hc k hk).mul (ht.continuousOn.pow k))
  apply hsum.congr
  intro z hz
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg _ hz)) (z (Fin.last n))

/-- A polynomial family whose simple real roots lie in one compact definable window admits
a degree-bounded analytic partition of its cylinder with constant polynomial signs. -/
theorem IsAnalyticCell.exists_polynomial_sign_partition {n d : ℕ}
    {P : Space n → Polynomial ℝ} {B : Set (Space n)} {K : Set ℝ}
    (hB : IsAnalyticCell B)
    (hcoeffdef : ∀ k : Fin (d + 1),
      GloballySubanalyticOn B (fun x => (P x).coeff k.val))
    (hcoeff : ∀ k, AnalyticOnNhd ℝ (fun x => (P x).coeff k) B)
    (hdeg : ∀ a ∈ B, ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : ∀ a ∈ B, P a ≠ 0) (hK : IsCompact K)
    (hKdef : GloballySubanalytic {u : Space 1 | u 0 ∈ K})
    (hsimple : ∀ a ∈ B, ∀ b ∈ K,
      (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ a ∈ B, ∀ b ∈ K,
      (P a).eval b = 0 → b ∈ interior K)
    (hcontained : ∀ a ∈ B, ∀ b : ℝ, (P a).eval b = 0 → b ∈ K) :
    ∃ D : AnalyticCellPartition {z : Space (n + 1) | Fin.init z ∈ B},
      D.count ≤ 2 * d + 1 ∧ ∀ k, HasConstantSign
        (fun z => (P (Fin.init z)).eval (z (Fin.last n))) (D.cell k) := by
  obtain ⟨D, hcount, hcompatible⟩ := hB.exists_polynomial_cylinder_partition
    hcoeffdef hcoeff hdeg hne hK hKdef hsimple hinterior
  have hcontinuous := continuousOn_polynomialFamily_eval_fin
    (fun k : Fin (d + 1) => (hcoeff k.val).continuousOn)
    (fun a ha => (hdeg a ha).self_of_nhds)
  refine ⟨D, hcount, ?_⟩
  intro k
  have hsub : D.cell k ⊆ {z : Space (n + 1) | Fin.init z ∈ B} :=
    fun z hz => (D.cover z).mpr ⟨k, hz⟩
  apply hasConstantSign_of_isPreconnected (D.analyticCell k).isPreconnected
    (hcontinuous.mono hsub)
  rcases hcompatible k with hzero | hdisj
  · exact Or.inl (fun z hz => (hzero hz).2.2)
  · right
    intro z hz heq
    have hb : Fin.init z ∈ B := hsub hz
    exact Set.disjoint_left.mp hdisj hz ⟨hb, hcontained _ hb _ heq, heq⟩

end Hilbert16.Preparation
