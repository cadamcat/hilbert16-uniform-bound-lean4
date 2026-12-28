import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Finite owning truncations retaining every completed Taylor letter -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus ArgumentTaylor Set
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {sign : Bool} {j : Fin m}
  {a budget : ℝ}

/-- Every completed factor occurs in any actual input truncation
deeper than the output exponent; no global raw support bound is used. -/
theorem completedOwningScalar_mem_truncation
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (q : Fin p.1.val.length) :
    completedOwningScalar p q ∈ (trunc (p.2.val q)).terms.filter (0 < ·) := by
  have hp := completedOwningScalar_spec p q
  apply Finset.mem_filter.mpr
  refine ⟨?_, hp.1⟩
  apply ((trunc (p.2.val q)).exact_terms _).mpr
  exact ⟨hp.2.2.2,
    lt_of_le_of_lt (hp.2.1.trans ha) (trunc (p.2.val q)).deeper⟩

/-- A fixed positive child gap bounds the degree of the completed
fiber before coefficient values or controlled families are chosen. -/
theorem completedOwning_degree_lt
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    {N : ℕ} {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c)
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a)) :
    p.1.val.length < N := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun q _ => hgap (p.2.val q) (completedOwningScalar p q)
      (completedOwningScalar_mem_truncation trunc ha p q))
  have hdegree : (p.1.val.length : ℝ) * c ≤ a := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, completedOwningScalar_sum p] using hsum
  by_contra hn
  have hN : (N : ℝ) ≤ p.1.val.length := by exact_mod_cast Nat.le_of_not_gt hn
  nlinarith

/-- Every completed index gives an actual finite colored child index,
retaining its original degree, color order and each original scalar letter. -/
def completedToFiniteOwningTaylorIndex
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    {N : ℕ} {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c)
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a)) :
    FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N :=
  ⟨⟨p.1.val.length, completedOwning_degree_lt trunc ha hc hgap hcutoff p⟩, p.2.val,
    fun q => ⟨completedOwningScalar p q, completedOwningScalar_mem_truncation trunc ha p q⟩⟩

/-- The map lands in the exact original owning-exponent fiber. -/
theorem completedToFiniteOwningTaylorIndex_exponent
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    {N : ℕ} {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c)
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a)) :
    finiteTaylorExponent (completedToFiniteOwningTaylorIndex trunc ha hc hgap hcutoff p) = a :=
  completedOwningScalar_sum p

/-- The original factorial normalization, ordered derivative and colored
product survive the map without any coefficient or representative change. -/
theorem completedToFiniteOwningTaylorIndex_coefficient
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    {N : ℕ} {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c)
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (f : ComplexSpace s → ℂ) (y : ComplexSpace s) (value : Fin s → ℝ → ℂ) :
    finiteTaylorCoefficient f y value (completedToFiniteOwningTaylorIndex trunc ha hc hgap hcutoff p) =
      (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) f y *
        ∏ q, value (p.2.val q) (completedOwningScalar p q) := rfl

end Hilbert16.AnalyticOperations
