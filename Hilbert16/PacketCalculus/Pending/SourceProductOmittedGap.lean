import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceProductExpansions
/-! # The unit exponent gap of an omitted actual product child -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:245–268,280–304.
Both factor terms are original children by exact_terms. u.property gives the
reachable parent pair and its prefix sum via rawProductFiberFinset. Insert
this pair and the two children into rawProductChildren's sum-set union.
Since the sum is absent from the canonical product truncation, exact_terms
forces it above cutoff=max0M+1, which is at least M+1. No coefficient is tested.
-/
/-- Every omitted pair of actual factor source children has a full unit gap
above the original product budget, including zero-coefficient branches.
Source: 04-calculus.tex:245–268,280–304. -/
theorem rawProduct_omitted_source_gap
    (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ)
    (u : RawProductIndex A B sign j.castSucc α)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation A.tree sign j u.val.1
      (sourceFactorBudget B.tree sign j u.val.2 M)).terms)
    (c : ℝ) (hc : c ∈ (sourcePrefixTruncation B.tree sign j u.val.2
      (sourceFactorBudget A.tree sign j u.val.1 M)).terms)
    (hnot : a + c ∉ (sourcePrefixTruncation (rawProductTree A.tree B.tree)
      sign j α M).terms) :
    M + 1 ≤ a + c := by
  classical
  have haChildren : a ∈ A.tree.children sign j u.val.1 :=
    ((sourcePrefixTruncation A.tree sign j u.val.1
      (sourceFactorBudget B.tree sign j u.val.2 M)).exact_terms a).mp ha |>.1
  have hcChildren : c ∈ B.tree.children sign j u.val.2 :=
    ((sourcePrefixTruncation B.tree sign j u.val.2
      (sourceFactorBudget A.tree sign j u.val.1 M)).exact_terms c).mp hc |>.1
  have hu : reachableRawPrefix A.tree sign (Nat.le_of_lt j.isLt) u.val.1 ∧
      reachableRawPrefix B.tree sign (Nat.le_of_lt j.isLt) u.val.2 ∧
      u.val.1 + u.val.2 = α := by
    simpa only [rawProductFiberFinset, Set.Finite.mem_toFinset,
      rawPrefixProductFiber, Set.mem_ofPred_eq] using u.property
  have hsumChildren : a + c ∈ rawProductChildren A.tree B.tree sign j α := by
    apply Set.mem_iUnion₂.mpr
    refine ⟨u.val, hu, ?_⟩
    exact ⟨a, haChildren, c, hcChildren, rfl⟩
  have hcut : (sourcePrefixTruncation (rawProductTree A.tree B.tree)
      sign j α M).cutoff ≤ a + c := by
    apply le_of_not_gt
    intro hlt
    apply hnot
    exact ((sourcePrefixTruncation (rawProductTree A.tree B.tree)
      sign j α M).exact_terms (a + c)).mpr ⟨hsumChildren, hlt⟩
  change max 0 M + 1 ≤ a + c at hcut
  have hM : M ≤ max 0 M := le_max_right 0 M
  linarith

end Hilbert16.PacketCalculus.SourceAlgebra
