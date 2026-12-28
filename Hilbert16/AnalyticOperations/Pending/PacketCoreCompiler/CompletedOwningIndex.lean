import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorFibers
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawOwningWords
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # Every original positive child in the completed Taylor fibers -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus ArgumentTaylor Set
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {sign : Bool} {j : Fin m}
  {a budget : ℝ} {N : ℕ}

/-- Read the original owning scalar of a completed raw letter. -/
def completedOwningScalar
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (q : Fin p.1.val.length) : ℝ :=
  exponentCoordinates (j.val + 1) (p.1.val.get q) (Fin.last j.val)

/-- Every completed letter at an owning zero prefix comes from its own
input's original positive child set. No earlier-path hypothesis remains. -/
theorem completedOwningScalar_spec
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (q : Fin p.1.val.length) :
    0 < completedOwningScalar p q ∧ completedOwningScalar p q ≤ a ∧
      p.1.val.get q = owningExponent j.val (completedOwningScalar p q) ∧
      completedOwningScalar p q ∈ (A.core (p.2.val q)).tree.children sign j 0 := by
  have hword := (mem_completedPrefixCoefficientWords A sign
    ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) p.1.val).mp p.1.property
  have hsum : p.1.val.sum = owningExponent j.val a :=
    hword.2.trans (owningExponent_eq j.val a).symm
  obtain ⟨t, ht, hta, heq⟩ := positive_word_owning_letters p.1.val
    (fun ν hν => (hword.1 ν hν).1) hsum (p.1.val.get q) (List.get_mem _ _)
  have hscalar : completedOwningScalar p q = t := by
    simp only [completedOwningScalar, heq, owningExponent_coordinates, Fin.snoc_last]
  have hreach := completedPrefixTaylorIndex_reachable A sign
    ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) p q
  rw [heq, owningExponent_coordinates] at hreach
  have hchild := (zeroCompletedTree_owning_reachable_iff
    (A.core (p.2.val q)).tree sign j t).mp hreach
  rw [hscalar]
  refine ⟨ht, hta, heq, ?_⟩
  exact hchild.resolve_right (ne_of_gt ht)

/-- Every original strictly positive child has a completed owning path,
even if its original preceding zero path is unreachable. -/
theorem positive_child_completed_reachable (i : Fin s) (v : ℝ)
    (hv : 0 < v) (hchild : v ∈ (A.core i).tree.children sign j 0) :
    0 < owningExponent j.val v ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
        (by omega : j.val + 1 ≤ m) (exponentCoordinates (j.val + 1) (owningExponent j.val v)) := by
  refine ⟨(owningExponent_pos_iff _ _).mpr hv, ?_⟩
  rw [owningExponent_coordinates]
  exact (zeroCompletedTree_owning_reachable_iff (A.core i).tree sign j v).mpr (Or.inl hchild)

/-- A finite word in ALL original positive children gives a completed
raw Taylor index with exactly the original ordered colors and scalars. -/
def finiteToCompletedOwningTaylorIndex
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget)
    (u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N)
    (hu : finiteTaylorExponent u = a) :
    CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) := by
  classical
  let vals := fun q => (u.2.2 q).val
  let word := List.ofFn (fun q => owningExponent j.val (vals q))
  have hlen : word.length = u.1.val := List.length_ofFn
  let color : Fin word.length → Fin s := fun q => u.2.1 (Fin.cast hlen q)
  have hvals : ∀ q : Fin u.1.val, 0 < owningExponent j.val (vals q) ∧
      reachableRawPrefix (zeroCompletedTree (A.core (u.2.1 q)).tree) sign
        (by omega : j.val + 1 ≤ m) (Fin.snoc 0 (vals q)) := by
    intro q
    have hmem := Finset.mem_filter.mp (u.2.2 q).property
    have hchild := ((trunc (u.2.1 q)).exact_terms (vals q)).mp hmem.1
    have h := positive_child_completed_reachable (A := A) (sign := sign) (j := j)
      (u.2.1 q) (vals q) hmem.2 hchild.1
    simpa only [owningExponent_coordinates] using h
  have hword : word ∈ completedPrefixCoefficientWords A sign
      ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) := by
    apply (mem_completedPrefixCoefficientWords A sign
      ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) word).mpr
    constructor
    · intro ν hν
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hν
      refine ⟨(hvals q).1, u.2.1 q, ?_⟩
      rw [owningExponent_coordinates]
      exact (hvals q).2
    · change (List.ofFn (fun q => owningExponent j.val (vals q))).sum = _
      rw [List.sum_ofFn, ← map_sum]
      have hsum : ∑ q, vals q = a := hu
      rw [hsum, owningExponent_eq]
  refine ⟨⟨word, hword⟩, ⟨color, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
  intro q
  have hget : word.get q = owningExponent j.val (vals (Fin.cast hlen q)) :=
    List.get_ofFn _ _
  change reachableRawPrefix (zeroCompletedTree (A.core (color q)).tree) sign _
    (exponentCoordinates (j.val + 1) (word.get q))
  rw [hget, owningExponent_coordinates]
  exact (hvals (Fin.cast hlen q)).2

/-- Original scalar letters retain their slot order. -/
theorem finiteToCompletedOwningTaylorIndex_word
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget)
    (u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N)
    (hu : finiteTaylorExponent u = a) :
    (finiteToCompletedOwningTaylorIndex trunc u hu).1.val =
      List.ofFn (fun q => owningExponent j.val (u.2.2 q).val) := rfl

theorem finiteToCompletedOwningTaylorIndex_length
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget)
    (u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N)
    (hu : finiteTaylorExponent u = a) :
    (finiteToCompletedOwningTaylorIndex trunc u hu).1.val.length = u.1.val := List.length_ofFn

theorem finiteToCompletedOwningTaylorIndex_color
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget)
    (u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N)
    (hu : finiteTaylorExponent u = a)
    (q : Fin (finiteToCompletedOwningTaylorIndex trunc u hu).1.val.length) :
    (finiteToCompletedOwningTaylorIndex trunc u hu).2.val q =
      u.2.1 (Fin.cast (finiteToCompletedOwningTaylorIndex_length trunc u hu) q) := rfl

/-- Ordered owning scalars reconstruct the entire completed word. -/
theorem completedOwningScalar_word
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a)) :
    List.ofFn (fun q => owningExponent j.val (completedOwningScalar p q)) = p.1.val := by
  have hfun : (fun q => owningExponent j.val (completedOwningScalar p q)) =
      fun q => p.1.val.get q := by
    funext q
    exact (completedOwningScalar_spec p q).2.2.1.symm
  rw [hfun, List.ofFn_get]

/-- The completed word has exactly its selected total owning exponent. -/
theorem completedOwningScalar_sum
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a)) :
    ∑ q, completedOwningScalar p q = a := by
  have hword := (mem_completedPrefixCoefficientWords A sign
    ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) p.1.val).mp p.1.property
  have heq : owningExponent j.val (∑ q, completedOwningScalar p q) =
      owningExponent j.val a := by
    rw [map_sum, ← List.sum_ofFn, completedOwningScalar_word]
    exact hword.2.trans (owningExponent_eq j.val a).symm
  exact le_antisymm ((owningExponent_le_iff _ _ _).mp heq.le)
    ((owningExponent_le_iff _ _ _).mp heq.ge)

/-- Recovering a finite scalar slot from the completed word preserves its
original value, including repetitions in different ordered slots. -/
theorem finiteToCompletedOwningTaylorIndex_scalar
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget)
    (u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N)
    (hu : finiteTaylorExponent u = a)
    (q : Fin (finiteToCompletedOwningTaylorIndex trunc u hu).1.val.length) :
    completedOwningScalar (finiteToCompletedOwningTaylorIndex trunc u hu) q =
      (u.2.2 (Fin.cast (finiteToCompletedOwningTaylorIndex_length trunc u hu) q)).val := by
  change exponentCoordinates (j.val + 1)
    ((List.ofFn (fun q => owningExponent j.val (u.2.2 q).val)).get q) (Fin.last j.val) = _
  have hget := List.get_ofFn (fun q => owningExponent j.val (u.2.2 q).val) q
  have hcoord := congrArg (fun ν : Retest.FlagExponent (j.val + 1) =>
    exponentCoordinates (j.val + 1) ν (Fin.last j.val)) hget
  simp only [owningExponent_coordinates, Fin.snoc_last] at hcoord
  convert hcoord using 1 <;> congr 2 <;> apply Fin.ext <;> rfl

end Hilbert16.AnalyticOperations
