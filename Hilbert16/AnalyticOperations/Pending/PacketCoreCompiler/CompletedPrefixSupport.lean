import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
/-! # Finite raw Taylor fibers retaining preceding zero paths -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Strict-positive letters in the original trees with zero paths retained.
The input cores, raw functions and data are not changed. -/
def completedPositivePrefixSupport (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) : Set (Retest.FlagExponent d.val) :=
  {ν | 0 < ν ∧ ∃ i, reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign
    (Nat.le_of_lt_succ d.isLt) (exponentCoordinates d.val ν)}

/-- Completion preserves successive fixed-prefix left finiteness. -/
theorem completedPositivePrefixSupport_prefix (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) : Retest.PrefixLeftFinite (completedPositivePrefixSupport A sign d) := by
  have h := Retest.PrefixLeftFinite.biUnion (s := (Set.univ : Set (Fin s)))
    Set.finite_univ (fun i _ => reachableRawPrefix_prefix (zeroCompletedTree (A.core i).tree)
      sign (Nat.le_of_lt_succ d.isLt))
  apply h.mono
  rintro ν ⟨_, i, hi⟩
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨mem_univ i, hi⟩⟩

/-- Every original raw letter remains available. -/
theorem rawPositivePrefixSupport_subset_completed (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) : rawPositivePrefixSupport A sign d ⊆
      completedPositivePrefixSupport A sign d := by
  rintro ν ⟨hp, i, hi⟩
  exact ⟨hp, i, zeroCompletedTree_reachable (A.core i).tree sign _ hi⟩

/-- The exact finite ordered word fiber of the completed alphabet. -/
def completedPrefixCoefficientWords (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) : Finset (List (Retest.FlagExponent d.val)) :=
  (Retest.finite_coefficientWords (completedPositivePrefixSupport_prefix A sign d).isPWO
    (fun _ h => h.1) (exponentOfCoordinates d.val μ)).toFinset

theorem mem_completedPrefixCoefficientWords (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (word : List (Retest.FlagExponent d.val)) :
    word ∈ completedPrefixCoefficientWords A sign d μ ↔
      (∀ ν ∈ word, ν ∈ completedPositivePrefixSupport A sign d) ∧
        word.sum = exponentOfCoordinates d.val μ := by
  classical
  exact Set.Finite.mem_toFinset _

/-- Completion enlarges the original finite word fiber. -/
theorem rawPrefixCoefficientWords_subset_completed (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) :
    rawPrefixCoefficientWords A sign d μ ⊆ completedPrefixCoefficientWords A sign d μ := by
  intro word hw
  obtain ⟨hword, hsum⟩ := (mem_rawPrefixCoefficientWords A sign d μ word).mp hw
  exact (mem_completedPrefixCoefficientWords A sign d μ word).mpr
    ⟨fun ν hν => rawPositivePrefixSupport_subset_completed A sign d (hword ν hν), hsum⟩

/-- A coloring still records its own input's completed path. -/
def completedPrefixColorings (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (word : List (Retest.FlagExponent d.val)) :
    Finset (Fin word.length → Fin s) := by
  classical
  exact Finset.univ.filter fun color => ∀ q,
    reachableRawPrefix (zeroCompletedTree (A.core (color q)).tree) sign
      (Nat.le_of_lt_succ d.isLt) (exponentCoordinates d.val (word.get q))

abbrev CompletedPrefixTaylorIndex (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) :=
  Σ word : ↥(completedPrefixCoefficientWords A sign d μ),
    ↥(completedPrefixColorings A sign d word.val)

/-- Every factor retains its own original input identity. -/
theorem completedPrefixTaylorIndex_reachable (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (p : CompletedPrefixTaylorIndex A sign d μ)
    (q : Fin p.1.val.length) :
    reachableRawPrefix (zeroCompletedTree (A.core (p.2.val q)).tree) sign
      (Nat.le_of_lt_succ d.isLt) (exponentCoordinates d.val (p.1.val.get q)) := by
  classical
  exact (Finset.mem_filter.mp p.2.property).2 q

/-- Every completed Taylor index sums positive letters in the completed
alphabet, hence belongs to its additive closure. -/
theorem completedPrefixTaylorIndex_mem_closure (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (p : CompletedPrefixTaylorIndex A sign d μ) :
    exponentOfCoordinates d.val μ ∈
      AddSubmonoid.closure (completedPositivePrefixSupport A sign d) := by
  have hp := (mem_completedPrefixCoefficientWords A sign d μ p.1.val).mp p.1.property
  rw [← hp.2]
  exact (AddSubmonoid.closure (completedPositivePrefixSupport A sign d)).list_sum_mem
    (fun ν hν => AddSubmonoid.subset_closure (hp.1 ν hν))

end Hilbert16.AnalyticOperations
