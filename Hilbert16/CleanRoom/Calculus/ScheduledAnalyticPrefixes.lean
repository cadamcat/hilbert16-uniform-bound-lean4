import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticExponents
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFiberTerms
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.ScheduledEntryGuard
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # Prefixes of the factors of an analytic coefficient

Project a completed Taylor word one band at a time. After deleting
the zero projections its letters form a word at the preceding
prefix. Consequently every input label at an earlier depth is
already among the finitely many labels of the output prefix there.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:245–306,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations
open Hilbert16.PacketCalculus.SourceAlgebra Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {sign : Bool}

set_option maxHeartbeats 950000 in
theorem sourcePrefixes_init {j : Fin m} {μ β : Space (j.val + 1)}
    (letter : β ∈ sourcePrefixes A sign j.succ μ) :
    Fin.init β ∈ sourcePrefixes A sign j.castSucc (Fin.init μ) := by
  classical
  have split : Fin.snoc (Fin.init μ) (μ (Fin.last j.val)) = μ := Fin.snoc_init_self _
  unfold sourcePrefixes at letter
  rcases Finset.mem_insert.mp letter with rfl | other
  · exact zero_mem_sourcePrefixes A sign j.castSucc _
  obtain ⟨w, hw, used⟩ := Finset.mem_biUnion.mp other
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp used
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hν)
  have coordinates : Fin.init (exponentCoordinates (j.val + 1) (w.get r)) =
      exponentCoordinates j.val (prefixProjection j.val (w.get r)) :=
    (exponentCoordinates_ofCoordinates _ _).symm
  change Fin.init (exponentCoordinates (j.val + 1) (w.get r)) ∈ _
  rw [coordinates]
  by_cases zero : prefixProjection j.val (w.get r) = 0
  · rw [zero, exponentCoordinates_zero_eq]
    exact zero_mem_sourcePrefixes _ _ _ _
  have parent : w ∈ completedPrefixCoefficientWords A sign j.succ
      (Fin.snoc (Fin.init μ) (μ (Fin.last j.val))) := split.symm ▸ hw
  have support := ((mem_completedPrefixCoefficientWords A sign _ _ w).mp parent).1
  let p : CompletedPrefixTaylorIndex A sign j.succ (Fin.snoc (Fin.init μ) (μ (Fin.last j.val))) :=
    ⟨⟨w, parent⟩, ⟨fun i => Classical.choose (support _ (List.get_mem _ i)).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Classical.choose_spec (support _ (List.get_mem _ i)).2⟩⟩⟩
  exact parentLetters_mem_sourcePrefixes (childWordLetter_parent (j := j) p r zero)

set_option maxHeartbeats 950000 in
theorem sourcePrefixes_take {d r : ℕ} (le : r ≤ d) (depth : d < m + 1)
    {μ β : Space d} (letter : β ∈ sourcePrefixes A sign ⟨d, depth⟩ μ) :
    (fun i : Fin r => β ⟨i.val, i.isLt.trans_le le⟩) ∈
      sourcePrefixes A sign ⟨r, le.trans_lt depth⟩ (fun i => μ ⟨i.val, i.isLt.trans_le le⟩) := by
  induction le with
  | refl => exact letter
  | @step d le ih =>
    let j : Fin m := ⟨d, Nat.lt_of_succ_lt_succ depth⟩
    have prior : Fin.init β ∈ sourcePrefixes A sign j.castSucc (Fin.init μ) :=
      sourcePrefixes_init (j := j) (μ := μ) (β := β) letter
    exact ih (Nat.lt_of_succ_lt depth) (μ := Fin.init μ) (β := Fin.init β) prior

theorem sourcePrefixes_atDepth {d : Fin (m + 1)} {μ β : Space d.val}
    (letter : β ∈ sourcePrefixes A sign d μ) {r : ℕ} (le : r ≤ d.val) :
    (labelAtDepth (m := m) ⟨d, β⟩ r le).2 ∈
      sourcePrefixes A sign (labelAtDepth ⟨d, μ⟩ r le).1 (labelAtDepth ⟨d, μ⟩ r le).2 :=
  sourcePrefixes_take le d.isLt letter

theorem sourcePrefixes_zero {d : Fin (m + 1)} {μ β : Space d.val}
    (letter : β ∈ sourcePrefixes A sign d μ) (zero : μ = 0) : β = 0 := by
  classical
  unfold sourcePrefixes at letter
  rw [zero, completedPrefixCoefficientWords_zero A sign d 0 (exponentOfCoordinates_zero _)] at letter
  simpa using letter

theorem sourceLabels_of_letter {R : PacketRequest m n k b} {μ : PacketLabel m} {β : Space μ.1.val}
    (label : (sign, μ) ∈ R.labels) (letter : β ∈ sourcePrefixes A sign μ.1 μ.2) :
    (sign, (⟨μ.1, β⟩ : PacketLabel m)) ∈ sourceLabels A R := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_, label, Finset.mem_image.mpr ⟨_, letter, rfl⟩⟩

theorem sourceLabels_atDepth {R : PacketRequest m n k b} {d : Fin (m + 1)} {μ β : Space d.val}
    (letter : β ∈ sourcePrefixes A sign d μ) {r : ℕ} (le : r ≤ d.val)
    (label : (sign, labelAtDepth ⟨d, μ⟩ r le) ∈ R.labels) :
    (sign, labelAtDepth ⟨d, β⟩ r le) ∈ sourceLabels A R :=
  sourceLabels_of_letter label (sourcePrefixes_atDepth letter le)

#print axioms sourcePrefixes_zero
#print axioms sourceLabels_atDepth
#print axioms sourcePrefixes_init
#print axioms sourcePrefixes_take
#print axioms sourcePrefixes_atDepth

end Hilbert16.CleanRoom.PositiveAnalytic
