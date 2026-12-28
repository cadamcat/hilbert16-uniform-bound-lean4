import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveRows
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedCutExtraction
/-! # Charges, shifts and logarithm choices on a refined chart

A logarithm of a clock is a finite choice between its unit part and the
nodes of its leading row. A choice of an inserted node has the coefficient
zero, so the refined sums over choices are the old ones. The shifts of the
retained choices are the old shifts extended by zero, and removing such a
shift keeps the old label at a cut.
Source: `06-additive.tex:1253–1300,1420–1430`, `04-calculus.tex:1107–1124`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

section Choices

variable {m M : ℕ} (node : Fin m ↪o Fin M)

/-- A choice of an old node is a choice of its refined image. -/
def retainChoice {e : ℕ} (γ : Fin e → Option (Fin m)) : Fin e → Option (Fin M) :=
  fun t => (γ t).map node

/-- A choice outside the retained ones selects an inserted node. -/
theorem exists_fresh_choice {e : ℕ} {γ : Fin e → Option (Fin M)}
    (outside : γ ∉ range (retainChoice node : (Fin e → Option (Fin m)) → _)) :
    ∃ t v, v ∉ range node ∧ γ t = some v := by
  by_contra! kept
  have lift (t : Fin e) : ∃ o : Option (Fin m), o.map node = γ t := by
    cases value : γ t with
    | none => exact ⟨none, rfl⟩
    | some v =>
      by_cases inside : v ∈ range node
      · obtain ⟨u, rfl⟩ := inside
        exact ⟨some u, rfl⟩
      · exact (kept t v inside value).elim
  choose γ₀ same using lift
  exact outside ⟨γ₀, funext same⟩

end Choices

variable {a m n k M N L : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {F' : FlagSignature M L} {b : Space n} {b' : Space N}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {hmodel : IsAdditiveModel model} {A : PrimitiveFlagMap model D}
  {A' : PrimitiveFlagMap model D'} {node : Fin m ↪o Fin M}

/-- The logarithm shifts of a retained choice are extended by zero. -/
theorem logChoiceShift_retain {l : Fin m} {l' : Fin M}
    (row : F'.coefficient l' = extendRow node (F.coefficient l))
    (used : ∀ u, F.coefficient l u ≠ 0 → F'.coefficient (node u) = extendRow node (F.coefficient u))
    (o : Option (Fin m)) :
    logChoiceShift F' l' (o.map node) = extendRow node (logChoiceShift F l o) := by
  cases o with
  | none => simp [logChoiceShift]
  | some u =>
    simp only [Option.map_some, logChoiceShift, row, extendRow_old]
    split_ifs with active
    · rw [used u active, map_neg]
    · rw [map_zero]

theorem logChoiceOrd_fresh {E' : FlagChartExtension D'} {l : Fin m} {l' : Fin M}
    (row : F'.coefficient l' = extendRow node (F.coefficient l)) (w' : ComplexSpace N)
    {v : Fin M} (fresh : v ∉ range node) : logChoiceOrd E' l' w' (some v) = 0 := by
  simp only [logChoiceOrd, row, extendRow_new node _ v fresh]
  simp

theorem AdditiveRows.used_row (rows : AdditiveRows hmodel A A' node) (u : Fin m)
    (used : F.coefficient (additiveOuterLeadNode hmodel A) u ≠ 0) :
    F'.coefficient (node u) = extendRow node (F.coefficient u) :=
  rows.row u (outerRow_used_dependent used)

theorem AdditiveRows.used_innerRow (rows : AdditiveRows hmodel A A' node) {r : Fin A.primaryCount}
    (u : Fin m) (used : F.coefficient (primaryLead (A.primary r)) u ≠ 0) :
    F'.coefficient (node u) = extendRow node (F.coefficient u) :=
  rows.row u (innerRow_used_dependent used)

/-- The base shift of one unit of charge is extended by zero. -/
theorem chargeBaseShift_retest (rows : AdditiveRows hmodel A A' node) :
    chargeBaseShift hmodel A' = extendRow node (chargeBaseShift hmodel A) := by
  unfold chargeBaseShift
  rcases rows.inner_cases with ⟨v, v', old, new⟩ | ⟨r, r', old, new⟩
  · simp only [old, new, rows.outer]
  · simp only [old, new, rows.outer, (rows.inner r r' old new).2, map_sub]

theorem boundedPrefactorShift_retest (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (n' : ℕ) (p : ℤ) {e : ℕ} (δ : Fin e → Option (Fin m)) :
    boundedPrefactorShift hmodel X A' n' p (retainChoice node δ) =
      extendRow node (boundedPrefactorShift hmodel X A n' p δ) := by
  unfold boundedPrefactorShift
  simp only [map_add, map_sub, map_smul, map_sum, chargeBaseShift_retest rows, rows.outerRow,
    retainChoice, logChoiceShift_retain rows.outerRow rows.used_row]

theorem largePrefactorShift_retest (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (old : A.clockExpression 0 = .primary r) (new : A'.clockExpression 0 = .primary r') (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) :
    largePrefactorShift hmodel X A' r' n' π (retainChoice node γ) (retainChoice node δ) =
      extendRow node (largePrefactorShift hmodel X A r n' π γ δ) := by
  unfold largePrefactorShift
  simp only [map_add, map_sub, map_smul, map_sum, chargeBaseShift_retest rows, rows.outerRow,
    rows.innerRow old new, retainChoice, logChoiceShift_retain rows.outerRow rows.used_row,
    logChoiceShift_retain (rows.innerRow old new) rows.used_innerRow]

section Ordinary

variable {w : ComplexSpace n} {w' : ComplexSpace N}

theorem boundedPrefactorOrd_fresh (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (n' : ℕ) (p : ℤ) {e : ℕ} (δ : Fin e → Option (Fin M))
    (fresh : ∃ t v, v ∉ range node ∧ δ t = some v) (w' : ComplexSpace N) :
    boundedPrefactorOrd hmodel X A' n' p δ w' = 0 := by
  obtain ⟨t, v, outside, value⟩ := fresh
  unfold boundedPrefactorOrd
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t) ?_)
  rw [value]
  exact logChoiceOrd_fresh rows.outerRow w' outside

theorem largePrefactorOrd_fresh_inner (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (old : A.clockExpression 0 = .primary r) (new : A'.clockExpression 0 = .primary r') (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin M)) (δ : Fin π.2.2.2 → Option (Fin M))
    (fresh : ∃ t v, v ∉ range node ∧ γ t = some v) (w' : ComplexSpace N) :
    largePrefactorOrd hmodel X A' r' n' π γ δ w' = 0 := by
  obtain ⟨t, v, outside, value⟩ := fresh
  unfold largePrefactorOrd
  refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t) ?_)) _
  rw [value]
  exact logChoiceOrd_fresh (rows.innerRow old new) w' outside

theorem largePrefactorOrd_fresh_outer (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) {r' : Fin A'.primaryCount} (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin M)) (δ : Fin π.2.2.2 → Option (Fin M))
    (fresh : ∃ t v, v ∉ range node ∧ δ t = some v) (w' : ComplexSpace N) :
    largePrefactorOrd hmodel X A' r' n' π γ δ w' = 0 := by
  obtain ⟨t, v, outside, value⟩ := fresh
  unfold largePrefactorOrd
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t) ?_)
  rw [value]
  exact logChoiceOrd_fresh rows.outerRow w' outside

end Ordinary

/-- The charge of a refined prefix is the charge of the old label at its cut. -/
theorem additiveCharge_retest (rows : AdditiveRows hmodel A A' node) {J : ℕ}
    {β : Space J} {α : PacketLabel m} (continued : CutContinuation node J β α) :
    additiveCharge hmodel A' β = additiveCharge hmodel A α.2 := by
  let i := additiveOuterLeadNode hmodel A
  have cut : (additiveOuterLeadNode hmodel A').val < J ↔ i.val < α.1.val := by
    rw [rows.lead]
    exact (continued.1 i).symm
  unfold additiveCharge
  by_cases before : i.val < α.1.val
  · rw [dite_eq_left (cut.mpr before), dite_eq_left before, rows.coefficient]
    have below : (node i).val < J := (continued.1 i).mp before
    have value : β ⟨(additiveOuterLeadNode hmodel A').val, cut.mpr before⟩ = α.2 ⟨i.val, before⟩ := by
      rw [continued.2 ⟨i.val, before⟩ below]
      apply congrArg β
      apply Fin.ext
      change (additiveOuterLeadNode hmodel A').val = (node i).val
      rw [rows.lead]
    rw [value]
  · rw [dite_eq_right (cut.not.mpr before), dite_eq_right before]

#print axioms largePrefactorShift_retest
#print axioms additiveCharge_retest
end Hilbert16.AdditiveA
