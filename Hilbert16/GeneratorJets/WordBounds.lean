import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.GeneratorJets.CoreDefs
import Hilbert16.GeneratorJets.SplitStatements
import Hilbert16.MatchingSystems.TerminalCalculus
/-!
# Primitive-order and call bounds for iterated symbolic derivatives.

Symbolic partial differentiation (`MatchingSystems` `partialDeriv`) raises
the primitive word order by at most one per coordinate and never introduces
new primitive calls. Hence jets of order `≤ demandOrder` of the fixed
terminal equations stay inside the finite `wordsThrough` demand covered by
the corner rewritings.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint

variable {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}

namespace TerminalOrder

open Hilbert16.MatchingSystems
open Hilbert16.MatchingSystems.TerminalExpression

private def maxOrder : Blueprint.TerminalExpression P → ℕ → ℕ :=
  fun e n => max (Blueprint.TerminalExpression.primitiveOrder e) n

/-- Order of a finite sum is bounded by the fold of orders. -/
theorem primitiveOrder_terminalSum (l : List (Blueprint.TerminalExpression P)) :
    Blueprint.TerminalExpression.primitiveOrder (terminalSum l) ≤
      l.foldr maxOrder 0 := by
  induction l with
  | nil => simp [terminalSum, maxOrder, Blueprint.TerminalExpression.primitiveOrder]
  | cons e es ih =>
      have h :
        Blueprint.TerminalExpression.primitiveOrder (terminalSum (e :: es)) =
          max (Blueprint.TerminalExpression.primitiveOrder e)
            (Blueprint.TerminalExpression.primitiveOrder (terminalSum es)) := by
        simp [terminalSum, maxOrder, Blueprint.TerminalExpression.primitiveOrder]
      rw [h]
      simp only [List.foldr_cons, maxOrder]
      exact max_le_max le_rfl ih

/-- A fold of orders is bounded when every element is. -/
theorem foldr_maxOrder_le {l : List (Blueprint.TerminalExpression P)} {B : ℕ}
    (h : ∀ s ∈ l, Blueprint.TerminalExpression.primitiveOrder s ≤ B) :
    l.foldr maxOrder 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons t ts ih =>
      simp only [List.foldr_cons, maxOrder]
      have ht := h t List.mem_cons_self
      have hts := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
      omega

/-- Calls of a finite sum come from its summands. -/
theorem usedCalls_terminalSum (l : List (Blueprint.TerminalExpression P)) (s : Fin calls) :
    s ∈ Blueprint.TerminalExpression.usedCalls (terminalSum l) →
      ∃ e ∈ l, s ∈ Blueprint.TerminalExpression.usedCalls e := by
  induction l with
  | nil =>
      simp [terminalSum, Blueprint.TerminalExpression.usedCalls]
  | cons e es ih =>
      have h : Blueprint.TerminalExpression.usedCalls (terminalSum (e :: es)) =
          Blueprint.TerminalExpression.usedCalls e ∪
            Blueprint.TerminalExpression.usedCalls (terminalSum es) := by
        simp [terminalSum, Blueprint.TerminalExpression.usedCalls]
      rw [h]
      intro hs
      rcases Finset.mem_union.mp hs with hs | hs
      · exact ⟨e, List.mem_cons_self, hs⟩
      · obtain ⟨e', he', hse⟩ := ih hs
        exact ⟨e', List.mem_cons_of_mem _ he', hse⟩

/-- One symbolic derivative raises primitive order by at most one. -/
theorem partialDeriv_order (e : Blueprint.TerminalExpression P) (i : Fin D) :
    Blueprint.TerminalExpression.primitiveOrder (partialDeriv i e) ≤
      Blueprint.TerminalExpression.primitiveOrder e + 1 := by
  induction e with
  | constant c =>
      simp [partialDeriv, Blueprint.TerminalExpression.primitiveOrder]
  | coordinate j =>
      simp [partialDeriv, Blueprint.TerminalExpression.primitiveOrder]
  | primitive j word =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.primitive j word) =
          terminalSum ((List.finRange (P j).argumentCount).map (fun l =>
            if (P j).slot l = i then
              Blueprint.TerminalExpression.primitive j (l :: word) else
              Blueprint.TerminalExpression.constant (0 : ℝ))) := rfl
      have hbound : ∀ t ∈ (List.finRange (P j).argumentCount).map (fun l =>
          if (P j).slot l = i then
            Blueprint.TerminalExpression.primitive j (l :: word) else
            Blueprint.TerminalExpression.constant (0 : ℝ)),
          Blueprint.TerminalExpression.primitiveOrder t ≤ word.length + 1 := by
        intro t ht
        rcases List.mem_map.mp ht with ⟨l, _, rfl⟩
        by_cases hslot : (P j).slot l = i
        · simp [hslot, Blueprint.TerminalExpression.primitiveOrder]
        · simp [hslot, Blueprint.TerminalExpression.primitiveOrder]
      rw [heq]
      calc Blueprint.TerminalExpression.primitiveOrder (terminalSum _) ≤ _ :=
            primitiveOrder_terminalSum _
        _ ≤ word.length + 1 :=
            foldr_maxOrder_le (fun s hs => hbound s hs)
        _ = Blueprint.TerminalExpression.primitiveOrder
              (Blueprint.TerminalExpression.primitive j word) + 1 := by
            simp [Blueprint.TerminalExpression.primitiveOrder]
  | affineExponential c aa =>
      simp [partialDeriv, Blueprint.TerminalExpression.primitiveOrder]
  | rationalPower j q =>
      by_cases hji : j = i
      · simp [partialDeriv, hji, Blueprint.TerminalExpression.primitiveOrder]
      · simp [partialDeriv, hji, Blueprint.TerminalExpression.primitiveOrder]
  | add f g ihf ihg =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.add f g) =
          Blueprint.TerminalExpression.add (partialDeriv i f) (partialDeriv i g) := rfl
      rw [heq]
      simp only [Blueprint.TerminalExpression.primitiveOrder]
      omega
  | mul f g ihf ihg =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.mul f g) =
          Blueprint.TerminalExpression.add
            (Blueprint.TerminalExpression.mul (partialDeriv i f) g)
            (Blueprint.TerminalExpression.mul f (partialDeriv i g)) := rfl
      rw [heq]
      simp only [Blueprint.TerminalExpression.primitiveOrder]
      omega
  | inv f ih =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.inv f) =
          Blueprint.TerminalExpression.mul (Blueprint.TerminalExpression.constant (-1))
            (Blueprint.TerminalExpression.mul (partialDeriv i f)
              (Blueprint.TerminalExpression.mul (Blueprint.TerminalExpression.inv f)
                (Blueprint.TerminalExpression.inv f))) := rfl
      rw [heq]
      simp only [Blueprint.TerminalExpression.primitiveOrder]
      omega
  | analytic aa op args ih =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.analytic aa op args) =
          terminalSum ((List.finRange aa).map (fun l =>
            Blueprint.TerminalExpression.mul
              (Blueprint.TerminalExpression.analytic aa
                (Hilbert16.MatchingSystems.BoundedAnalyticOperation.partialOp op l) args)
              (partialDeriv i (args l)))) := rfl
      have hS : ∀ l : Fin aa, Blueprint.TerminalExpression.primitiveOrder (args l) ≤
          Blueprint.TerminalExpression.primitiveOrder
            (Blueprint.TerminalExpression.analytic aa op args) := by
        intro l
        have hsup : Blueprint.TerminalExpression.primitiveOrder
            (Blueprint.TerminalExpression.analytic aa op args) =
            Finset.univ.sup (fun j => Blueprint.TerminalExpression.primitiveOrder (args j)) := rfl
        rw [hsup]
        exact Finset.le_sup (f := fun j => Blueprint.TerminalExpression.primitiveOrder (args j))
          (Finset.mem_univ l)
      have hbound : ∀ t ∈ (List.finRange aa).map (fun l =>
          Blueprint.TerminalExpression.mul
            (Blueprint.TerminalExpression.analytic aa
              (Hilbert16.MatchingSystems.BoundedAnalyticOperation.partialOp op l) args)
            (partialDeriv i (args l))),
          Blueprint.TerminalExpression.primitiveOrder t ≤
            Blueprint.TerminalExpression.primitiveOrder
              (Blueprint.TerminalExpression.analytic aa op args) + 1 := by
        intro t ht
        rcases List.mem_map.mp ht with ⟨l, _, rfl⟩
        have hsup : Blueprint.TerminalExpression.primitiveOrder
            (Blueprint.TerminalExpression.analytic aa
              (Hilbert16.MatchingSystems.BoundedAnalyticOperation.partialOp op l) args) =
            Blueprint.TerminalExpression.primitiveOrder
              (Blueprint.TerminalExpression.analytic aa op args) := rfl
        show Blueprint.TerminalExpression.primitiveOrder
            (Blueprint.TerminalExpression.mul
              (Blueprint.TerminalExpression.analytic aa
                (Hilbert16.MatchingSystems.BoundedAnalyticOperation.partialOp op l) args)
              (partialDeriv i (args l))) ≤ _
        rw [show Blueprint.TerminalExpression.primitiveOrder
            (Blueprint.TerminalExpression.mul
              (Blueprint.TerminalExpression.analytic aa
                (Hilbert16.MatchingSystems.BoundedAnalyticOperation.partialOp op l) args)
              (partialDeriv i (args l))) =
            max (Blueprint.TerminalExpression.primitiveOrder
              (Blueprint.TerminalExpression.analytic aa
                (Hilbert16.MatchingSystems.BoundedAnalyticOperation.partialOp op l) args))
              (Blueprint.TerminalExpression.primitiveOrder
                (partialDeriv i (args l))) from rfl]
        rw [hsup]
        exact Nat.max_le.mpr ⟨Nat.le_succ _,
          Nat.le_trans (ih l) (Nat.succ_le_succ (hS l))⟩
      rw [heq]
      calc Blueprint.TerminalExpression.primitiveOrder (terminalSum _) ≤ _ :=
            primitiveOrder_terminalSum _
        _ ≤ Blueprint.TerminalExpression.primitiveOrder
              (Blueprint.TerminalExpression.analytic aa op args) + 1 :=
            foldr_maxOrder_le (fun s hs => hbound s hs)

/-- Iterated symbolic derivatives raise order by at most the word length. -/
theorem iterated_order (e : Blueprint.TerminalExpression P) (w : List (Fin D)) :
    Blueprint.TerminalExpression.primitiveOrder (partialFold e w) ≤
      Blueprint.TerminalExpression.primitiveOrder e + w.length := by
  induction w with
  | nil => simp [partialFold]
  | cons i rest ih =>
      have heq : partialFold e (i :: rest) =
          Hilbert16.MatchingSystems.TerminalExpression.partialDeriv i (partialFold e rest) := rfl
      rw [heq]
      simp only [List.length_cons]
      have h1 := partialDeriv_order (partialFold e rest) i
      omega

/-- One symbolic derivative never introduces new primitive calls. -/
theorem usedCalls_partialDeriv (e : Blueprint.TerminalExpression P) (i : Fin D) :
    Blueprint.TerminalExpression.usedCalls (partialDeriv i e) ⊆
      Blueprint.TerminalExpression.usedCalls e := by
  induction e with
  | constant c =>
      simp [partialDeriv, Blueprint.TerminalExpression.usedCalls]
  | coordinate j =>
      simp [partialDeriv, Blueprint.TerminalExpression.usedCalls]
  | primitive j word =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.primitive j word) =
          terminalSum ((List.finRange (P j).argumentCount).map (fun l =>
            if (P j).slot l = i then
              Blueprint.TerminalExpression.primitive j (l :: word) else
              Blueprint.TerminalExpression.constant (0 : ℝ))) := rfl
      rw [heq]
      intro s hs
      obtain ⟨t, _, hst⟩ := usedCalls_terminalSum _ s hs
      rcases List.mem_map.mp ‹t ∈ _› with ⟨l, _, rfl⟩
      by_cases hslot : (P j).slot l = i
      · simp [hslot, Blueprint.TerminalExpression.usedCalls] at hst ⊢
        exact hst
      · simp [hslot, Blueprint.TerminalExpression.usedCalls] at hst
  | affineExponential c aa =>
      simp [partialDeriv, Blueprint.TerminalExpression.usedCalls]
  | rationalPower j q =>
      by_cases hji : j = i
      · simp [partialDeriv, hji, Blueprint.TerminalExpression.usedCalls]
      · simp [partialDeriv, hji, Blueprint.TerminalExpression.usedCalls]
  | add f g ihf ihg =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.add f g) =
          Blueprint.TerminalExpression.add (partialDeriv i f) (partialDeriv i g) := rfl
      rw [heq]
      simp only [Blueprint.TerminalExpression.usedCalls]
      intro s hs
      simp only [Finset.mem_union] at hs
      rcases hs with hs | hs
      · exact Finset.mem_union_left _ (ihf hs)
      · exact Finset.mem_union_right _ (ihg hs)
  | mul f g ihf ihg =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.mul f g) =
          Blueprint.TerminalExpression.add
            (Blueprint.TerminalExpression.mul (partialDeriv i f) g)
            (Blueprint.TerminalExpression.mul f (partialDeriv i g)) := rfl
      rw [heq]
      simp only [Blueprint.TerminalExpression.usedCalls]
      intro s hs
      simp only [Finset.mem_union] at hs
      rcases hs with (hs | hs) | (hs | hs)
      · exact Finset.mem_union_left _ (ihf hs)
      · exact Finset.mem_union_right _ hs
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (ihg hs)
  | inv f ih =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.inv f) =
          Blueprint.TerminalExpression.mul (Blueprint.TerminalExpression.constant (-1))
            (Blueprint.TerminalExpression.mul (partialDeriv i f)
              (Blueprint.TerminalExpression.mul (Blueprint.TerminalExpression.inv f)
                (Blueprint.TerminalExpression.inv f))) := rfl
      rw [heq]
      simp only [Blueprint.TerminalExpression.usedCalls, Finset.empty_union]
      intro s hs
      simp only [Finset.mem_union] at hs
      rcases hs with hs | hs
      · exact ih hs
      · rcases hs with hs | hs <;> exact hs
  | analytic aa op args ih =>
      have heq : partialDeriv i (Blueprint.TerminalExpression.analytic aa op args) =
          terminalSum ((List.finRange aa).map (fun l =>
            Blueprint.TerminalExpression.mul
              (Blueprint.TerminalExpression.analytic aa
                (Hilbert16.MatchingSystems.BoundedAnalyticOperation.partialOp op l) args)
              (partialDeriv i (args l)))) := rfl
      rw [heq]
      intro s hs
      obtain ⟨t, htl, hst⟩ := usedCalls_terminalSum _ s hs
      rcases List.mem_map.mp htl with ⟨l, _, rfl⟩
      have hmem : s ∈ Blueprint.TerminalExpression.usedCalls
          (Blueprint.TerminalExpression.mul
            (Blueprint.TerminalExpression.analytic aa
              (Hilbert16.MatchingSystems.BoundedAnalyticOperation.partialOp op l) args)
            (partialDeriv i (args l))) := hst
      simp only [Blueprint.TerminalExpression.usedCalls, Finset.mem_union] at hmem
      have hsub : ∀ u : Fin aa, Blueprint.TerminalExpression.usedCalls (args u) ⊆
          Blueprint.TerminalExpression.usedCalls
            (Blueprint.TerminalExpression.analytic aa op args) := by
        intro u v hv
        simp only [Blueprint.TerminalExpression.usedCalls]
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hv⟩
      have hfin : s ∈ Finset.univ.biUnion
          (fun j => Blueprint.TerminalExpression.usedCalls (args j)) ∨
          s ∈ Blueprint.TerminalExpression.usedCalls (partialDeriv i (args l)) := hmem
      simp only [Blueprint.TerminalExpression.usedCalls]
      rcases hfin with hfin | hfin
      · rcases Finset.mem_biUnion.mp hfin with ⟨u, hu, hsu⟩
        exact Finset.mem_biUnion.mpr ⟨u, hu, hsu⟩
      · exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ih l hfin⟩

/-- Iterated symbolic derivatives never introduce new primitive calls. -/
theorem iterated_calls (e : Blueprint.TerminalExpression P) (w : List (Fin D)) :
    Blueprint.TerminalExpression.usedCalls (partialFold e w) ⊆
      Blueprint.TerminalExpression.usedCalls e := by
  induction w with
  | nil => simp [partialFold]
  | cons i rest ih =>
      have heq : partialFold e (i :: rest) =
          Hilbert16.MatchingSystems.TerminalExpression.partialDeriv i (partialFold e rest) := rfl
      rw [heq]
      exact Finset.Subset.trans (usedCalls_partialDeriv _ _) ih

end TerminalOrder

/-- C1a bridge. -/
theorem C1a_proof : partialDerivOrderStatement := by
  intro D calls P e i
  exact TerminalOrder.partialDeriv_order e i

/-- C1b bridge. -/
theorem C1b_proof : iteratedPartialDerivOrderStatement := by
  intro D calls P e w
  exact TerminalOrder.iterated_order e w

/-- C1c bridge. -/
theorem C1c_proof : iteratedPartialDerivCallsStatement := by
  intro D calls P e w
  exact TerminalOrder.iterated_calls e w

end Hilbert16.GeneratorJets
