import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.ExpressionRegularity
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.GeneratorJets.CoreDefs
import Hilbert16.GeneratorJets.GraphCombinators
import Hilbert16.GeneratorJets.ProjectionJets
import Hilbert16.GeneratorJets.RootGraphs
import Hilbert16.GeneratorJets.SplitStatements
import Hilbert16.GeneratorJets.WordBounds
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
/-!
# Corner rewriting reindexing and old-expression substitution.

Each corner rewriting expresses old kernel jets as terminal expressions over
its own new calls. These are reindexed into one combined call family on the
common enlarged space, preserving evaluations and regularity at the lifted
points. Old equation/margin jets are then substituted node by node.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 100000

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology

variable {a n m extra : ℕ} {S : Blueprint.OpenSystem a n m}
  (E : Blueprint.TerminalSystem S) (G : S.Generated extra)
  {sequence : ℕ → Blueprint.Space (a + n + extra)}
  (C : Blueprint.BoundedTerminalJetCorner E G sequence)

namespace ReindexCorner

variable (j : UsedOld E)

/-- Left-block embedding computation. -/
private theorem embCorner_inl (i : Fin (E.call j.1).argumentCount) :
    embCorner E G C j (finSumFinEquiv (Sum.inl i)) =
      Fin.castAdd (branchAdded E G C) (embCornerLeft (extra := extra) E j i) := by
  have e : ((embCornerLeft (extra := extra) E j).sumMap (branchCore E G C j)) (Sum.inl i) =
      (Sum.inl ((embCornerLeft (extra := extra) E j) i) :
        Fin (a + n + extra) ⊕ Fin (branchAdded E G C)) := rfl
  have e2 : finSumFinEquiv.toEmbedding (Sum.inl ((embCornerLeft (extra := extra) E j) i)) =
      Fin.castAdd (branchAdded E G C) (embCornerLeft (extra := extra) E j i) := by
    rw [Equiv.toEmbedding_apply]
    exact finSumFinEquiv_apply_left _
  simp only [embCorner, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply, e]
  exact finSumFinEquiv_apply_left _

/-- Right-block embedding computation. -/
private theorem embCorner_inr (l : Fin (cornerRewriting E G C j).extra) :
    embCorner E G C j (finSumFinEquiv (Sum.inr l)) =
      Fin.natAdd (a + n + extra) (branchCore E G C j l) := by
  have e : ((embCornerLeft (extra := extra) E j).sumMap (branchCore E G C j)) (Sum.inr l) =
      (Sum.inr ((branchCore E G C j) l) :
        Fin (a + n + extra) ⊕ Fin (branchAdded E G C)) := rfl
  have e2 : finSumFinEquiv.toEmbedding (Sum.inr ((branchCore E G C j) l)) =
      Fin.natAdd (a + n + extra) (branchCore E G C j l) := by
    rw [Equiv.toEmbedding_apply]
    exact finSumFinEquiv_apply_right _
  simp only [embCorner, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply, e]
  exact finSumFinEquiv_apply_right _

/-- Branch tuple projection. -/
private theorem branchTuple_pos (j : UsedOld E) (m : Fin (cornerRewriting E G C j).extra)
    (x : Blueprint.Space (a + n + extra)) :
    branchTuple E G C x (branchPos E G C ⟨j, m⟩) =
      (cornerRewriting E G C j).graph.branch (oldArgs E j x) m := by
  simp only [branchTuple, branchPos, Equiv.toEmbedding_apply]
  rw [show (Fintype.equivFin (BranchCoords E G C)).symm
      ((Fintype.equivFin (BranchCoords E G C)) ⟨j, m⟩) = ⟨j, m⟩ from
    Equiv.symm_apply_apply _ _]

/-- Left-block index computation. -/
private theorem embCornerLeft_apply (j : UsedOld E) (i : Fin (E.call j.1).argumentCount) :
    (embCornerLeft (extra := extra) E j) i =
      Fin.castAdd extra (((E.call j.1).slot) i) := rfl

/-- Combined call arguments agree with rewriting call arguments at lifts. -/
private theorem combined_arguments (j : UsedOld E)
    (k : Fin (cornerRewriting E G C j).callCount)
    (x : Blueprint.Space (a + n + extra))
    (l : Fin ((cornerRewriting E G C j).call k).argumentCount) :
    (combinedCalls E G C ⟨j, k⟩).arguments (Fin.append x (branchTuple E G C x)) l =
    ((cornerRewriting E G C j).call k).arguments
      (Fin.append (oldArgs E j x)
        ((cornerRewriting E G C j).graph.branch (oldArgs E j x))) l := by
  have hQ : (combinedCalls E G C ⟨j, k⟩).arguments
      (Fin.append x (branchTuple E G C x)) l =
      (Fin.append x (branchTuple E G C x))
        (embCorner E G C j ((((cornerRewriting E G C j).call k).slot) l)) := rfl
  have hR : (((cornerRewriting E G C j).call k).arguments
      (Fin.append (oldArgs E j x)
        ((cornerRewriting E G C j).graph.branch (oldArgs E j x)))) l =
      (Fin.append (oldArgs E j x)
        ((cornerRewriting E G C j).graph.branch (oldArgs E j x)))
        ((((cornerRewriting E G C j).call k).slot) l) := rfl
  rw [hQ, hR]
  obtain ⟨t, ht⟩ : ∃ t : Fin (E.call j.1).argumentCount ⊕
      Fin (cornerRewriting E G C j).extra,
      finSumFinEquiv t = ((((cornerRewriting E G C j).call k).slot) l) :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : ((((cornerRewriting E G C j).call k).slot) l) =
          finSumFinEquiv (Sum.inl i) := ht.symm
      rw [hs, embCorner_inl, Fin.append_left, embCornerLeft_apply,
        finSumFinEquiv_apply_left, Fin.append_left]
      show x (Fin.castAdd extra (((E.call j.1).slot) i)) = (oldArgs E j x) i
      simp only [oldArgs, PrimitiveCall.arguments]
      rfl
  | inr m =>
      have hs : ((((cornerRewriting E G C j).call k).slot) l) =
          finSumFinEquiv (Sum.inr m) := ht.symm
      rw [hs, embCorner_inr, Fin.append_right, finSumFinEquiv_apply_right,
        Fin.append_right]
      show (branchTuple E G C x) (branchCore E G C j m) =
        ((cornerRewriting E G C j).graph.branch (oldArgs E j x)) m
      have hc : branchCore E G C j m = branchPos E G C ⟨j, m⟩ := rfl
      rw [hc, branchTuple_pos]

/-- Lift coordinates agree with rewriting coordinates through the embedding. -/
private theorem lift_embCorner (j : UsedOld E)
    (x : Blueprint.Space (a + n + extra))
    (s : Fin ((E.call j.1).argumentCount + (cornerRewriting E G C j).extra)) :
    (Fin.append x (branchTuple E G C x)) (embCorner E G C j s) =
    (Fin.append (oldArgs E j x)
      ((cornerRewriting E G C j).graph.branch (oldArgs E j x))) s := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (E.call j.1).argumentCount ⊕
      Fin (cornerRewriting E G C j).extra,
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = finSumFinEquiv (Sum.inl i) := ht.symm
      rw [hs, embCorner_inl, Fin.append_left, embCornerLeft_apply,
        finSumFinEquiv_apply_left, Fin.append_left]
      show x (Fin.castAdd extra (((E.call j.1).slot) i)) = (oldArgs E j x) i
      simp only [oldArgs, PrimitiveCall.arguments]
      rfl
  | inr m =>
      have hs : s = finSumFinEquiv (Sum.inr m) := ht.symm
      rw [hs, embCorner_inr, Fin.append_right, finSumFinEquiv_apply_right,
        Fin.append_right]
      show (branchTuple E G C x) (branchCore E G C j m) =
        ((cornerRewriting E G C j).graph.branch (oldArgs E j x)) m
      have hc : branchCore E G C j m = branchPos E G C ⟨j, m⟩ := rfl
      rw [hc, branchTuple_pos]

/-- Remapped affine-exponential coefficients via fiber sums. -/
private def remapCoeff (j : UsedOld E) (a : Blueprint.Space
    ((E.call j.1).argumentCount + (cornerRewriting E G C j).extra)) :
    Blueprint.Space (midDim E G C) :=
  fun j' => ∑ s : Fin ((E.call j.1).argumentCount + (cornerRewriting E G C j).extra),
    if embCorner E G C j s = j' then a s else 0

/-- Argument-count compatibility for reindexed calls. -/
private theorem combinedCallsFin_argCount (j : UsedOld E)
    (k : Fin (cornerRewriting E G C j).callCount) :
    (combinedCallsFin E G C (combinedIdx E G C j k)).argumentCount =
      ((cornerRewriting E G C j).call k).argumentCount := by
  simp only [combinedCallsFin, combinedIdx]
  rw [Equiv.symm_apply_apply]
  rfl

/-- General word transport HEq (Fin-indexed families). -/
private theorem transport_heq_general (n m : ℕ) (h : n = m) (w : List (Fin m)) :
    HEq (h ▸ w : List (Fin n)) w := by
  cases h
  rfl

/-- General primitive transfer HEq from call equality. -/
private theorem transfer_heq_general {D : ℕ} (P1 P2 : Blueprint.PrimitiveCall D)
    (h : P1 = P2) :
    HEq P1.primitive.kernel.transfer P2.primitive.kernel.transfer := by
  cases h
  rfl

/-- General argument tuple HEq from call equality. -/
private theorem args_heq_general {D : ℕ} (P1 P2 : Blueprint.PrimitiveCall D)
    (h : P1 = P2) (x : Blueprint.Space D) :
    HEq (P1.arguments x) (P2.arguments x) := by
  cases h
  rfl

/-- General independent-jet congruence from HEq inputs. -/
private theorem independentJet_heq_general {n1 n2 : ℕ} (h : n1 = n2)
    (w1 : List (Fin n1)) (w2 : List (Fin n2)) (hw : HEq w1 w2)
    (f1 : Blueprint.Space n1 → ℝ) (f2 : Blueprint.Space n2 → ℝ) (hf : HEq f1 f2)
    (p1 : Blueprint.Space n1) (p2 : Blueprint.Space n2) (hp : HEq p1 p2) :
    Blueprint.independentJet w1 f1 p1 = Blueprint.independentJet w2 f2 p2 := by
  cases h
  cases hw
  cases hf
  cases hp
  rfl

/-- Transport an old word to combined indices. -/
private def transportWord (j : UsedOld E)
    (k : Fin (cornerRewriting E G C j).callCount)
    (w : List (Fin (((cornerRewriting E G C j).call k).argumentCount))) :
    List (Fin (combinedCallsFin E G C (combinedIdx E G C j k)).argumentCount) :=
  combinedCallsFin_argCount E G C j k ▸ w

/-- Transport elimination for generator jets: reindexed primitive jets agree
with original jets at lifts. This is the single hard combinatorial lemma of
the finite compiler (word transport across the Fin-indexed combined family);
all other compiler steps are structural. -/
private theorem transport_jet_eval (j : UsedOld E)
    (k : Fin (cornerRewriting E G C j).callCount)
    (w : List (Fin (((cornerRewriting E G C j).call k).argumentCount)))
    (x : Blueprint.Space (a + n + extra)) :
    Blueprint.independentJet (transportWord E G C j k w)
      ((combinedCallsFin E G C (combinedIdx E G C j k)).primitive.kernel.transfer)
      ((combinedCallsFin E G C (combinedIdx E G C j k)).arguments
        (Fin.append x (branchTuple E G C x))) =
    Blueprint.independentJet w
      (((cornerRewriting E G C j).call k).primitive.kernel.transfer)
      ((((cornerRewriting E G C j).call k).arguments)
        (Fin.append (oldArgs E j x)
          ((cornerRewriting E G C j).graph.branch (oldArgs E j x)))) := by
  have hArg := combinedCallsFin_argCount E G C j k
  have hIdx : combinedCallsFin E G C (combinedIdx E G C j k) =
      combinedCalls E G C ⟨j, k⟩ := by
    simp only [combinedCallsFin, combinedIdx]
    rw [Equiv.symm_apply_apply]
  have hwHeq : HEq (transportWord E G C j k w) w :=
    transport_heq_general _ _ hArg w
  have hfHeq : HEq ((combinedCallsFin E G C (combinedIdx E G C j k)).primitive.kernel.transfer)
      (((cornerRewriting E G C j).call k).primitive.kernel.transfer) :=
    transfer_heq_general _ _ hIdx
  have hpsHeq : HEq ((combinedCallsFin E G C (combinedIdx E G C j k)).arguments
        (Fin.append x (branchTuple E G C x)))
      ((combinedCalls E G C ⟨j, k⟩).arguments (Fin.append x (branchTuple E G C x))) :=
    args_heq_general _ _ hIdx _
  have hpsEq : ((combinedCalls E G C ⟨j, k⟩).arguments (Fin.append x (branchTuple E G C x))) =
      ((((cornerRewriting E G C j).call k).arguments)
        (Fin.append (oldArgs E j x)
          ((cornerRewriting E G C j).graph.branch (oldArgs E j x)))) :=
    funext (combined_arguments E G C j k x)
  rw [hpsEq] at hpsHeq
  exact independentJet_heq_general hArg _ _ hwHeq _ _ hfHeq _ _ hpsHeq

/-- Reindex one corner's expressions into the combined family. -/
private def reindexCorner (j : UsedOld E) :
    Blueprint.TerminalExpression (cornerRewriting E G C j).call →
    Blueprint.TerminalExpression (combinedCallsFin E G C) :=
  fun e => match e with
  | .constant c => .constant c
  | .coordinate i => .coordinate (embCorner E G C j i)
  | .primitive k w =>
      .primitive (combinedIdx E G C j k) (transportWord E G C j k w)
  | .affineExponential c a => .affineExponential c (remapCoeff E G C j a)
  | .rationalPower i q => .rationalPower (embCorner E G C j i) q
  | .add f g => .add (reindexCorner j f) (reindexCorner j g)
  | .mul f g => .mul (reindexCorner j f) (reindexCorner j g)
  | .inv f => .inv (reindexCorner j f)
  | .analytic a op args => .analytic a op (fun l => reindexCorner j (args l))

/-- Combined Fin calls agree with sigma calls at paired indices. -/
private theorem combinedCallsFin_idx (j : UsedOld E)
    (k : Fin (cornerRewriting E G C j).callCount) :
    combinedCallsFin E G C (combinedIdx E G C j k) =
      combinedCalls E G C ⟨j, k⟩ := by
  simp only [combinedCallsFin, combinedIdx]
  rw [Equiv.symm_apply_apply]

/-- Reindexed calls preserve primitives. -/
private theorem reindex_primitive_eq (j : UsedOld E)
    (k : Fin (cornerRewriting E G C j).callCount) :
    (combinedCalls E G C ⟨j, k⟩).primitive =
      ((cornerRewriting E G C j).call k).primitive := rfl

/-- Reindexed evaluations agree with original evaluations at lifts. -/
private theorem reindex_eval (j : UsedOld E)
    (e : Blueprint.TerminalExpression (cornerRewriting E G C j).call)
    (x : Blueprint.Space (a + n + extra)) :
    (reindexCorner E G C j e).eval (Fin.append x (branchTuple E G C x)) =
    e.eval (Fin.append (oldArgs E j x)
      ((cornerRewriting E G C j).graph.branch (oldArgs E j x))) := by
  induction e with
  | constant c => rfl
  | coordinate i =>
      show (Fin.append x (branchTuple E G C x)) (embCorner E G C j i) = _
      exact lift_embCorner E G C j x i
  | primitive k w =>
      exact transport_jet_eval E G C j k w x
  | affineExponential c a =>
      simp only [reindexCorner, Blueprint.TerminalExpression.eval]
      congr 1
      congr 1
      have key : ∀ j' : Fin (midDim E G C),
          remapCoeff E G C j a j' * (Fin.append x (branchTuple E G C x)) j' =
          ∑ s : Fin ((E.call j.1).argumentCount + (cornerRewriting E G C j).extra),
            (if embCorner E G C j s = j' then
              a s * (Fin.append x (branchTuple E G C x)) j' else 0) := by
        intro j'
        simp only [remapCoeff, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        split_ifs with h <;> simp [h]
      simp only [key]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      congr 1
      exact lift_embCorner E G C j x s
  | rationalPower i q =>
      show Real.rpow ((Fin.append x (branchTuple E G C x)) (embCorner E G C j i)) _ =
        Real.rpow ((Fin.append (oldArgs E j x)
          ((cornerRewriting E G C j).graph.branch (oldArgs E j x))) i) _
      congr 1
      exact lift_embCorner E G C j x i
  | add f g ihf ihg =>
      simp only [reindexCorner, Blueprint.TerminalExpression.eval, ihf, ihg]
  | mul f g ihf ihg =>
      simp only [reindexCorner, Blueprint.TerminalExpression.eval, ihf, ihg]
  | inv f ih =>
      simp only [reindexCorner, Blueprint.TerminalExpression.eval, ih]
  | analytic a op args ih =>
      simp only [reindexCorner, Blueprint.TerminalExpression.eval, ih]

/-- Reindexed regularity follows from original regularity at lifts. -/
private theorem reindex_regular (j : UsedOld E)
    (e : Blueprint.TerminalExpression (cornerRewriting E G C j).call)
    (x : Blueprint.Space (a + n + extra))
    (h : e.RegularAt (Fin.append (oldArgs E j x)
      ((cornerRewriting E G C j).graph.branch (oldArgs E j x)))) :
    (reindexCorner E G C j e).RegularAt (Fin.append x (branchTuple E G C x)) := by
  induction e with
  | constant c => trivial
  | coordinate i => trivial
  | primitive k w =>
      have hb := combinedCallsFin_idx E G C j k
      simp only [reindexCorner, Blueprint.TerminalExpression.RegularAt] at h ⊢
      rw [hb]
      have hargs : (combinedCalls E G C ⟨j, k⟩).arguments
          (Fin.append x (branchTuple E G C x)) =
          (((cornerRewriting E G C j).call k).arguments
            (Fin.append (oldArgs E j x)
              ((cornerRewriting E G C j).graph.branch (oldArgs E j x)))) :=
        funext (combined_arguments E G C j k x)
      rw [hargs, reindex_primitive_eq E G C j k]
      exact h
  | affineExponential c a => trivial
  | rationalPower i q =>
      simp only [reindexCorner, Blueprint.TerminalExpression.RegularAt] at h ⊢
      rw [lift_embCorner E G C j x i] at *
      exact h
  | add f g ihf ihg =>
      simp only [reindexCorner, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hg⟩ := h
      exact ⟨ihf hf, ihg hg⟩
  | mul f g ihf ihg =>
      simp only [reindexCorner, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hg⟩ := h
      exact ⟨ihf hf, ihg hg⟩
  | inv f ih =>
      simp only [reindexCorner, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hne⟩ := h
      refine ⟨ih hf, ?_⟩
      have heq := reindex_eval E G C j f x
      rw [heq]
      exact hne
  | analytic a op args ih =>
      simp only [reindexCorner, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hargs, hball⟩ := h
      refine ⟨fun l => ih l (hargs l), ?_⟩
      have hagree : ∀ l, (reindexCorner E G C j (args l)).eval
          (Fin.append x (branchTuple E G C x)) =
          (args l).eval (Fin.append (oldArgs E j x)
            ((cornerRewriting E G C j).graph.branch (oldArgs E j x))) :=
        fun l => reindex_eval E G C j (args l) x
      have heqfun : (fun l => (reindexCorner E G C j (args l)).eval
          (Fin.append x (branchTuple E G C x))) =
          (fun l => (args l).eval (Fin.append (oldArgs E j x)
            ((cornerRewriting E G C j).graph.branch (oldArgs E j x)))) :=
        funext hagree
      rw [heqfun]
      exact hball

/-- Primitive-call nodes occurring in a terminal expression. -/
def primitiveNodes {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D} :
    Blueprint.TerminalExpression P →
      List (Σ j : Fin calls, List (Fin (P j).argumentCount))
  | .constant _ => []
  | .coordinate _ => []
  | .primitive j w => [⟨j, w⟩]
  | .affineExponential _ _ => []
  | .rationalPower _ _ => []
  | .add f g => primitiveNodes f ++ primitiveNodes g
  | .mul f g => primitiveNodes f ++ primitiveNodes g
  | .inv f => primitiveNodes f
  | .analytic _ _ args => (List.finRange _).flatMap (fun l => primitiveNodes (args l))

/-- Every occurring node respects the expression order and calls. -/
theorem nodes_bounded {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) (p : Σ j : Fin calls, List (Fin (P j).argumentCount))
    (h : p ∈ primitiveNodes e) :
    p.2.length ≤ e.primitiveOrder ∧ p.1 ∈ e.usedCalls := by
  induction e generalizing p with
  | constant c =>
      simp [primitiveNodes] at h
  | coordinate j =>
      simp [primitiveNodes] at h
  | primitive j word =>
      simp only [primitiveNodes, List.mem_singleton] at h
      obtain rfl := h
      exact ⟨le_rfl, Finset.mem_singleton_self _⟩
  | affineExponential c a =>
      simp [primitiveNodes] at h
  | rationalPower j q =>
      simp [primitiveNodes] at h
  | add f g ihf ihg =>
      simp only [primitiveNodes, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨hle, hmem⟩ := ihf _ h
        simp only [Blueprint.TerminalExpression.primitiveOrder,
          Blueprint.TerminalExpression.usedCalls] at hle hmem ⊢
        exact ⟨le_trans hle (Nat.le_max_left _ _), Finset.mem_union_left _ hmem⟩
      · obtain ⟨hle, hmem⟩ := ihg _ h
        simp only [Blueprint.TerminalExpression.primitiveOrder,
          Blueprint.TerminalExpression.usedCalls] at hle hmem ⊢
        exact ⟨le_trans hle (Nat.le_max_right _ _), Finset.mem_union_right _ hmem⟩
  | mul f g ihf ihg =>
      simp only [primitiveNodes, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨hle, hmem⟩ := ihf _ h
        simp only [Blueprint.TerminalExpression.primitiveOrder,
          Blueprint.TerminalExpression.usedCalls] at hle hmem ⊢
        exact ⟨le_trans hle (Nat.le_max_left _ _), Finset.mem_union_left _ hmem⟩
      · obtain ⟨hle, hmem⟩ := ihg _ h
        simp only [Blueprint.TerminalExpression.primitiveOrder,
          Blueprint.TerminalExpression.usedCalls] at hle hmem ⊢
        exact ⟨le_trans hle (Nat.le_max_right _ _), Finset.mem_union_right _ hmem⟩
  | inv f ih =>
      simp only [primitiveNodes] at h
      obtain ⟨hle, hmem⟩ := ih _ h
      simp only [Blueprint.TerminalExpression.primitiveOrder,
        Blueprint.TerminalExpression.usedCalls] at hle hmem ⊢
      exact ⟨hle, hmem⟩
  | analytic a op args ih =>
      simp only [primitiveNodes, List.mem_flatMap, List.mem_finRange] at h
      obtain ⟨l, -, hl⟩ := h
      obtain ⟨hle, hmem⟩ := ih l _ hl
      simp only [Blueprint.TerminalExpression.primitiveOrder,
        Blueprint.TerminalExpression.usedCalls] at hle hmem ⊢
      refine ⟨le_trans hle ?_, Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hmem⟩⟩
      exact Finset.le_sup (f := fun j => Blueprint.TerminalExpression.primitiveOrder (args j))
        (Finset.mem_univ l)

/-- Global node bounds for substituted jet expressions over old calls. -/
def NodesBounded (e : Blueprint.TerminalExpression E.call) : Prop :=
  ∀ p ∈ primitiveNodes e, p.2.length ≤ E.primitiveOrder + G.demandOrder ∧
    p.1 ∈ E.usedCalls

/-- Terminal equations sit below the system primitive order and calls. -/
private theorem equation_order_calls (j : Fin m) :
    (E.equation j).primitiveOrder ≤ E.primitiveOrder ∧
    (E.equation j).usedCalls ⊆ E.usedCalls := by
  constructor
  · simp only [Blueprint.TerminalSystem.primitiveOrder]
    exact le_trans
      (Finset.le_sup (f := fun j => Blueprint.TerminalExpression.primitiveOrder (E.equation j))
        (Finset.mem_univ j))
      (le_max_left _ _)
  · simp only [Blueprint.TerminalSystem.usedCalls]
    intro s hs
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hs⟩)

/-- Terminal margins sit below the system primitive order and calls. -/
private theorem margin_order_calls (j : Fin S.marginCount) :
    (E.margin j).primitiveOrder ≤ E.primitiveOrder ∧
    (E.margin j).usedCalls ⊆ E.usedCalls := by
  constructor
  · simp only [Blueprint.TerminalSystem.primitiveOrder]
    exact le_trans
      (Finset.le_sup (f := fun j => Blueprint.TerminalExpression.primitiveOrder (E.margin j))
        (Finset.mem_univ j))
      (le_max_right _ _)
  · simp only [Blueprint.TerminalSystem.usedCalls]
    intro s hs
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hs⟩)

/-- Iterated jet expressions satisfy the global node bounds. -/
private theorem nodes_partialFold (e : Blueprint.TerminalExpression E.call)
    (w : List (Fin (a + n))) (heU : e.usedCalls ⊆ E.usedCalls)
    (heO : e.primitiveOrder ≤ E.primitiveOrder)
    (hw : w.length ≤ G.demandOrder) :
    NodesBounded E G (partialFold e w) := by
  intro p hp
  obtain ⟨hle, hmem⟩ := nodes_bounded _ p hp
  have hO := TerminalOrder.iterated_order e w
  have hC := TerminalOrder.iterated_calls e w
  exact ⟨by omega, heU (hC hmem)⟩

/-- Old-coordinate embedding into the common enlarged space. -/
private def embOldMid (i : Fin (a + n)) : Fin (midDim E G C) :=
  Fin.castAdd (branchAdded E G C) (Fin.castAdd extra i)

/-- Old affine-exponential coefficients remapped by fiber sums. -/
private def remapOldCoeff (cf : Blueprint.Space (a + n)) :
    Blueprint.Space (midDim E G C) :=
  fun j' => ∑ i : Fin (a + n), if embOldMid E G C i = j' then cf i else 0

/-- Remapped coefficients evaluate correctly at lifts. -/
private theorem remapOldCoeff_eval (cf : Blueprint.Space (a + n))
    (x : Blueprint.Space (a + n + extra)) :
    (∑ j' : Fin (midDim E G C), remapOldCoeff E G C cf j' *
      (Fin.append x (branchTuple E G C x)) j') =
    ∑ i : Fin (a + n), cf i * (S.original extra x) i := by
  have key : ∀ j' : Fin (midDim E G C),
      remapOldCoeff E G C cf j' * (Fin.append x (branchTuple E G C x)) j' =
      ∑ i : Fin (a + n),
        (if embOldMid E G C i = j' then
          cf i * (Fin.append x (branchTuple E G C x)) j' else 0) := by
    intro j'
    simp only [remapOldCoeff, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h <;> simp [h]
  simp only [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  -- lift at embedded old coord equals original coord
  show (Fin.append x (branchTuple E G C x)) (embOldMid E G C i) =
    (S.original extra x) i
  simp only [embOldMid, Fin.append_left]
  rfl

namespace SubstOld

/-- Substitute every old primitive node by its corner rewriting (reindexed),
leaving all other constructors in place. Nodes outside the finite demand
rewrite to zero and are excluded by the global node bounds at use sites. -/
private def substOld : Blueprint.TerminalExpression E.call →
    Blueprint.TerminalExpression (combinedCallsFin E G C) :=
  fun e => match e with
  | .constant c => .constant c
  | .coordinate i => .coordinate (embOldMid E G C i)
  | .primitive j_old w =>
      if hU : j_old ∈ E.usedCalls then
        if hW : w ∈ Blueprint.wordsThrough (E.call j_old).argumentCount
            (E.primitiveOrder + G.demandOrder) then
          reindexCorner E G C ⟨j_old, hU⟩
            ((C.rewriting j_old hU).expression w hW)
        else .constant 0
      else .constant 0
  | .affineExponential c a => .affineExponential c (remapOldCoeff E G C a)
  | .rationalPower i q => .rationalPower (embOldMid E G C i) q
  | .add f g => .add (substOld f) (substOld g)
  | .mul f g => .mul (substOld f) (substOld g)
  | .inv f => .inv (substOld f)
  | .analytic a op args => .analytic a op (fun l => substOld (args l))

end SubstOld

namespace SubstEval

/-- Substituted evaluations agree at lifts, under global node bounds. -/
private theorem substOld_eval (e : Blueprint.TerminalExpression E.call)
    (hB : NodesBounded E G e) (x : Blueprint.Space (a + n + extra))
    (hBase : ∀ j : UsedOld E, oldArgs E j x ∈
      (cornerRewriting E G C j).graph.base) :
    (SubstOld.substOld E G C e).eval (Fin.append x (branchTuple E G C x)) =
    e.eval (S.original extra x) := by
  induction e with
  | constant c => rfl
  | coordinate i =>
      show (Fin.append x (branchTuple E G C x))
          (embOldMid E G C i) = (S.original extra x) i
      simp only [embOldMid, Fin.append_left]
      rfl
  | primitive j_old w =>
      have hnode : (⟨j_old, w⟩ : Σ j : Fin E.callCount,
          List (Fin ((E.call j).argumentCount))) ∈
          primitiveNodes (Blueprint.TerminalExpression.primitive j_old w) :=
        List.mem_singleton_self _
      obtain ⟨hlen, hmem⟩ := hB _ hnode
      have hW : w ∈ Blueprint.wordsThrough (E.call j_old).argumentCount
          (E.primitiveOrder + G.demandOrder) :=
        ProjectionJets.wordsThrough_mem w _ hlen
      simp only [SubstOld.substOld, dif_pos hmem, dif_pos hW]
      have hbase := hBase ⟨j_old, hmem⟩
      have hident := (cornerRewriting E G C ⟨j_old, hmem⟩).identity
        (oldArgs E ⟨j_old, hmem⟩ x) hbase w hW
      rw [reindex_eval]
      exact hident.symm
  | affineExponential c a =>
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.eval]
      congr 1
      congr 1
      exact remapOldCoeff_eval E G C a x
  | rationalPower i q =>
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.eval]
      congr 1
      simp only [embOldMid, Fin.append_left]
      rfl
  | add f g ihf ihg =>
      have hfB : NodesBounded E G f :=
        fun p hp => hB p (List.mem_append_left _ hp)
      have hgB : NodesBounded E G g :=
        fun p hp => hB p (List.mem_append_right _ hp)
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.eval, ihf hfB, ihg hgB]
  | mul f g ihf ihg =>
      have hfB : NodesBounded E G f :=
        fun p hp => hB p (List.mem_append_left _ hp)
      have hgB : NodesBounded E G g :=
        fun p hp => hB p (List.mem_append_right _ hp)
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.eval, ihf hfB, ihg hgB]
  | inv f ih =>
      have hfB : NodesBounded E G f := hB
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.eval, ih hfB]
  | analytic a op args ih =>
      have hargsB : ∀ l, NodesBounded E G (args l) := by
        intro l p hp
        apply hB
        simp only [primitiveNodes, List.mem_flatMap]
        exact ⟨l, by simp, hp⟩
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.eval]
      congr 1
      funext l
      exact ih l (hargsB l)

end SubstEval

namespace SubstRegular

/-- Substituted regularity holds at lifts, under global node bounds. -/
private theorem substOld_regular (e : Blueprint.TerminalExpression E.call)
    (hB : NodesBounded E G e) (x : Blueprint.Space (a + n + extra))
    (hBase : ∀ j : UsedOld E, oldArgs E j x ∈
      (cornerRewriting E G C j).graph.base)
    (hR : e.RegularAt (S.original extra x)) :
    (SubstOld.substOld E G C e).RegularAt (Fin.append x (branchTuple E G C x)) := by
  induction e with
  | constant c => trivial
  | coordinate i => trivial
  | primitive j_old w =>
      have hnode : (⟨j_old, w⟩ : Σ j : Fin E.callCount,
          List (Fin ((E.call j).argumentCount))) ∈
          primitiveNodes (Blueprint.TerminalExpression.primitive j_old w) :=
        List.mem_singleton_self _
      obtain ⟨hlen, hmem⟩ := hB _ hnode
      have hW : w ∈ Blueprint.wordsThrough (E.call j_old).argumentCount
          (E.primitiveOrder + G.demandOrder) :=
        ProjectionJets.wordsThrough_mem w _ hlen
      simp only [SubstOld.substOld, dif_pos hmem, dif_pos hW]
      have hbase := hBase ⟨j_old, hmem⟩
      have hreg := (cornerRewriting E G C ⟨j_old, hmem⟩).regular
        (oldArgs E ⟨j_old, hmem⟩ x) hbase w hW
      exact reindex_regular E G C ⟨j_old, hmem⟩ _ x hreg
  | affineExponential c a => trivial
  | rationalPower i q =>
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.RegularAt] at hR ⊢
      have heq : (Fin.append x (branchTuple E G C x)) (embOldMid E G C i) =
          (S.original extra x) i := by
        simp only [embOldMid, Fin.append_left]
        rfl
      rw [heq]
      exact hR
  | add f g ihf ihg =>
      have hfB : NodesBounded E G f :=
        fun p hp => hB p (List.mem_append_left _ hp)
      have hgB : NodesBounded E G g :=
        fun p hp => hB p (List.mem_append_right _ hp)
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.RegularAt] at hR ⊢
      obtain ⟨hfr, hgr⟩ := hR
      exact ⟨ihf hfB hfr, ihg hgB hgr⟩
  | mul f g ihf ihg =>
      have hfB : NodesBounded E G f :=
        fun p hp => hB p (List.mem_append_left _ hp)
      have hgB : NodesBounded E G g :=
        fun p hp => hB p (List.mem_append_right _ hp)
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.RegularAt] at hR ⊢
      obtain ⟨hfr, hgr⟩ := hR
      exact ⟨ihf hfB hfr, ihg hgB hgr⟩
  | inv f ih =>
      have hfB : NodesBounded E G f := hB
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.RegularAt] at hR ⊢
      obtain ⟨hfr, hne⟩ := hR
      refine ⟨ih hfB hfr, ?_⟩
      have heq := SubstEval.substOld_eval E G C f hfB x hBase
      rw [heq]
      exact hne
  | analytic a op args ih =>
      have hargsB : ∀ l, NodesBounded E G (args l) := by
        intro l p hp
        apply hB
        simp only [primitiveNodes, List.mem_flatMap]
        exact ⟨l, by simp, hp⟩
      simp only [SubstOld.substOld, Blueprint.TerminalExpression.RegularAt] at hR ⊢
      obtain ⟨hargsR, hball⟩ := hR
      refine ⟨fun l => ih l (hargsB l) (hargsR l), ?_⟩
      have hagree : ∀ l, (SubstOld.substOld E G C (args l)).eval
          (Fin.append x (branchTuple E G C x)) =
          (args l).eval (S.original extra x) :=
        fun l => SubstEval.substOld_eval E G C (args l) (hargsB l) x hBase
      have heqfun : (fun l => (SubstOld.substOld E G C (args l)).eval
          (Fin.append x (branchTuple E G C x))) =
          (fun l => (args l).eval (S.original extra x)) :=
        funext hagree
      rw [heqfun]
      exact hball

end SubstRegular

namespace PartialFoldJet

open Hilbert16.MatchingSystems.TerminalExpression

/-- Iterated symbolic derivatives stay regular at regular points. -/
private theorem partialFold_regular {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) (w : List (Fin D))
    {x0 : Blueprint.Space D} (h : e.RegularAt x0) :
    (partialFold e w).RegularAt x0 := by
  induction w with
  | nil => simpa [partialFold] using h
  | cons i rest ih =>
      have heq : partialFold e (i :: rest) =
          Hilbert16.MatchingSystems.TerminalExpression.partialDeriv i (partialFold e rest) := rfl
      rw [heq]
      exact regularAt_partialDeriv _ _ ih

/-- Iterated symbolic evals equal independent jets at regular points. -/
private theorem partialFold_eval_jet {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) (w : List (Fin D))
    {x0 : Blueprint.Space D} (h : e.RegularAt x0) :
    (partialFold e w).eval x0 = Blueprint.independentJet w e.eval x0 := by
  induction w generalizing x0 with
  | nil => rfl
  | cons i rest ih =>
      have heqFold : partialFold e (i :: rest) =
          Hilbert16.MatchingSystems.TerminalExpression.partialDeriv i (partialFold e rest) := rfl
      have hFrest : (partialFold e rest).RegularAt x0 :=
        partialFold_regular e rest h
      have hstep := eval_partialDeriv (partialFold e rest) i hFrest
      rw [heqFold, hstep]
      have hev : ∀ᶠ y in nhds x0, e.RegularAt y :=
        eventually_regularAt e h
      have hagree : (partialFold e rest).eval =ᶠ[nhds x0]
          Blueprint.independentJet rest e.eval := by
        filter_upwards [hev] with y hy
        exact ih hy
      -- fderiv congruence via single jet agreement
      have hjet := ProjectionJets.jet_agree [i] _ _ x0 hagree
      simpa [Blueprint.independentJet] using hjet

end PartialFoldJet

namespace JetReduction

/-- Base points where all corner rewritings apply and the generated domain holds. -/
def BaseM (x : Blueprint.Space (a + n + extra)) : Prop :=
  (∀ j : UsedOld E, oldArgs E j x ∈ (cornerRewriting E G C j).graph.base) ∧
    x ∈ G.domain

/-- Base points lie over the terminal domain. -/
private theorem baseM_original_domain (x : Blueprint.Space (a + n + extra))
    (h : BaseM E G C x) : S.original extra x ∈ S.domain := by
  obtain ⟨-, hxG⟩ := h
  have hx : S.original extra x ∈ S.domain ∧
      (∀ e ∈ G.equations, e.RegularAt x) ∧
      (∀ e ∈ G.margins, e.RegularAt x ∧ 0 < e.eval x) := by
    simpa [Blueprint.OpenSystem.Generated.domain] using hxG
  exact hx.1

/-- Small equation jets equal partial-fold evals at regular base points. -/
private theorem smallJet_eq_eval (j : Fin m) (w' : List (Fin (a + n)))
    (x : Blueprint.Space (a + n + extra)) (hM : BaseM E G C x) :
    Blueprint.independentJet w' (E.equation j).eval (S.original extra x) =
      (partialFold (E.equation j) w').eval (S.original extra x) := by
  have hxS := baseM_original_domain E G C x hM
  have hR : (E.equation j).RegularAt (S.original extra x) :=
    E.equation_regular _ hxS j
  exact (PartialFoldJet.partialFold_eval_jet _ _ hR).symm

/-- Small margin jets equal partial-fold evals at regular base points. -/
private theorem smallJet_mg_eval (j : Fin S.marginCount) (w' : List (Fin (a + n)))
    (x : Blueprint.Space (a + n + extra)) (hM : BaseM E G C x) :
    Blueprint.independentJet w' (E.margin j).eval (S.original extra x) =
      (partialFold (E.margin j) w').eval (S.original extra x) := by
  have hxS := baseM_original_domain E G C x hM
  have hR : (E.margin j).RegularAt (S.original extra x) :=
    E.margin_regular _ hxS j
  exact (PartialFoldJet.partialFold_eval_jet _ _ hR).symm

/-- Combined equation jet expression (may still contain rpow/analytic nodes). -/
noncomputable def jetExprCombinedEq (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    Blueprint.TerminalExpression (combinedCallsFin E G C) :=
  if hall : ∀ k ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = k then
    let w' := Classical.choose (@ProjectionJets.jet_comp_old a n m extra S ((E.equation j).eval) w hall)
    SubstOld.substOld E G C (partialFold (E.equation j) w')
  else Blueprint.TerminalExpression.constant 0

/-- Combined margin jet expression (may still contain rpow/analytic nodes). -/
noncomputable def jetExprCombinedMg (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    Blueprint.TerminalExpression (combinedCallsFin E G C) :=
  if hall : ∀ k ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = k then
    let w' := Classical.choose (@ProjectionJets.jet_comp_old a n m extra S ((E.margin j).eval) w hall)
    SubstOld.substOld E G C (partialFold (E.margin j) w')
  else Blueprint.TerminalExpression.constant 0

/-- Combined equation evals equal old big jets on the base. -/
private theorem jetExprCombinedEq_eval (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : BaseM E G C x) :
    (jetExprCombinedEq E G C j w hw).eval (Fin.append x (branchTuple E G C x)) =
      Blueprint.independentJet w (fun y => S.equation (S.original extra y) j) x := by
  have hxS := baseM_original_domain E G C x hM
  have hEqId : ∀ y ∈ S.domain, S.equation y j = (E.equation j).eval y := by
    intro y hy
    have h := E.equation_identity y hy
    simp [h]
  by_cases hall : ∀ k ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = k
  · simp only [jetExprCombinedEq, dif_pos hall]
    set w' := Classical.choose
      (@ProjectionJets.jet_comp_old a n m extra S ((E.equation j).eval) w hall) with hw'def
    obtain ⟨hlen, hfun⟩ :=
      Classical.choose_spec (@ProjectionJets.jet_comp_old a n m extra S ((E.equation j).eval) w hall)
    have hw'len : w'.length ≤ G.demandOrder := hlen ▸ hw
    have heU := (equation_order_calls E j).2
    have heO := (equation_order_calls E j).1
    have hB : NodesBounded E G (partialFold (E.equation j) w') :=
      nodes_partialFold E G _ _ heU heO hw'len
    have hbase : ∀ jj : UsedOld E, oldArgs E jj x ∈ (cornerRewriting E G C jj).graph.base :=
      hM.1
    have hsubst := SubstEval.substOld_eval E G C _ hB x hbase
    have hsmall := smallJet_eq_eval E G C j w' x hM
    have hproj := hfun x
    have hmem : S.original extra x ∈ S.domain := hxS
    have hopen : S.original extra ⁻¹' S.domain ∈ nhds x := by
      have hcont : ContinuousAt (S.original extra) x :=
        (continuous_pi fun _ => continuous_apply _).continuousAt
      exact hcont.preimage_mem_nhds (S.domain_open.mem_nhds hmem)
    have hagree : (fun z => (E.equation j).eval (S.original extra z)) =ᶠ[nhds x]
        (fun y => S.equation (S.original extra y) j) := by
      filter_upwards [hopen] with z hz
      exact (hEqId _ hz).symm
    have hjetEq := ProjectionJets.jet_agree w _ _ x hagree
    -- chain: subst = partialFold = small jet = big E-jet = big S-jet
    rw [hsubst, ← hsmall, ← hproj, hjetEq]
  · simp only [jetExprCombinedEq, dif_neg hall]
    simp only [Blueprint.TerminalExpression.eval]
    push_neg at hall
    obtain ⟨k, hkm, hk⟩ := hall
    have hex : ∃ jj ∈ w, ∀ i : Fin (a + n), Fin.castAdd extra i ≠ jj :=
      ⟨k, hkm, hk⟩
    exact (@ProjectionJets.jet_comp_extra a n m extra S (fun y => S.equation y j) w x hex).symm

/-- Combined equation regularity holds on the base. -/
private theorem jetExprCombinedEq_regular (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : BaseM E G C x) :
    (jetExprCombinedEq E G C j w hw).RegularAt (Fin.append x (branchTuple E G C x)) := by
  have hxS := baseM_original_domain E G C x hM
  by_cases hall : ∀ k ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = k
  · simp only [jetExprCombinedEq, dif_pos hall]
    set w' := Classical.choose
      (@ProjectionJets.jet_comp_old a n m extra S ((E.equation j).eval) w hall) with hw'def
    obtain ⟨hlen, hfun⟩ :=
      Classical.choose_spec (@ProjectionJets.jet_comp_old a n m extra S ((E.equation j).eval) w hall)
    have hw'len : w'.length ≤ G.demandOrder := hlen ▸ hw
    have heU := (equation_order_calls E j).2
    have heO := (equation_order_calls E j).1
    have hB : NodesBounded E G (partialFold (E.equation j) w') :=
      nodes_partialFold E G _ _ heU heO hw'len
    have hbase : ∀ jj : UsedOld E, oldArgs E jj x ∈ (cornerRewriting E G C jj).graph.base :=
      hM.1
    have hRsmall : (partialFold (E.equation j) w').RegularAt (S.original extra x) :=
      PartialFoldJet.partialFold_regular _ _ (E.equation_regular _ hxS j)
    exact SubstRegular.substOld_regular E G C _ hB x hbase hRsmall
  · simp only [jetExprCombinedEq, dif_neg hall]
    trivial

/-- Combined margin evals equal old big jets on the base. -/
private theorem jetExprCombinedMg_eval (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : BaseM E G C x) :
    (jetExprCombinedMg E G C j w hw).eval (Fin.append x (branchTuple E G C x)) =
      Blueprint.independentJet w (fun y => S.margin j (S.original extra y)) x := by
  have hxS := baseM_original_domain E G C x hM
  have hMgId : ∀ y ∈ S.domain, S.margin j y = (E.margin j).eval y := by
    intro y hy
    exact E.margin_identity y hy j
  by_cases hall : ∀ k ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = k
  · simp only [jetExprCombinedMg, dif_pos hall]
    set w' := Classical.choose
      (@ProjectionJets.jet_comp_old a n m extra S ((E.margin j).eval) w hall) with hw'def
    obtain ⟨hlen, hfun⟩ :=
      Classical.choose_spec (@ProjectionJets.jet_comp_old a n m extra S ((E.margin j).eval) w hall)
    have hw'len : w'.length ≤ G.demandOrder := hlen ▸ hw
    have heU : (E.margin j).usedCalls ⊆ E.usedCalls := by
      have h := (margin_order_calls E j).2
      exact h
    have heO : (E.margin j).primitiveOrder ≤ E.primitiveOrder :=
      (margin_order_calls E j).1
    have hB : NodesBounded E G (partialFold (E.margin j) w') :=
      nodes_partialFold E G _ _ heU heO hw'len
    have hbase : ∀ jj : UsedOld E, oldArgs E jj x ∈ (cornerRewriting E G C jj).graph.base :=
      hM.1
    have hsubst := SubstEval.substOld_eval E G C _ hB x hbase
    have hsmall := smallJet_mg_eval E G C j w' x hM
    have hproj := hfun x
    have hmem : S.original extra x ∈ S.domain := hxS
    have hopen : S.original extra ⁻¹' S.domain ∈ nhds x := by
      have hcont : ContinuousAt (S.original extra) x :=
        (continuous_pi fun _ => continuous_apply _).continuousAt
      exact hcont.preimage_mem_nhds (S.domain_open.mem_nhds hmem)
    have hagree : (fun z => (E.margin j).eval (S.original extra z)) =ᶠ[nhds x]
        (fun y => S.margin j (S.original extra y)) := by
      filter_upwards [hopen] with z hz
      exact (hMgId _ hz).symm
    have hjetEq := ProjectionJets.jet_agree w _ _ x hagree
    rw [hsubst, ← hsmall, ← hproj, hjetEq]
  · simp only [jetExprCombinedMg, dif_neg hall]
    simp only [Blueprint.TerminalExpression.eval]
    push_neg at hall
    obtain ⟨k, hkm, hk⟩ := hall
    have hex : ∃ jj ∈ w, ∀ i : Fin (a + n), Fin.castAdd extra i ≠ jj :=
      ⟨k, hkm, hk⟩
    exact (@ProjectionJets.jet_comp_extra a n m extra S (fun y => S.margin j y) w x hex).symm

/-- Combined margin regularity holds on the base. -/
private theorem jetExprCombinedMg_regular (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : BaseM E G C x) :
    (jetExprCombinedMg E G C j w hw).RegularAt (Fin.append x (branchTuple E G C x)) := by
  have hxS := baseM_original_domain E G C x hM
  by_cases hall : ∀ k ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = k
  · simp only [jetExprCombinedMg, dif_pos hall]
    set w' := Classical.choose
      (@ProjectionJets.jet_comp_old a n m extra S ((E.margin j).eval) w hall) with hw'def
    obtain ⟨hlen, hfun⟩ :=
      Classical.choose_spec (@ProjectionJets.jet_comp_old a n m extra S ((E.margin j).eval) w hall)
    have hw'len : w'.length ≤ G.demandOrder := hlen ▸ hw
    have heU : (E.margin j).usedCalls ⊆ E.usedCalls :=
      (margin_order_calls E j).2
    have heO : (E.margin j).primitiveOrder ≤ E.primitiveOrder :=
      (margin_order_calls E j).1
    have hB : NodesBounded E G (partialFold (E.margin j) w') :=
      nodes_partialFold E G _ _ heU heO hw'len
    have hbase : ∀ jj : UsedOld E, oldArgs E jj x ∈ (cornerRewriting E G C jj).graph.base :=
      hM.1
    have hRsmall : (partialFold (E.margin j) w').RegularAt (S.original extra x) :=
      PartialFoldJet.partialFold_regular _ _ (E.margin_regular _ hxS j)
    exact SubstRegular.substOld_regular E G C _ hB x hbase hRsmall
  · simp only [jetExprCombinedMg, dif_neg hall]
    trivial

end JetReduction

namespace RpowElim

/-- All `rationalPower` nodes in a terminal expression (with duplicates). -/
def rpowNodes {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D} :
    Blueprint.TerminalExpression P → List (Fin D × ℚ)
  | .constant _ => []
  | .coordinate _ => []
  | .primitive _ _ => []
  | .affineExponential _ _ => []
  | .rationalPower j q => [(j, q)]
  | .add f g => rpowNodes f ++ rpowNodes g
  | .mul f g => rpowNodes f ++ rpowNodes g
  | .inv f => rpowNodes f
  | .analytic _ _ args => (List.finRange _).flatMap (fun l => rpowNodes (args l))

/-- All big words with length at most the demand order (finite). -/
def allBigWords : Finset (List (Fin (a + n + extra))) := by
  classical
  exact (Finset.range (G.demandOrder + 1)).biUnion fun len =>
    Finset.univ.image (fun f : Fin len → Fin (a + n + extra) => List.ofFn f)

/-- Membership in `allBigWords` bounds length. -/
private theorem allBigWords_mem_length (w : List (Fin (a + n + extra)))
    (h : w ∈ allBigWords G) : w.length ≤ G.demandOrder := by
  simp only [allBigWords, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and] at h
  obtain ⟨len, hn, f, rfl⟩ := h
  simp only [List.length_ofFn]
  omega

/-- All rpow pairs occurring in any combined jet expression. -/
def allRpowPairs : Finset (Fin (midDim E G C) × ℚ) :=
  ((Finset.univ.biUnion fun j : Fin m =>
    (allBigWords G).biUnion fun w =>
      if h : w ∈ allBigWords G then
        (rpowNodes (JetReduction.jetExprCombinedEq E G C j w
          (allBigWords_mem_length G w h))).toFinset
      else ∅) ∪
   (Finset.univ.biUnion fun j : Fin S.marginCount =>
    (allBigWords G).biUnion fun w =>
      if h : w ∈ allBigWords G then
        (rpowNodes (JetReduction.jetExprCombinedMg E G C j w
          (allBigWords_mem_length G w h))).toFinset
      else ∅))

/-- Distinct root bases with denominators from rpow nodes. -/
def rootPairs : Finset (Fin (midDim E G C) × ℕ) :=
  (allRpowPairs E G C).image (fun p => (p.1, p.2.den))

/-- Root index type. -/
abbrev RootIdx : Type :=
  { p : Fin (midDim E G C) × ℕ // p ∈ rootPairs E G C }

instance RootIdx.fintype : Fintype (RootIdx E G C) := by
  unfold RootIdx
  infer_instance

/-- Number of root coordinates. -/
abbrev rd : ℕ :=
  Fintype.card (RootIdx E G C)

/-- Root base coordinate in the mid space. -/
def rootBase : Fin (rd E G C) → Fin (midDim E G C) :=
  fun k => ((Fintype.equivFin (RootIdx E G C)).symm k).1.1

/-- Root exponent denominator (≥ 1). -/
def rootB : Fin (rd E G C) → ℕ :=
  fun k => ((Fintype.equivFin (RootIdx E G C)).symm k).1.2

/-- Denominators are positive. -/
private theorem rootB_pos (k : Fin (rd E G C)) : 1 ≤ rootB E G C k := by
  have hmem : ((Fintype.equivFin (RootIdx E G C)).symm k).1 ∈ rootPairs E G C :=
    ((Fintype.equivFin (RootIdx E G C)).symm k).2
  simp only [rootPairs, Finset.mem_image] at hmem
  obtain ⟨p, hp, heq⟩ := hmem
  have hB : rootB E G C k = p.2.den := by
    simp only [rootB]
    rw [← heq]
  rw [hB]
  exact p.2.pos

/-- Adjoined dimension for rpow stage (branches + roots). -/
abbrev addC_rpow : ℕ :=
  branchAdded E G C + rd E G C

/-- Mid embedding into rpow-enlarged space. -/
def midEmb_rpow : Fin (midDim E G C) ↪ Fin ((a + n + extra) + addC_rpow E G C) :=
  Function.Embedding.trans
    (Function.Embedding.trans finSumFinEquiv.symm.toEmbedding
      ((Function.Embedding.refl _).sumMap
        (Fin.castAddEmb (rd E G C) : Fin (branchAdded E G C) ↪ Fin (branchAdded E G C + rd E G C))))
    finSumFinEquiv.toEmbedding

/-- Root position in the adjoined block. -/
def rootPos_rpow : Fin (rd E G C) ↪ Fin (addC_rpow E G C) :=
  Fin.natAddEmb (branchAdded E G C)

/-- Root values at lifts (positive B-th roots of mid bases). -/
def rootVals (x : Blueprint.Space (a + n + extra)) : Blueprint.Space (rd E G C) :=
  fun k => Real.rpow (Fin.append x (branchTuple E G C x) (rootBase E G C k))
    ((1 : ℝ) / (rootB E G C k))

/-- Rpow-stage lift (old + branches + roots). -/
def liftM_rpow (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space ((a + n + extra) + addC_rpow E G C) :=
  Fin.append x (Fin.append (branchTuple E G C x) (rootVals E G C x))

/-- Fin-indexed Q family for rpow stage (same primitives, larger slots). -/
def Q_rpow : Fin (Fintype.card (CombinedIdx E G C)) →
    Blueprint.PrimitiveCall ((a + n + extra) + addC_rpow E G C) :=
  fun k => ⟨_, (combinedCallsFin E G C k).primitive,
    (combinedCallsFin E G C k).slot.trans (midEmb_rpow E G C)⟩

/-- Lift preserves old coordinates. -/
private theorem liftM_rpow_first (x : Blueprint.Space (a + n + extra))
    (i : Fin (a + n + extra)) :
    liftM_rpow E G C x (Fin.castAdd (addC_rpow E G C) i) = x i := by
  simp [liftM_rpow, Fin.append_left]

/-- Mid embedding computation for old block. -/
private theorem midEmb_rpow_inl (i : Fin (a + n + extra)) :
    midEmb_rpow E G C (Fin.castAdd (branchAdded E G C) i) =
      Fin.castAdd (addC_rpow E G C) i := by
  have h1 : Fin.castAdd (branchAdded E G C) i =
      finSumFinEquiv (Sum.inl i : Fin (a + n + extra) ⊕ Fin (branchAdded E G C)) :=
    (finSumFinEquiv_apply_left _).symm
  have h2 : finSumFinEquiv.symm (Fin.castAdd (branchAdded E G C) i) = Sum.inl i := by
    rw [h1, Equiv.symm_apply_apply]
  simp only [midEmb_rpow, addC_rpow, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, h2]
  exact finSumFinEquiv_apply_left _

/-- Mid embedding computation for branch block. -/
private theorem midEmb_rpow_inr (b : Fin (branchAdded E G C)) :
    midEmb_rpow E G C (Fin.natAdd (a + n + extra) b) =
      Fin.natAdd (a + n + extra) (Fin.castAdd (rd E G C) b) := by
  have h1 : Fin.natAdd (a + n + extra) b =
      finSumFinEquiv (Sum.inr b : Fin (a + n + extra) ⊕ Fin (branchAdded E G C)) :=
    (finSumFinEquiv_apply_right _).symm
  have h2 : finSumFinEquiv.symm (Fin.natAdd (a + n + extra) b) = Sum.inr b := by
    rw [h1, Equiv.symm_apply_apply]
  simp only [midEmb_rpow, addC_rpow, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, h2]
  exact finSumFinEquiv_apply_right _

/-- Lift agrees with mid tuple through the embedding. -/
private theorem liftM_rpow_midEmb (x : Blueprint.Space (a + n + extra))
    (s : Fin (midDim E G C)) :
    liftM_rpow E G C x (midEmb_rpow E G C s) =
      Fin.append x (branchTuple E G C x) s := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (branchAdded E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hs, midEmb_rpow_inl]
      simp only [liftM_rpow, Fin.append_left]
  | inr b =>
      have hs : s = Fin.natAdd (a + n + extra) b := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hs, midEmb_rpow_inr]
      simp only [liftM_rpow, Fin.append_right, Fin.append_left, Fin.append_right]

/-- Root values agree with B-th roots through the lift. -/
private theorem rootVal_rpow (x : Blueprint.Space (a + n + extra))
    (k : Fin (rd E G C)) :
    liftM_rpow E G C x (Fin.natAdd (a + n + extra) (rootPos_rpow E G C k)) =
      Real.rpow (Fin.append x (branchTuple E G C x) (rootBase E G C k))
        ((1 : ℝ) / (rootB E G C k)) := by
  simp only [liftM_rpow, rootPos_rpow, Fin.natAddEmb_apply]
  rw [Fin.append_right]
  have heq : (Fin.append (branchTuple E G C x) (rootVals E G C x))
      (Fin.natAdd (branchAdded E G C) k) = rootVals E G C x k := by
    rw [Fin.append_right]
  rw [heq]
  rfl

/-- Regularity implies positivity at every rpow node. -/
private theorem rpowNodes_regular_pos {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) {x : Blueprint.Space D}
    (h : e.RegularAt x) (p : Fin D × ℚ) (hmem : p ∈ rpowNodes e) :
    0 < x p.1 := by
  induction e with
  | constant c => simp [rpowNodes] at hmem
  | coordinate j => simp [rpowNodes] at hmem
  | primitive j word => simp [rpowNodes] at hmem
  | affineExponential c a => simp [rpowNodes] at hmem
  | rationalPower j q =>
      simp only [rpowNodes, List.mem_singleton] at hmem
      obtain rfl := hmem
      simpa [Blueprint.TerminalExpression.RegularAt] using h
  | add f g ihf ihg =>
      simp only [rpowNodes, List.mem_append] at hmem
      simp only [Blueprint.TerminalExpression.RegularAt] at h
      rcases hmem with hmem | hmem
      · exact ihf h.1 hmem
      · exact ihg h.2 hmem
  | mul f g ihf ihg =>
      simp only [rpowNodes, List.mem_append] at hmem
      simp only [Blueprint.TerminalExpression.RegularAt] at h
      rcases hmem with hmem | hmem
      · exact ihf h.1 hmem
      · exact ihg h.2 hmem
  | inv f ih =>
      simp only [rpowNodes] at hmem
      simp only [Blueprint.TerminalExpression.RegularAt] at h
      exact ih h.1 hmem
  | analytic a op args ih =>
      simp only [rpowNodes, List.mem_flatMap, List.mem_finRange] at hmem
      obtain ⟨l, -, hl⟩ := hmem
      simp only [Blueprint.TerminalExpression.RegularAt] at h
      exact ih l (h.1 l) hl

/-- Every root base is positive on the base. -/
private theorem rootPositive_rpow (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) (k : Fin (rd E G C)) :
    0 < Fin.append x (branchTuple E G C x) (rootBase E G C k) := by
  have hRootMem : ((Fintype.equivFin (RootIdx E G C)).symm k).1 ∈ rootPairs E G C :=
    ((Fintype.equivFin (RootIdx E G C)).symm k).2
  simp only [rootPairs, Finset.mem_image] at hRootMem
  obtain ⟨p, hpAll, heqPair⟩ := hRootMem
  have hBaseEq : rootBase E G C k = p.1 := by
    simp only [rootBase]
    rw [← heqPair]
  have hDenEq : rootB E G C k = p.2.den := by
    simp only [rootB]
    rw [← heqPair]
  simp only [allRpowPairs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset] at hpAll
  rcases hpAll with hpEq | hpMg
  · obtain ⟨j, w, hwmem', hmemIf⟩ := hpEq
    by_cases hwmem : w ∈ allBigWords G
    · have hmemFin : p ∈ (rpowNodes
          (JetReduction.jetExprCombinedEq E G C j w (allBigWords_mem_length G w hwmem))).toFinset := by
        simpa [hwmem, dif_pos hwmem] using hmemIf
      have hmemNode : p ∈ rpowNodes
          (JetReduction.jetExprCombinedEq E G C j w (allBigWords_mem_length G w hwmem)) :=
        List.mem_toFinset.mp hmemFin
      have hreg := JetReduction.jetExprCombinedEq_regular E G C j w
        (allBigWords_mem_length G w hwmem) x hM
      have hpos := rpowNodes_regular_pos _ hreg p hmemNode
      have hgoal : Fin.append x (branchTuple E G C x) (rootBase E G C k) =
          Fin.append x (branchTuple E G C x) p.1 := by rw [hBaseEq]
      rw [hgoal]
      exact hpos
    · exact absurd hwmem' hwmem
  · obtain ⟨j, w, hwmem', hmemIf⟩ := hpMg
    by_cases hwmem : w ∈ allBigWords G
    · have hmemFin : p ∈ (rpowNodes
          (JetReduction.jetExprCombinedMg E G C j w (allBigWords_mem_length G w hwmem))).toFinset := by
        simpa [hwmem, dif_pos hwmem] using hmemIf
      have hmemNode : p ∈ rpowNodes
          (JetReduction.jetExprCombinedMg E G C j w (allBigWords_mem_length G w hwmem)) :=
        List.mem_toFinset.mp hmemFin
      have hreg := JetReduction.jetExprCombinedMg_regular E G C j w
        (allBigWords_mem_length G w hwmem) x hM
      have hpos := rpowNodes_regular_pos _ hreg p hmemNode
      have hgoal : Fin.append x (branchTuple E G C x) (rootBase E G C k) =
          Fin.append x (branchTuple E G C x) p.1 := by rw [hBaseEq]
      rw [hgoal]
      exact hpos
    · exact absurd hwmem' hwmem

/-- Natural power via mul (no rpow nodes). -/
def natPowExpr {Df qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall Df}
    (u : Blueprint.TerminalExpression Q) : ℕ → Blueprint.TerminalExpression Q
  | 0 => .constant 1
  | n + 1 => .mul u (natPowExpr u n)

/-- Integer power via mul/inv (no rpow nodes). -/
def intPowExpr {Df qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall Df}
    (u : Blueprint.TerminalExpression Q) (z : ℤ) : Blueprint.TerminalExpression Q :=
  if 0 ≤ z then natPowExpr u z.natAbs else .inv (natPowExpr u z.natAbs)

/-- Natural powers preserve RpowFree. -/
private theorem natPowExpr_rpowFree {Df qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall Df}
    (u : Blueprint.TerminalExpression Q) (h : RpowFree u) (n : ℕ) :
    RpowFree (natPowExpr u n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h, ih⟩

/-- Integer powers preserve RpowFree. -/
private theorem intPowExpr_rpowFree {Df qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall Df}
    (u : Blueprint.TerminalExpression Q) (h : RpowFree u) (z : ℤ) :
    RpowFree (intPowExpr u z) := by
  simp only [intPowExpr]
  by_cases hz : 0 ≤ z
  · simp only [hz, dif_pos hz]
    exact natPowExpr_rpowFree u h _
  · simp only [hz, dif_neg hz]
    exact natPowExpr_rpowFree u h _

/-- Natural power evals equal pow. -/
private theorem natPowExpr_eval {Df qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall Df}
    (u : Blueprint.TerminalExpression Q) (n : ℕ) (x : Blueprint.Space Df) :
    (natPowExpr u n).eval x = (u.eval x) ^ n := by
  induction n with
  | zero => simp [natPowExpr, Blueprint.TerminalExpression.eval]
  | succ n ih => simp [natPowExpr, Blueprint.TerminalExpression.eval, ih, pow_succ']

/-- Integer power evals equal zpow. -/
private theorem intPowExpr_eval {Df qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall Df}
    (u : Blueprint.TerminalExpression Q) (z : ℤ) (x : Blueprint.Space Df) :
    (intPowExpr u z).eval x = (u.eval x) ^ z := by
  match z with
  | Int.ofNat n =>
      have hz : (0 : ℤ) ≤ Int.ofNat n := by simp
      simp only [intPowExpr, if_pos hz]
      have hnat : (Int.ofNat n).natAbs = n := Int.natAbs_natCast n
      rw [hnat]
      have hpow := natPowExpr_eval u n x
      have hzpow : (u.eval x) ^ (Int.ofNat n) = (u.eval x) ^ n := zpow_natCast _ _
      rw [hzpow]
      exact hpow
  | Int.negSucc n =>
      have hz : ¬ (0 : ℤ) ≤ Int.negSucc n := by simp
      simp only [intPowExpr, if_neg hz]
      have hnat : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [hnat]
      have hpow := natPowExpr_eval u (n + 1) x
      have hzpow : (u.eval x) ^ (Int.negSucc n) = ((u.eval x) ^ (n + 1))⁻¹ :=
        zpow_negSucc _ _
      rw [hzpow, ← hpow]
      simp [Blueprint.TerminalExpression.eval]

/-- Natural powers preserve regularity when base does. -/
private theorem natPowExpr_regular {Df qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall Df}
    (u : Blueprint.TerminalExpression Q) (n : ℕ) {x : Blueprint.Space Df}
    (h : u.RegularAt x) : (natPowExpr u n).RegularAt x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h, ih⟩

/-- Integer powers preserve regularity when base is nonzero. -/
private theorem intPowExpr_regular {Df qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall Df}
    (u : Blueprint.TerminalExpression Q) (z : ℤ) {x : Blueprint.Space Df}
    (h : u.RegularAt x) (hne : u.eval x ≠ 0) : (intPowExpr u z).RegularAt x := by
  simp only [intPowExpr]
  by_cases hz : 0 ≤ z
  · simp only [if_pos hz]
    exact natPowExpr_regular u _ h
  · simp only [if_neg hz]
    have hpos : (natPowExpr u z.natAbs).RegularAt x :=
      natPowExpr_regular u _ h
    refine ⟨hpos, ?_⟩
    have heval := natPowExpr_eval u z.natAbs x
    rw [heval]
    -- (u.eval)^natAbs ≠ 0 since u.eval ≠ 0 (pow_ne_zero)
    exact pow_ne_zero _ hne

/-- Rpow covering: every rpow node has its root in `rootPairs`. -/
def RpowCovered (e : Blueprint.TerminalExpression (combinedCallsFin E G C)) : Prop :=
  ∀ p ∈ rpowNodes e, (p.1, p.2.den) ∈ rootPairs E G C

/-- Find root index for a covered rpow node. -/
noncomputable def rootFor (j0 : Fin (midDim E G C)) (q : ℚ)
    (h : (j0, q.den) ∈ rootPairs E G C) : Fin (rd E G C) :=
  Classical.choose (show ∃ k, rootBase E G C k = j0 ∧ rootB E G C k = q.den from by
    have hIdx : (⟨(j0, q.den), h⟩ : RootIdx E G C) ∈ (Finset.univ : Finset (RootIdx E G C)) :=
      Finset.mem_univ _
    refine ⟨(Fintype.equivFin (RootIdx E G C)) ⟨(j0, q.den), h⟩, ?_, ?_⟩
    · simp only [rootBase]
      rw [Equiv.symm_apply_apply]
    · simp only [rootB]
      rw [Equiv.symm_apply_apply])

/-- Chosen root index has the required base and denominator. -/
private theorem rootFor_spec (j0 : Fin (midDim E G C)) (q : ℚ)
    (h : (j0, q.den) ∈ rootPairs E G C) :
    rootBase E G C (rootFor E G C j0 q h) = j0 ∧
      rootB E G C (rootFor E G C j0 q h) = q.den :=
  Classical.choose_spec (show ∃ k, rootBase E G C k = j0 ∧ rootB E G C k = q.den from by
    have hIdx : (⟨(j0, q.den), h⟩ : RootIdx E G C) ∈ (Finset.univ : Finset (RootIdx E G C)) :=
      Finset.mem_univ _
    refine ⟨(Fintype.equivFin (RootIdx E G C)) ⟨(j0, q.den), h⟩, ?_, ?_⟩
    · simp only [rootBase]
      rw [Equiv.symm_apply_apply]
    · simp only [rootB]
      rw [Equiv.symm_apply_apply])

/-- Q preserves argument counts (same primitives). -/
def Q_rpow_argCount (k : Fin (Fintype.card (CombinedIdx E G C))) :
    (Q_rpow E G C k).argumentCount = (combinedCallsFin E G C k).argumentCount := rfl

/-- Mid affine coefficients remapped by fiber sums. -/
def remapMidCoeff (cf : Blueprint.Space (midDim E G C)) :
    Blueprint.Space ((a + n + extra) + addC_rpow E G C) :=
  fun j' => ∑ s : Fin (midDim E G C), if midEmb_rpow E G C s = j' then cf s else 0

/-- Remapped mid coefficients evaluate correctly at rpow lifts. -/
private theorem remapMidCoeff_eval (cf : Blueprint.Space (midDim E G C))
    (x : Blueprint.Space (a + n + extra)) :
    (∑ j' : Fin ((a + n + extra) + addC_rpow E G C), remapMidCoeff E G C cf j' *
      (liftM_rpow E G C x) j') =
    ∑ s : Fin (midDim E G C), cf s * (Fin.append x (branchTuple E G C x)) s := by
  have key : ∀ j' : Fin ((a + n + extra) + addC_rpow E G C),
      remapMidCoeff E G C cf j' * (liftM_rpow E G C x) j' =
      ∑ s : Fin (midDim E G C),
        (if midEmb_rpow E G C s = j' then
          cf s * (liftM_rpow E G C x) j' else 0) := by
    intro j'
    simp only [remapMidCoeff, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with h <;> simp [h]
  simp only [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  exact liftM_rpow_midEmb E G C x s

/-- Q arguments agree with combined arguments at rpow lifts. -/
private theorem Q_rpow_arguments (k : Fin (Fintype.card (CombinedIdx E G C)))
    (x : Blueprint.Space (a + n + extra))
    (l : Fin ((combinedCallsFin E G C k).argumentCount)) :
    (Q_rpow E G C k).arguments (liftM_rpow E G C x) (Q_rpow_argCount E G C k ▸ l) =
      (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) l := by
  have hQ : (Q_rpow E G C k).arguments (liftM_rpow E G C x) (Q_rpow_argCount E G C k ▸ l) =
      (liftM_rpow E G C x) ((Q_rpow E G C k).slot (Q_rpow_argCount E G C k ▸ l)) := rfl
  have hR : (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) l =
      (Fin.append x (branchTuple E G C x)) ((combinedCallsFin E G C k).slot l) := rfl
  rw [hQ, hR]
  -- Q slot is combined slot via midEmb; transport with rfl is identity:
  have hslot : (Q_rpow E G C k).slot (Q_rpow_argCount E G C k ▸ l) =
      midEmb_rpow E G C ((combinedCallsFin E G C k).slot l) := rfl
  rw [hslot, liftM_rpow_midEmb]

/-- Eliminate rpow nodes to root integer powers (covering required). -/
noncomputable def elimRpow
    (e : Blueprint.TerminalExpression (combinedCallsFin E G C))
    (hcover : RpowCovered E G C e) :
    Blueprint.TerminalExpression (Q_rpow E G C) :=
  match e with
  | .constant c => .constant c
  | .coordinate i => .coordinate (midEmb_rpow E G C i)
  | .primitive j w => .primitive j (Q_rpow_argCount E G C j ▸ w)
  | .affineExponential c a => .affineExponential c (remapMidCoeff E G C a)
  | .rationalPower j q =>
      have hmem : (j, q.den) ∈ rootPairs E G C :=
        hcover (j, q) (List.mem_singleton_self _)
      intPowExpr (.coordinate (Fin.natAdd (a + n + extra)
        (rootPos_rpow E G C (rootFor E G C j q hmem)))) q.num
  | .add f g =>
      .add (elimRpow f (fun p hp => hcover p (by simp [rpowNodes, hp])))
        (elimRpow g (fun p hp => hcover p (by simp [rpowNodes, hp])))
  | .mul f g =>
      .mul (elimRpow f (fun p hp => hcover p (by simp [rpowNodes, hp])))
        (elimRpow g (fun p hp => hcover p (by simp [rpowNodes, hp])))
  | .inv f => .inv (elimRpow f hcover)
  | .analytic a op args =>
      .analytic a op (fun l => elimRpow (args l) (fun p hp => hcover p (by
        simp only [rpowNodes, List.mem_flatMap] at hp ⊢
        exact ⟨l, by simp, hp⟩)))

/-- Eliminated expressions have no rpow nodes. -/
private theorem elimRpow_rpowFree
    (e : Blueprint.TerminalExpression (combinedCallsFin E G C))
    (hcover : RpowCovered E G C e) :
    RpowFree (elimRpow E G C e hcover) := by
  induction e with
  | constant c => trivial
  | coordinate i => trivial
  | primitive j w => trivial
  | affineExponential c a => trivial
  | rationalPower j q =>
      have hmem : (j, q.den) ∈ rootPairs E G C :=
        hcover (j, q) (List.mem_singleton_self _)
      exact intPowExpr_rpowFree
        (.coordinate (Fin.natAdd (a + n + extra)
          (rootPos_rpow E G C (rootFor E G C j q hmem)))) trivial q.num
  | add f g ihf ihg =>
      exact ⟨ihf (fun p hp => hcover p (by simp [rpowNodes, hp])),
        ihg (fun p hp => hcover p (by simp [rpowNodes, hp]))⟩
  | mul f g ihf ihg =>
      exact ⟨ihf (fun p hp => hcover p (by simp [rpowNodes, hp])),
        ihg (fun p hp => hcover p (by simp [rpowNodes, hp]))⟩
  | inv f ih => exact ih hcover
  | analytic a op args ih =>
      exact fun l => ih l (fun p hp => hcover p (by
        simp only [rpowNodes, List.mem_flatMap] at hp ⊢
        exact ⟨l, by simp, hp⟩))

private theorem elimRpow_eval
    (e : Blueprint.TerminalExpression (combinedCallsFin E G C))
    (hcover : RpowCovered E G C e) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hR : e.RegularAt (Fin.append x (branchTuple E G C x))) :
    (elimRpow E G C e hcover).eval (liftM_rpow E G C x) =
      e.eval (Fin.append x (branchTuple E G C x)) := by
  induction e with
  | constant c => rfl
  | coordinate i =>
      show liftM_rpow E G C x (midEmb_rpow E G C i) = _
      exact liftM_rpow_midEmb E G C x i
  | primitive j w =>
      have hargs : (Q_rpow E G C j).arguments (liftM_rpow E G C x) =
          (combinedCallsFin E G C j).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact Q_rpow_arguments E G C j x l
      have hprim : (Q_rpow E G C j).primitive.kernel.transfer =
          (combinedCallsFin E G C j).primitive.kernel.transfer := rfl
      simp only [elimRpow, Blueprint.TerminalExpression.eval, Q_rpow_argCount, hargs, hprim]
  | affineExponential c a =>
      simp only [elimRpow, Blueprint.TerminalExpression.eval]
      congr 1
      congr 1
      exact remapMidCoeff_eval E G C a x
  | rationalPower j q =>
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      simp only [elimRpow, Blueprint.TerminalExpression.eval]
      have hmem : (j, q.den) ∈ rootPairs E G C :=
        hcover (j, q) (List.mem_singleton_self _)
      have hspec := rootFor_spec E G C j q hmem
      have hroot : (liftM_rpow E G C x)
          (Fin.natAdd (a + n + extra)
            (rootPos_rpow E G C (rootFor E G C j q hmem))) =
          Real.rpow (Fin.append x (branchTuple E G C x) j)
            ((1 : ℝ) / (q.den : ℝ)) := by
        rw [rootVal_rpow, hspec.1, hspec.2]
      rw [intPowExpr_eval]
      simp only [Blueprint.TerminalExpression.eval]
      rw [hroot]
      have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
      have ht : (0:ℝ) ≤ Fin.append x (branchTuple E G C x) j := le_of_lt hR
      have hqrw : (q.num : ℝ) / (q.den : ℝ) =
          ((1 : ℝ) / (q.den : ℝ)) * (q.num : ℝ) := by
        rw [div_eq_mul_inv, one_div, mul_comm]
      have h1 : (q : ℝ) = ((1 : ℝ) / (q.den : ℝ)) * (q.num : ℝ) := by
        rw [hq, hqrw]
      rw [h1]
      exact ((Real.rpow_intCast _ _).symm.trans (Real.rpow_mul ht _ _).symm)
  | add f g ihf ihg =>
      have hfcover : RpowCovered E G C f :=
        fun p hp => hcover p (by simp [rpowNodes, hp])
      have hgcover : RpowCovered E G C g :=
        fun p hp => hcover p (by simp [rpowNodes, hp])
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      simp only [elimRpow, Blueprint.TerminalExpression.eval,
        ihf hfcover hR.1, ihg hgcover hR.2]
  | mul f g ihf ihg =>
      have hfcover : RpowCovered E G C f :=
        fun p hp => hcover p (by simp [rpowNodes, hp])
      have hgcover : RpowCovered E G C g :=
        fun p hp => hcover p (by simp [rpowNodes, hp])
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      simp only [elimRpow, Blueprint.TerminalExpression.eval,
        ihf hfcover hR.1, ihg hgcover hR.2]
  | inv f ih =>
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      simp only [elimRpow, Blueprint.TerminalExpression.eval, ih hcover hR.1]
  | analytic a op args ih =>
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      simp only [elimRpow, Blueprint.TerminalExpression.eval]
      congr 1
      funext l
      exact ih l (fun p hp => hcover p (by
        simp only [rpowNodes, List.mem_flatMap] at hp ⊢
        exact ⟨l, by simp, hp⟩)) (hR.1 l)

/-- Eliminated expressions stay regular at rpow lifts of base points. -/
private theorem elimRpow_regular
    (e : Blueprint.TerminalExpression (combinedCallsFin E G C))
    (hcover : RpowCovered E G C e) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hR : e.RegularAt (Fin.append x (branchTuple E G C x))) :
    (elimRpow E G C e hcover).RegularAt (liftM_rpow E G C x) := by
  induction e with
  | constant c =>
      simp only [elimRpow, Blueprint.TerminalExpression.RegularAt]
  | coordinate i =>
      simp only [elimRpow, Blueprint.TerminalExpression.RegularAt]
  | primitive j w =>
      have hargs : (Q_rpow E G C j).arguments (liftM_rpow E G C x) =
          (combinedCallsFin E G C j).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact Q_rpow_arguments E G C j x l
      have hprim : (Q_rpow E G C j).primitive =
          (combinedCallsFin E G C j).primitive := rfl
      simp only [elimRpow, Blueprint.TerminalExpression.RegularAt] at hR ⊢
      rw [hargs, hprim]
      exact hR
  | affineExponential c a =>
      simp only [elimRpow, Blueprint.TerminalExpression.RegularAt]
  | rationalPower j q =>
      have hmem : (j, q.den) ∈ rootPairs E G C :=
        hcover (j, q) (List.mem_singleton_self _)
      have hspec := rootFor_spec E G C j q hmem
      have hpos : 0 < Fin.append x (branchTuple E G C x) j := by
        have h := rootPositive_rpow E G C x hM (rootFor E G C j q hmem)
        rwa [hspec.1] at h
      have hroot : (liftM_rpow E G C x)
          (Fin.natAdd (a + n + extra)
            (rootPos_rpow E G C (rootFor E G C j q hmem))) =
          Real.rpow (Fin.append x (branchTuple E G C x) j)
            ((1 : ℝ) / (q.den : ℝ)) := by
        rw [rootVal_rpow, hspec.1, hspec.2]
      have hne : (liftM_rpow E G C x)
          (Fin.natAdd (a + n + extra)
            (rootPos_rpow E G C (rootFor E G C j q hmem))) ≠ 0 := by
        rw [hroot]
        exact ne_of_gt (Real.rpow_pos_of_pos hpos _)
      simp only [elimRpow]
      exact intPowExpr_regular _ _ trivial hne
  | add f g ihf ihg =>
      have hfcover : RpowCovered E G C f :=
        fun p hp => hcover p (by simp [rpowNodes, hp])
      have hgcover : RpowCovered E G C g :=
        fun p hp => hcover p (by simp [rpowNodes, hp])
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      obtain ⟨hfr, hgr⟩ := hR
      simp only [elimRpow, Blueprint.TerminalExpression.RegularAt]
      exact ⟨ihf hfcover hfr, ihg hgcover hgr⟩
  | mul f g ihf ihg =>
      have hfcover : RpowCovered E G C f :=
        fun p hp => hcover p (by simp [rpowNodes, hp])
      have hgcover : RpowCovered E G C g :=
        fun p hp => hcover p (by simp [rpowNodes, hp])
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      obtain ⟨hfr, hgr⟩ := hR
      simp only [elimRpow, Blueprint.TerminalExpression.RegularAt]
      exact ⟨ihf hfcover hfr, ihg hgcover hgr⟩
  | inv f ih =>
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      obtain ⟨hfr, hne⟩ := hR
      simp only [elimRpow, Blueprint.TerminalExpression.RegularAt]
      refine ⟨ih hcover hfr, ?_⟩
      have heq := elimRpow_eval E G C f hcover x hM hfr
      rw [heq]
      exact hne
  | analytic a op args ih =>
      have hcoverArgs : ∀ l, RpowCovered E G C (args l) :=
        fun l p hp => hcover p (by
          simp only [rpowNodes, List.mem_flatMap] at hp ⊢
          exact ⟨l, by simp, hp⟩)
      simp only [Blueprint.TerminalExpression.RegularAt] at hR
      obtain ⟨hargsR, hball⟩ := hR
      simp only [elimRpow, Blueprint.TerminalExpression.RegularAt]
      refine ⟨fun l => ih l (hcoverArgs l) (hargsR l), ?_⟩
      have hagree : ∀ l, (elimRpow E G C (args l) (hcoverArgs l)).eval
          (liftM_rpow E G C x) =
          (args l).eval (Fin.append x (branchTuple E G C x)) :=
        fun l => elimRpow_eval E G C (args l) (hcoverArgs l) x hM (hargsR l)
      have heqfun : (fun l => (elimRpow E G C (args l) (hcoverArgs l)).eval
          (liftM_rpow E G C x)) =
          (fun l => (args l).eval (Fin.append x (branchTuple E G C x))) :=
        funext hagree
      rw [heqfun]
      exact hball

/-- Every short big word lies in the finite collection. -/
private theorem allBigWords_mem (w : List (Fin (a + n + extra)))
    (h : w.length ≤ G.demandOrder) : w ∈ allBigWords G := by
  simp only [allBigWords, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨w.length, Nat.lt_succ_of_le h, (fun i : Fin w.length => w[i.val]), ?_⟩
  have hof : List.ofFn (fun i : Fin w.length => w[i.val]) = w := List.ofFn_getElem
  simp [hof]

/-- Combined equation jets are covered by the global root table. -/
private theorem jetCoverEq (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    RpowCovered E G C (JetReduction.jetExprCombinedEq E G C j w hw) := by
  intro p hp
  have hwmem : w ∈ allBigWords G := allBigWords_mem G w hw
  have hfin : p ∈ (rpowNodes (JetReduction.jetExprCombinedEq E G C j w
      (allBigWords_mem_length G w hwmem))).toFinset :=
    List.mem_toFinset.mpr hp
  have hall : p ∈ allRpowPairs E G C := by
    simp only [allRpowPairs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    refine Or.inl ⟨j, w, hwmem, ?_⟩
    simpa [dif_pos hwmem] using hfin
  exact Finset.mem_image.mpr ⟨p, hall, rfl⟩

/-- Combined margin jets are covered by the global root table. -/
private theorem jetCoverMg (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    RpowCovered E G C (JetReduction.jetExprCombinedMg E G C j w hw) := by
  intro p hp
  have hwmem : w ∈ allBigWords G := allBigWords_mem G w hw
  have hfin : p ∈ (rpowNodes (JetReduction.jetExprCombinedMg E G C j w
      (allBigWords_mem_length G w hwmem))).toFinset :=
    List.mem_toFinset.mpr hp
  have hall : p ∈ allRpowPairs E G C := by
    simp only [allRpowPairs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    refine Or.inr ⟨j, w, hwmem, ?_⟩
    simpa [dif_pos hwmem] using hfin
  exact Finset.mem_image.mpr ⟨p, hall, rfl⟩

/-- Rpow-free equation jet expression over the root-enlarged family. -/
noncomputable def jetExprEqRpow (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    Blueprint.TerminalExpression (Q_rpow E G C) :=
  elimRpow E G C (JetReduction.jetExprCombinedEq E G C j w hw)
    (jetCoverEq E G C j w hw)

/-- Rpow-free margin jet expression over the root-enlarged family. -/
noncomputable def jetExprMgRpow (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    Blueprint.TerminalExpression (Q_rpow E G C) :=
  elimRpow E G C (JetReduction.jetExprCombinedMg E G C j w hw)
    (jetCoverMg E G C j w hw)

/-- Rpow-free equation jets have no rational powers. -/
private theorem jetExprEqRpow_free (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    RpowFree (jetExprEqRpow E G C j w hw) :=
  elimRpow_rpowFree E G C _ _

/-- Rpow-free margin jets have no rational powers. -/
private theorem jetExprMgRpow_free (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    RpowFree (jetExprMgRpow E G C j w hw) :=
  elimRpow_rpowFree E G C _ _

/-- Rpow-free equation evals equal old big jets on the base. -/
private theorem jetExprEqRpow_eval (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprEqRpow E G C j w hw).eval (liftM_rpow E G C x) =
      Blueprint.independentJet w (fun y => S.equation (S.original extra y) j) x := by
  have hreg := JetReduction.jetExprCombinedEq_regular E G C j w hw x hM
  have heval := JetReduction.jetExprCombinedEq_eval E G C j w hw x hM
  have helim := elimRpow_eval E G C _ (jetCoverEq E G C j w hw) x hM hreg
  simp only [jetExprEqRpow]
  rw [helim]
  exact heval

/-- Rpow-free margin evals equal old big jets on the base. -/
private theorem jetExprMgRpow_eval (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprMgRpow E G C j w hw).eval (liftM_rpow E G C x) =
      Blueprint.independentJet w (fun y => S.margin j (S.original extra y)) x := by
  have hreg := JetReduction.jetExprCombinedMg_regular E G C j w hw x hM
  have heval := JetReduction.jetExprCombinedMg_eval E G C j w hw x hM
  have helim := elimRpow_eval E G C _ (jetCoverMg E G C j w hw) x hM hreg
  simp only [jetExprMgRpow]
  rw [helim]
  exact heval

/-- Rpow-free equation jets stay regular on the base. -/
private theorem jetExprEqRpow_regular (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprEqRpow E G C j w hw).RegularAt (liftM_rpow E G C x) := by
  have hreg := JetReduction.jetExprCombinedEq_regular E G C j w hw x hM
  simp only [jetExprEqRpow]
  exact elimRpow_regular E G C _ _ x hM hreg

/-- Rpow-free margin jets stay regular on the base. -/
private theorem jetExprMgRpow_regular (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprMgRpow E G C j w hw).RegularAt (liftM_rpow E G C x) := by
  have hreg := JetReduction.jetExprCombinedMg_regular E G C j w hw x hM
  simp only [jetExprMgRpow]
  exact elimRpow_regular E G C _ _ x hM hreg


end RpowElim

namespace AnalyticStage

/-- One analytic-node occurrence: operation, rpow-free arguments, freeness proof. -/
structure AnalyticOccData where
  arity : ℕ
  op : Blueprint.BoundedAnalyticOperation arity
  args : Fin arity → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)
  argsFree : ∀ j, RpowFree (args j)

/-- Collect every analytic occurrence in an rpow-free expression. -/
noncomputable def collectAnalytic :
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)) → RpowFree e →
      List (AnalyticOccData E G C)
  | .constant _, _ => []
  | .coordinate _, _ => []
  | .primitive _ _, _ => []
  | .affineExponential _ _, _ => []
  | .rationalPower _ _, h => False.elim h
  | .add f g, h => collectAnalytic f h.1 ++ collectAnalytic g h.2
  | .mul f g, h => collectAnalytic f h.1 ++ collectAnalytic g h.2
  | .inv f, h => collectAnalytic f h
  | .analytic a op args, h =>
      ⟨a, op, args, h⟩ ::
        (List.finRange a).flatMap (fun l => collectAnalytic (args l) (h l))

/-- Every analytic occurrence in every post-rpow jet expression. -/
noncomputable def allAnalyticOccs : List (AnalyticOccData E G C) :=
  (List.finRange m).flatMap (fun j =>
    (RpowElim.allBigWords G).toList.flatMap (fun w =>
      if h : w ∈ RpowElim.allBigWords G then
        collectAnalytic E G C
          (RpowElim.jetExprEqRpow E G C j w (RpowElim.allBigWords_mem_length G w h))
          (RpowElim.jetExprEqRpow_free E G C j w _)
      else [])) ++
  (List.finRange S.marginCount).flatMap (fun j =>
    (RpowElim.allBigWords G).toList.flatMap (fun w =>
      if h : w ∈ RpowElim.allBigWords G then
        collectAnalytic E G C
          (RpowElim.jetExprMgRpow E G C j w (RpowElim.allBigWords_mem_length G w h))
          (RpowElim.jetExprMgRpow_free E G C j w _)
      else []))

/-- Number of analytic occurrences. -/
abbrev occN : ℕ := (allAnalyticOccs E G C).length

/-- Arity of one occurrence. -/
def occArity (i : Fin (occN E G C)) : ℕ :=
  ((allAnalyticOccs E G C).get i).arity

/-- Total analytic-argument slots. -/
abbrev atot : ℕ :=
  Fintype.card (Σ i : Fin (occN E G C), Fin (occArity E G C i))

/-- Argument-block embedding for one occurrence. -/
def occBlock (i : Fin (occN E G C)) :
    Fin (occArity E G C i) ↪ Fin (atot E G C) :=
  ⟨fun l => (Fintype.equivFin _) ⟨i, l⟩, fun l₁ l₂ h => by
    have hsig := (Fintype.equivFin _).injective h
    cases hsig
    rfl⟩

/-- Block positions compute through the sigma equivalence. -/
private theorem occBlock_apply (i : Fin (occN E G C)) (l : Fin (occArity E G C i)) :
    occBlock E G C i l = (Fintype.equivFin _) ⟨i, l⟩ := rfl

/-- Full adjoined dimension: rpow extras plus analytic-argument blocks. -/
abbrev addC_full : ℕ := RpowElim.addC_rpow E G C + atot E G C

/-- Analytic-argument values at a base point. -/
noncomputable def analyticVals (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space (atot E G C) :=
  fun b =>
    let s := (Fintype.equivFin _).symm b
    ((((allAnalyticOccs E G C).get s.1).args s.2).eval (RpowElim.liftM_rpow E G C x))

/-- Full lift: old tuple, rpow extras, analytic-argument values. -/
noncomputable def liftM_full (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space ((a + n + extra) + addC_full E G C) :=
  Fin.append x (Fin.append
    (Fin.append (branchTuple E G C x) (RpowElim.rootVals E G C x))
    (analyticVals E G C x))

/-- Rpow block embedding into the full adjoined block. -/
def embRpowFull : Fin ((a + n + extra) + RpowElim.addC_rpow E G C) ↪
    Fin ((a + n + extra) + addC_full E G C) :=
  Function.Embedding.trans
    (Function.Embedding.trans finSumFinEquiv.symm.toEmbedding
      ((Function.Embedding.refl _).sumMap
        (Fin.castAddEmb (atot E G C))))
    finSumFinEquiv.toEmbedding

/-- Left-block computation for the rpow embedding. -/
private theorem embRpowFull_inl (i : Fin (a + n + extra)) :
    embRpowFull E G C (Fin.castAdd (RpowElim.addC_rpow E G C) i) =
      Fin.castAdd (addC_full E G C) i := by
  have h1 : Fin.castAdd (RpowElim.addC_rpow E G C) i =
      finSumFinEquiv (Sum.inl i :
        Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C)) :=
    (finSumFinEquiv_apply_left _).symm
  have h2 : finSumFinEquiv.symm (Fin.castAdd (RpowElim.addC_rpow E G C) i) =
      Sum.inl i := by
    rw [h1, Equiv.symm_apply_apply]
  simp only [embRpowFull, addC_full, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, h2]
  exact finSumFinEquiv_apply_left _

/-- Right-block computation for the rpow embedding. -/
private theorem embRpowFull_inr (b : Fin (RpowElim.addC_rpow E G C)) :
    embRpowFull E G C (Fin.natAdd (a + n + extra) b) =
      Fin.natAdd (a + n + extra) (Fin.castAdd (atot E G C) b) := by
  have h1 : Fin.natAdd (a + n + extra) b =
      finSumFinEquiv (Sum.inr b :
        Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C)) :=
    (finSumFinEquiv_apply_right _).symm
  have h2 : finSumFinEquiv.symm (Fin.natAdd (a + n + extra) b) = Sum.inr b := by
    rw [h1, Equiv.symm_apply_apply]
  simp only [embRpowFull, addC_full, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, h2]
  exact finSumFinEquiv_apply_right _

/-- Full lifts agree with rpow lifts through the embedding. -/
private theorem liftM_full_embRpow (x : Blueprint.Space (a + n + extra))
    (s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C)) :
    liftM_full E G C x (embRpowFull E G C s) =
      RpowElim.liftM_rpow E G C x s := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C),
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (RpowElim.addC_rpow E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hs, embRpowFull_inl]
      simp only [liftM_full, RpowElim.liftM_rpow, Fin.append_left]
  | inr b =>
      have hs : s = Fin.natAdd (a + n + extra) b := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hs, embRpowFull_inr]
      simp only [liftM_full, RpowElim.liftM_rpow, Fin.append_right,
        Fin.append_left, Fin.append_right]

/-- Full lifts preserve old coordinates. -/
private theorem liftM_full_first (x : Blueprint.Space (a + n + extra))
    (i : Fin (a + n + extra)) :
    liftM_full E G C x (Fin.castAdd (addC_full E G C) i) = x i := by
  simp only [liftM_full, Fin.append_left]

/-- Mid embedding into the full space. -/
def midEmb_full : Fin (midDim E G C) ↪
    Fin ((a + n + extra) + addC_full E G C) :=
  (RpowElim.midEmb_rpow E G C).trans (embRpowFull E G C)

/-- Full lifts agree with mid tuples through the embedding. -/
private theorem midEmbEq_full (x : Blueprint.Space (a + n + extra))
    (s : Fin (midDim E G C)) :
    liftM_full E G C x (midEmb_full E G C s) =
      Fin.append x (branchTuple E G C x) s := by
  simp only [midEmb_full, Function.Embedding.trans_apply]
  rw [liftM_full_embRpow, RpowElim.liftM_rpow_midEmb]

/-- Fin-indexed Q family for the full stage (same primitives, larger slots). -/
def Q_full : Fin (Fintype.card (CombinedIdx E G C)) →
    Blueprint.PrimitiveCall ((a + n + extra) + addC_full E G C) :=
  fun k => ⟨_, (combinedCallsFin E G C k).primitive,
    (combinedCallsFin E G C k).slot.trans (midEmb_full E G C)⟩

/-- Full Q preserves argument counts. -/
def Q_full_argCount (k : Fin (Fintype.card (CombinedIdx E G C))) :
    (Q_full E G C k).argumentCount =
      (combinedCallsFin E G C k).argumentCount := rfl

/-- Full Q arguments agree with combined arguments at full lifts. -/
private theorem Q_full_arguments (k : Fin (Fintype.card (CombinedIdx E G C)))
    (x : Blueprint.Space (a + n + extra))
    (l : Fin ((combinedCallsFin E G C k).argumentCount)) :
    (Q_full E G C k).arguments (liftM_full E G C x) (Q_full_argCount E G C k ▸ l) =
      (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) l := by
  have hQ : (Q_full E G C k).arguments (liftM_full E G C x)
      (Q_full_argCount E G C k ▸ l) =
      (liftM_full E G C x) ((Q_full E G C k).slot (Q_full_argCount E G C k ▸ l)) := rfl
  have hR : (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) l =
      (Fin.append x (branchTuple E G C x)) ((combinedCallsFin E G C k).slot l) := rfl
  rw [hQ, hR]
  have hslot : (Q_full E G C k).slot (Q_full_argCount E G C k ▸ l) =
      midEmb_full E G C ((combinedCallsFin E G C k).slot l) := rfl
  rw [hslot, midEmbEq_full]

/-- Analytic-argument values agree with block coordinates. -/
private theorem analyticVals_block (x : Blueprint.Space (a + n + extra))
    (i : Fin (occN E G C)) (l : Fin (occArity E G C i)) :
    analyticVals E G C x (occBlock E G C i l) =
      (((allAnalyticOccs E G C).get i).args l).eval
        (RpowElim.liftM_rpow E G C x) := by
  unfold analyticVals
  rw [occBlock_apply, Equiv.symm_apply_apply]

/-- Full lifts expose analytic-argument values at block positions. -/
private theorem liftM_full_analytic (x : Blueprint.Space (a + n + extra))
    (i : Fin (occN E G C)) (l : Fin (occArity E G C i)) :
    liftM_full E G C x (Fin.natAdd (a + n + extra)
      (Fin.natAdd (RpowElim.addC_rpow E G C) (occBlock E G C i l))) =
      (((allAnalyticOccs E G C).get i).args l).eval
        (RpowElim.liftM_rpow E G C x) := by
  simp only [liftM_full, Fin.append_right]
  exact analyticVals_block E G C x i l

/-- Remap rpow-stage affine coefficients into the full space by fiber sums. -/
noncomputable def remapFullCoeff
    (cf : Blueprint.Space ((a + n + extra) + RpowElim.addC_rpow E G C)) :
    Blueprint.Space ((a + n + extra) + addC_full E G C) :=
  fun j' => ∑ s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C),
    if embRpowFull E G C s = j' then cf s else 0

/-- Remapped full coefficients evaluate correctly at full lifts. -/
private theorem remapFullCoeff_eval
    (cf : Blueprint.Space ((a + n + extra) + RpowElim.addC_rpow E G C))
    (x : Blueprint.Space (a + n + extra)) :
    (∑ j' : Fin ((a + n + extra) + addC_full E G C),
      remapFullCoeff E G C cf j' * (liftM_full E G C x) j') =
    ∑ s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C),
      cf s * (RpowElim.liftM_rpow E G C x) s := by
  have key : ∀ j' : Fin ((a + n + extra) + addC_full E G C),
      remapFullCoeff E G C cf j' * (liftM_full E G C x) j' =
      ∑ s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C),
        (if embRpowFull E G C s = j' then
          cf s * (liftM_full E G C x) j' else 0) := by
    intro j'
    simp only [remapFullCoeff, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with h <;> simp [h]
  simp only [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  exact liftM_full_embRpow E G C x s

/-- Reindex rpow-stage expressions into the full call family. -/
noncomputable def reindexFull :
    Blueprint.TerminalExpression (RpowElim.Q_rpow E G C) →
    Blueprint.TerminalExpression (Q_full E G C)
  | .constant c => .constant c
  | .coordinate i => .coordinate (embRpowFull E G C i)
  | .primitive k w => .primitive k w
  | .affineExponential c a => .affineExponential c (remapFullCoeff E G C a)
  | .rationalPower i q => .rationalPower (embRpowFull E G C i) q
  | .add f g => .add (reindexFull f) (reindexFull g)
  | .mul f g => .mul (reindexFull f) (reindexFull g)
  | .inv f => .inv (reindexFull f)
  | .analytic a op args => .analytic a op (fun l => reindexFull (args l))

/-- Reindexed evaluations agree with rpow-stage evaluations at full lifts. -/
private theorem reindexFull_eval
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (x : Blueprint.Space (a + n + extra)) :
    (reindexFull E G C e).eval (liftM_full E G C x) =
    e.eval (RpowElim.liftM_rpow E G C x) := by
  induction e with
  | constant c => rfl
  | coordinate i =>
      show liftM_full E G C x (embRpowFull E G C i) = _
      exact liftM_full_embRpow E G C x i
  | primitive k w =>
      have hargs : (Q_full E G C k).arguments (liftM_full E G C x) =
          (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact Q_full_arguments E G C k x l
      have hargsR : (RpowElim.Q_rpow E G C k).arguments (RpowElim.liftM_rpow E G C x) =
          (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact RpowElim.Q_rpow_arguments E G C k x l
      have hprim : (Q_full E G C k).primitive.kernel.transfer =
          (RpowElim.Q_rpow E G C k).primitive.kernel.transfer := rfl
      simp only [reindexFull, Blueprint.TerminalExpression.eval, Q_full_argCount,
        RpowElim.Q_rpow_argCount, hargs, hargsR, hprim]
  | affineExponential c a =>
      simp only [reindexFull, Blueprint.TerminalExpression.eval]
      congr 1
      congr 1
      exact remapFullCoeff_eval E G C a x
  | rationalPower i q =>
      show Real.rpow (liftM_full E G C x (embRpowFull E G C i)) _ =
        Real.rpow (RpowElim.liftM_rpow E G C x i) _
      congr 1
      exact liftM_full_embRpow E G C x i
  | add f g ihf ihg =>
      simp only [reindexFull, Blueprint.TerminalExpression.eval, ihf, ihg]
  | mul f g ihf ihg =>
      simp only [reindexFull, Blueprint.TerminalExpression.eval, ihf, ihg]
  | inv f ih =>
      simp only [reindexFull, Blueprint.TerminalExpression.eval, ih]
  | analytic a op args ih =>
      simp only [reindexFull, Blueprint.TerminalExpression.eval, ih]

/-- Reindexed regularity follows from rpow-stage regularity at full lifts. -/
private theorem reindexFull_regular
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (x : Blueprint.Space (a + n + extra))
    (h : e.RegularAt (RpowElim.liftM_rpow E G C x)) :
    (reindexFull E G C e).RegularAt (liftM_full E G C x) := by
  induction e with
  | constant c => trivial
  | coordinate i => trivial
  | primitive k w =>
      have hargs : (Q_full E G C k).arguments (liftM_full E G C x) =
          (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact Q_full_arguments E G C k x l
      have hargsR : (RpowElim.Q_rpow E G C k).arguments (RpowElim.liftM_rpow E G C x) =
          (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact RpowElim.Q_rpow_arguments E G C k x l
      have hprim : (Q_full E G C k).primitive =
          (RpowElim.Q_rpow E G C k).primitive := rfl
      simp only [reindexFull, Blueprint.TerminalExpression.RegularAt] at h ⊢
      rw [hargsR] at h
      rw [hargs, hprim]
      exact h
  | affineExponential c a => trivial
  | rationalPower i q =>
      simp only [reindexFull, Blueprint.TerminalExpression.RegularAt] at h ⊢
      rw [liftM_full_embRpow E G C x i] at *
      exact h
  | add f g ihf ihg =>
      simp only [reindexFull, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hg⟩ := h
      exact ⟨ihf hf, ihg hg⟩
  | mul f g ihf ihg =>
      simp only [reindexFull, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hg⟩ := h
      exact ⟨ihf hf, ihg hg⟩
  | inv f ih =>
      simp only [reindexFull, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hne⟩ := h
      refine ⟨ih hf, ?_⟩
      have heq := reindexFull_eval E G C f x
      rw [heq]
      exact hne
  | analytic a op args ih =>
      simp only [reindexFull, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hargs, hball⟩ := h
      refine ⟨fun l => ih l (hargs l), ?_⟩
      have hagree : ∀ l, (reindexFull E G C (args l)).eval (liftM_full E G C x) =
          (args l).eval (RpowElim.liftM_rpow E G C x) :=
        fun l => reindexFull_eval E G C (args l) x
      have heqfun : (fun l => (reindexFull E G C (args l)).eval (liftM_full E G C x)) =
          (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)) :=
        funext hagree
      rw [heqfun]
      exact hball

/-- Reindexing preserves rpow-freeness. -/
private theorem reindexFull_rpowFree
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)) (h : RpowFree e) :
    RpowFree (reindexFull E G C e) := by
  induction e with
  | constant c => trivial
  | coordinate i => trivial
  | primitive j w => trivial
  | affineExponential c a => trivial
  | rationalPower j q => exact False.elim h
  | add f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | mul f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | inv f ih => exact ih h
  | analytic a op args ih => exact fun l => ih l (h l)

/-- Root positions in the full adjoined block. -/
def rootPosFull : Fin (RpowElim.rd E G C) ↪ Fin (addC_full E G C) :=
  (RpowElim.rootPos_rpow E G C).trans (Fin.castAddEmb (atot E G C))

/-- Root positions compute through the cast embedding. -/
private theorem rootPosFull_apply (k : Fin (RpowElim.rd E G C)) :
    rootPosFull E G C k =
      Fin.castAdd (atot E G C) (RpowElim.rootPos_rpow E G C k) := by
  simp only [rootPosFull, Function.Embedding.trans_apply, Fin.castAddEmb_apply]

/-- Analytic-block positions in the full adjoined block. -/
def occBlockFull (i : Fin (occN E G C)) :
    Fin (occArity E G C i) ↪ Fin (addC_full E G C) :=
  (occBlock E G C i).trans (Fin.natAddEmb (RpowElim.addC_rpow E G C))

/-- Analytic-block positions compute through the nat-add embedding. -/
private theorem occBlockFull_apply (i : Fin (occN E G C)) (l : Fin (occArity E G C i)) :
    occBlockFull E G C i l =
      Fin.natAdd (RpowElim.addC_rpow E G C) (occBlock E G C i l) := by
  simp only [occBlockFull, Function.Embedding.trans_apply, Fin.natAddEmb_apply]

/-- Occurrence table over the full call family. -/
noncomputable def occEntry (i : Fin (occN E G C)) :
    OccEntry (Q_full E G C) (liftM_full E G C) where
  arity := occArity E G C i
  op := ((allAnalyticOccs E G C).get i).op
  args := fun l => reindexFull E G C (((allAnalyticOccs E G C).get i).args l)
  argsRpowFree := fun l =>
    reindexFull_rpowFree E G C _ (((allAnalyticOccs E G C).get i).argsFree l)
  block := (occBlockFull E G C i).trans (Fin.natAddEmb (a + n + extra))
  blockEq := fun x l => by
    show liftM_full E G C x (Fin.natAdd (a + n + extra) (occBlockFull E G C i l)) = _
    rw [occBlockFull_apply]
    show liftM_full E G C x (Fin.natAdd (a + n + extra)
        (Fin.natAdd (RpowElim.addC_rpow E G C) (occBlock E G C i l))) = _
    rw [liftM_full_analytic E G C x i l, ← reindexFull_eval E G C _ x]

/-- Full equation jet expression over the full call family. -/
noncomputable def jetExprEqFull (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    Blueprint.TerminalExpression (Q_full E G C) :=
  reindexFull E G C (RpowElim.jetExprEqRpow E G C j w hw)

/-- Full margin jet expression over the full call family. -/
noncomputable def jetExprMgFull (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    Blueprint.TerminalExpression (Q_full E G C) :=
  reindexFull E G C (RpowElim.jetExprMgRpow E G C j w hw)

/-- Full equation jets have no rational powers. -/
private theorem jetExprEqFull_free (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    RpowFree (jetExprEqFull E G C j w hw) :=
  reindexFull_rpowFree E G C _ (RpowElim.jetExprEqRpow_free E G C j w hw)

/-- Full margin jets have no rational powers. -/
private theorem jetExprMgFull_free (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    RpowFree (jetExprMgFull E G C j w hw) :=
  reindexFull_rpowFree E G C _ (RpowElim.jetExprMgRpow_free E G C j w hw)

/-- Full equation evals equal old big jets on the base. -/
private theorem jetExprEqFull_eval (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprEqFull E G C j w hw).eval (liftM_full E G C x) =
      Blueprint.independentJet w (fun y => S.equation (S.original extra y) j) x := by
  have he := RpowElim.jetExprEqRpow_eval E G C j w hw x hM
  have hr := reindexFull_eval E G C (RpowElim.jetExprEqRpow E G C j w hw) x
  simp only [jetExprEqFull]
  rw [hr]
  exact he

/-- Full margin evals equal old big jets on the base. -/
private theorem jetExprMgFull_eval (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprMgFull E G C j w hw).eval (liftM_full E G C x) =
      Blueprint.independentJet w (fun y => S.margin j (S.original extra y)) x := by
  have he := RpowElim.jetExprMgRpow_eval E G C j w hw x hM
  have hr := reindexFull_eval E G C (RpowElim.jetExprMgRpow E G C j w hw) x
  simp only [jetExprMgFull]
  rw [hr]
  exact he

/-- Full equation jets stay regular on the base. -/
private theorem jetExprEqFull_regular (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprEqFull E G C j w hw).RegularAt (liftM_full E G C x) := by
  have hreg := RpowElim.jetExprEqRpow_regular E G C j w hw x hM
  simp only [jetExprEqFull]
  exact reindexFull_regular E G C _ x hreg

/-- Full margin jets stay regular on the base. -/
private theorem jetExprMgFull_regular (j : Fin S.marginCount) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprMgFull E G C j w hw).RegularAt (liftM_full E G C x) := by
  have hreg := RpowElim.jetExprMgRpow_regular E G C j w hw x hM
  simp only [jetExprMgFull]
  exact reindexFull_regular E G C _ x hreg

/-- Primitive transport across a call equality (variable hypothesis admits `cases`). -/
private theorem primitive_transport_general {D : ℕ} {P1 P2 : Blueprint.PrimitiveCall D}
    (h : P1 = P2) :
    (congrArg Blueprint.PrimitiveCall.argumentCount h) ▸ P1.primitive = P2.primitive := by
  cases h
  rfl

/-- Argument-tuple transport across a call equality. -/
private theorem args_transport_general {D : ℕ} {P1 P2 : Blueprint.PrimitiveCall D}
    (h : P1 = P2) (f : Blueprint.Space D) :
    (congrArg Blueprint.PrimitiveCall.argumentCount h) ▸ P1.arguments f =
      P2.arguments f := by
  cases h
  rfl

/-- Fin combined calls agree with sigma combined calls at reindexed indices. -/
private theorem combinedCallsFin_reindex (c : CombinedIdx E G C) :
    combinedCallsFin E G C ((Fintype.equivFin (CombinedIdx E G C)) c) =
      combinedCalls E G C c := by
  simp only [combinedCallsFin]
  rw [Equiv.symm_apply_apply]

/-- Subsequence points satisfy the base predicate. -/
private theorem seqBaseM_full (q : ℕ) :
    JetReduction.BaseM E G C (sequence (C.subsequence q)) := by
  refine ⟨fun j => ?_, C.domain q⟩
  exact C.admitted j.1 j.2 q

/-- The finite expression compiler output. -/
noncomputable def compilerData : CompilerData E G C where
  addC := addC_full E G C
  liftM := liftM_full E G C
  liftM_first := fun x i => liftM_full_first E G C x i
  midEmb := midEmb_full E G C
  midEmbEq := fun x i => midEmbEq_full E G C x i
  qn := Fintype.card (CombinedIdx E G C)
  Q := Q_full E G C
  reindex := Fintype.equivFin (CombinedIdx E G C)
  reindex_inj := (Fintype.equivFin _).injective
  reindex_argCount := fun c =>
    congrArg Blueprint.PrimitiveCall.argumentCount
      (combinedCallsFin_reindex E G C c)
  reindex_primitive := fun c =>
    primitive_transport_general (combinedCallsFin_reindex E G C c)
  reindex_args := fun c x => by
    have hcall := combinedCallsFin_reindex E G C c
    have hQargs : (Q_full E G C ((Fintype.equivFin _) c)).arguments
        (liftM_full E G C x) =
        (combinedCallsFin E G C ((Fintype.equivFin _) c)).arguments
          (Fin.append x (branchTuple E G C x)) := by
      funext l
      exact Q_full_arguments E G C _ x l
    rw [hQargs]
    exact args_transport_general hcall _
  BaseM := JetReduction.BaseM E G C
  BaseM_core := fun x h => h
  rd := RpowElim.rd E G C
  rootBase := RpowElim.rootBase E G C
  rootB := RpowElim.rootB E G C
  rootB_pos := fun k => RpowElim.rootB_pos E G C k
  rootPos := rootPosFull E G C
  rootVal := fun x k => by
    have hpos : liftM_full E G C x
        (Fin.natAdd (a + n + extra) (rootPosFull E G C k)) =
        RpowElim.liftM_rpow E G C x (Fin.natAdd (a + n + extra)
          (RpowElim.rootPos_rpow E G C k)) := by
      rw [rootPosFull_apply]
      simp only [liftM_full, RpowElim.liftM_rpow, Fin.append_right, Fin.append_left]
    rw [hpos]
    exact RpowElim.rootVal_rpow E G C x _
  rootPositive := fun x hM k => RpowElim.rootPositive_rpow E G C x hM k
  occN := occN E G C
  occs := fun i => occEntry E G C i
  jetExprEq := fun j w hw => jetExprEqFull E G C j w hw
  jetExprEq_free := fun j w hw => jetExprEqFull_free E G C j w hw
  jetExprEq_reg := fun j w hw x h => jetExprEqFull_regular E G C j w hw x h
  jetExprEq_eval := fun j w hw x h => jetExprEqFull_eval E G C j w hw x h
  jetExprMg := fun j w hw => jetExprMgFull E G C j w hw
  jetExprMg_free := fun j w hw => jetExprMgFull_free E G C j w hw
  jetExprMg_reg := fun j w hw x h => jetExprMgFull_regular E G C j w hw x h
  jetExprMg_eval := fun j w hw x h => jetExprMgFull_eval E G C j w hw x h
  seqBaseM := fun q => seqBaseM_full E G C q

/-- M8: the finite expression compiler exists. -/
theorem compilerStatement_proof : compilerStatement E G C :=
  ⟨compilerData E G C⟩

/-! ## Analytic value stage (J1): path-indexed value coordinates.

Analytic arg-blocks alone would break graph triangularity (cleared-equation
denominators would depend on blocks through nested analytic reps). Value
coordinates, one per analytic occurrence, restore it: cleared equations then
involve only base coordinates, value equations are `w - F(blocks)` with unit
diagonal. Slots are indexed by (jet, word, path) — no arithmetic. -/

/-- Relative paths of analytic nodes (pure syntax).
Tags: 0/1 add sides, 2/3 mul sides, 4 inv, 5/l analytic argument `l`
(two-level: `5` then `l`). -/
noncomputable def pathsOfRel {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D} :
    Blueprint.TerminalExpression Q → Finset (List ℕ)
  | .constant _ => ∅
  | .coordinate _ => ∅
  | .primitive _ _ => ∅
  | .affineExponential _ _ => ∅
  | .rationalPower _ _ => ∅
  | .add f g => (pathsOfRel f).image (List.cons 0) ∪ (pathsOfRel g).image (List.cons 1)
  | .mul f g => (pathsOfRel f).image (List.cons 0) ∪ (pathsOfRel g).image (List.cons 1)
  | .inv f => (pathsOfRel f).image (List.cons 4)
  | .analytic a _ args => {[]} ∪ (Finset.univ.biUnion fun l : Fin a =>
      (pathsOfRel (args l)).image (fun q => l.val :: q))

/-- Subterm at a path (path-following; `none` off-tree).
Tags: 0/1 add/mul sides, 4 inv, raw `l` for analytic argument `l`
(single-level throughout, so structural path induction applies). -/
noncomputable def subtermAt {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D} :
    Blueprint.TerminalExpression Q → List ℕ → Option (Blueprint.TerminalExpression Q)
  | e, [] => some e
  | e, k :: rest =>
      match e with
      | .add f g =>
          if k = 0 then subtermAt f rest else if k = 1 then subtermAt g rest else none
      | .mul f g =>
          if k = 0 then subtermAt f rest else if k = 1 then subtermAt g rest else none
      | .inv f => if k = 4 then subtermAt f rest else none
      | .analytic a _ args =>
          if h : k < a then subtermAt (args ⟨k, h⟩) rest else none
      | _ => none

/-- Analytic-node data at a path (path-following; `none` off-tree or non-node). -/
noncomputable def nodeAt {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D} :
    Blueprint.TerminalExpression Q → List ℕ →
      Option (Σ ar : ℕ, Blueprint.BoundedAnalyticOperation ar ×
        (Fin ar → Blueprint.TerminalExpression Q))
  | e, [] =>
      match e with
      | .analytic a op args => some ⟨a, op, args⟩
      | _ => none
  | e, k :: rest =>
      match e with
      | .add f g =>
          if k = 0 then nodeAt f rest else if k = 1 then nodeAt g rest else none
      | .mul f g =>
          if k = 0 then nodeAt f rest else if k = 1 then nodeAt g rest else none
      | .inv f => if k = 4 then nodeAt f rest else none
      | .analytic a _ args =>
          if h : k < a then nodeAt (args ⟨k, h⟩) rest else none
      | _ => none


/-- Length-bound proof from word membership. -/
private theorem wLenProof {w : List (Fin (a + n + extra))}
    (h : w ∈ RpowElim.allBigWords G) : w.length ≤ G.demandOrder :=
  RpowElim.allBigWords_mem_length G w h

/-- Absolute analytic paths in one equation jet expression. -/
noncomputable def pathsEq (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G }) :
    Finset (List ℕ) :=
  pathsOfRel (RpowElim.jetExprEqRpow E G C j w.1 (wLenProof G w.2))

/-- Absolute analytic paths in one margin jet expression. -/
noncomputable def pathsEqMg (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G }) :
    Finset (List ℕ) :=
  pathsOfRel (RpowElim.jetExprMgRpow E G C j w.1 (wLenProof G w.2))

/-- Value index: jet side, word, analytic-node path. -/
abbrev ValIdx : Type :=
  (Σ j : Fin m, Σ w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G },
    { p : List ℕ // p ∈ pathsEq E G C j w }) ⊕
  (Σ j : Fin S.marginCount,
    Σ w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G },
    { p : List ℕ // p ∈ pathsEqMg E G C j w })

/-- Number of value coordinates. -/
abbrev vtot : ℕ := Fintype.card (ValIdx E G C)

/-- Value slot embedding. -/
def valSlot : ValIdx E G C ↪ Fin (vtot E G C) :=
  (Fintype.equivFin _).toEmbedding

/-- Node data at an equation-jet path (path-following lookup). -/
noncomputable def valDataEq (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) :
    Option (Σ ar : ℕ, Blueprint.BoundedAnalyticOperation ar ×
      (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))) :=
  nodeAt (RpowElim.jetExprEqRpow E G C j w.1 (wLenProof G w.2)) p

/-- Node data at a margin-jet path (path-following lookup). -/
noncomputable def valDataMg (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) :
    Option (Σ ar : ℕ, Blueprint.BoundedAnalyticOperation ar ×
      (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))) :=
  nodeAt (RpowElim.jetExprMgRpow E G C j w.1 (wLenProof G w.2)) p

/-- Analytic-node values at a base point (original-argument evals). -/
noncomputable def valVals (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space (vtot E G C) :=
  fun b =>
    let s := (Fintype.equivFin _).symm b
    match s with
    | Sum.inl ⟨j, w, ⟨p, _⟩⟩ =>
        (((valDataEq E G C j w p).map (fun d =>
          d.2.1.value (fun l => (d.2.2 l).eval (RpowElim.liftM_rpow E G C x)))).getD 0)
    | Sum.inr ⟨j, w, ⟨p, _⟩⟩ =>
        (((valDataMg E G C j w p).map (fun d =>
          d.2.1.value (fun l => (d.2.2 l).eval (RpowElim.liftM_rpow E G C x)))).getD 0)

/-- Arity at a value slot (getD default, rewritten by lookup correctness). -/
noncomputable def arityV (v : ValIdx E G C) : ℕ :=
  match v with
  | Sum.inl ⟨j, w, ⟨p, _⟩⟩ => ((valDataEq E G C j w p).map (fun d => d.1)).getD 0
  | Sum.inr ⟨j, w, ⟨p, _⟩⟩ => ((valDataMg E G C j w p).map (fun d => d.1)).getD 0

/-- Analytic-node depth of a value slot: the length of its occurrence path.
Nested analytic arguments sit at strictly extending paths, hence strictly
greater depth. -/
noncomputable def valDepth (v : ValIdx E G C) : ℕ :=
  match v with
  | Sum.inl ⟨_, _, ⟨p, _⟩⟩ => p.length
  | Sum.inr ⟨_, _, ⟨p, _⟩⟩ => p.length

/-- Total value-stage analytic-argument slots. -/
abbrev atotV : ℕ :=
  Fintype.card (Σ v : ValIdx E G C, Fin (arityV E G C v))

/-- Value-stage argument-block embedding. -/
def occBlockV (v : ValIdx E G C) :
    Fin (arityV E G C v) ↪ Fin (atotV E G C) :=
  ⟨fun l => (Fintype.equivFin _) ⟨v, l⟩, fun l₁ l₂ h => by
    have hsig := (Fintype.equivFin _).injective h
    cases hsig
    rfl⟩

/-- Block positions compute through the sigma equivalence. -/
theorem occBlockV_apply (v : ValIdx E G C) (l : Fin (arityV E G C v)) :
    occBlockV E G C v l = (Fintype.equivFin _) ⟨v, l⟩ := rfl

/-- Option map/getD computation. -/
private theorem Option_map_getD_some {α β : Type} (f : α → β) (a : α) (d : β) :
    ((some a).map f).getD d = f a := rfl

/-- Value-stage analytic arguments at a base point. -/
noncomputable def valArgV (v : ValIdx E G C) (l : Fin (arityV E G C v)) :
    Blueprint.TerminalExpression (RpowElim.Q_rpow E G C) :=
  match v with
  | Sum.inl ⟨j, w, ⟨p, _⟩⟩ =>
      match h : (valDataEq E G C j w p) with
      | some ⟨ar, op, args⟩ =>
          args (Fin.cast (by simp only [arityV, h, Option_map_getD_some]) l)
      | none => .constant 0
  | Sum.inr ⟨j, w, ⟨p, _⟩⟩ =>
      match h : (valDataMg E G C j w p) with
      | some ⟨ar, op, args⟩ =>
          args (Fin.cast (by simp only [arityV, h, Option_map_getD_some]) l)
      | none => .constant 0

/-- Value-stage analytic-argument values at a base point. -/
noncomputable def analyticValsV (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space (atotV E G C) :=
  fun b =>
    let s := (Fintype.equivFin _).symm b
    ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x))

/-- Value-stage block agreement. -/
private theorem analyticValsV_block (x : Blueprint.Space (a + n + extra))
    (v : ValIdx E G C) (l : Fin (arityV E G C v)) :
    analyticValsV E G C x (occBlockV E G C v l) =
      ((valArgV E G C v l).eval (RpowElim.liftM_rpow E G C x)) := by
  unfold analyticValsV
  rw [occBlockV_apply, Equiv.symm_apply_apply]

/-- Full stage-2 adjoined dimension: branches, roots, value-stage blocks, values
(right-nested so sum-map embeddings match definitionally). -/
abbrev addC_full2 : ℕ :=
  branchAdded E G C + (RpowElim.rd E G C + (atotV E G C + vtot E G C))

/-- Stage-2 lift: old tuple, branches, roots, value-stage blocks, values. -/
noncomputable def liftM_full2 (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space ((a + n + extra) + addC_full2 E G C) :=
  Fin.append x (Fin.append (branchTuple E G C x)
    (Fin.append (RpowElim.rootVals E G C x)
      (Fin.append (analyticValsV E G C x) (valVals E G C x))))

/-- Stage-2 lifts preserve old coordinates. -/
private theorem liftM_full2_first (x : Blueprint.Space (a + n + extra))
    (i : Fin (a + n + extra)) :
    liftM_full2 E G C x (Fin.castAdd (addC_full2 E G C) i) = x i := by
  simp only [liftM_full2, Fin.append_left]

/-- Mid embedding into the stage-2 space. -/
def midEmb_full2 : Fin (midDim E G C) ↪
    Fin ((a + n + extra) + addC_full2 E G C) :=
  Function.Embedding.trans
    (Function.Embedding.trans finSumFinEquiv.symm.toEmbedding
      ((Function.Embedding.refl _).sumMap
        (Fin.castAddEmb (RpowElim.rd E G C + (atotV E G C + vtot E G C)))))
    finSumFinEquiv.toEmbedding

/-- Mid embedding computation for old block at stage 2. -/
private theorem midEmb_full2_inl (i : Fin (a + n + extra)) :
    midEmb_full2 E G C (Fin.castAdd (branchAdded E G C) i) =
      Fin.castAdd (addC_full2 E G C) i := by
  have h1 : Fin.castAdd (branchAdded E G C) i =
      finSumFinEquiv (Sum.inl i : Fin (a + n + extra) ⊕ Fin (branchAdded E G C)) :=
    (finSumFinEquiv_apply_left _).symm
  have h2 : finSumFinEquiv.symm (Fin.castAdd (branchAdded E G C) i) = Sum.inl i := by
    rw [h1, Equiv.symm_apply_apply]
  simp only [midEmb_full2, addC_full2, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, h2]
  exact finSumFinEquiv_apply_left _

/-- Mid embedding computation for branch block at stage 2. -/
private theorem midEmb_full2_inr (b : Fin (branchAdded E G C)) :
    midEmb_full2 E G C (Fin.natAdd (a + n + extra) b) =
      Fin.natAdd (a + n + extra)
        (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) := by
  have h1 : Fin.natAdd (a + n + extra) b =
      finSumFinEquiv (Sum.inr b : Fin (a + n + extra) ⊕ Fin (branchAdded E G C)) :=
    (finSumFinEquiv_apply_right _).symm
  have h2 : finSumFinEquiv.symm (Fin.natAdd (a + n + extra) b) = Sum.inr b := by
    rw [h1, Equiv.symm_apply_apply]
  simp only [midEmb_full2, addC_full2, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, h2]
  exact finSumFinEquiv_apply_right _

/-- Stage-2 lifts agree with mid tuples through the embedding. -/
private theorem midEmbEq_full2 (x : Blueprint.Space (a + n + extra))
    (s : Fin (midDim E G C)) :
    liftM_full2 E G C x (midEmb_full2 E G C s) =
      Fin.append x (branchTuple E G C x) s := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (branchAdded E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hs, midEmb_full2_inl]
      simp only [liftM_full2, Fin.append_left]
  | inr b =>
      have hs : s = Fin.natAdd (a + n + extra) b := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hs, midEmb_full2_inr]
      simp only [liftM_full2, Fin.append_right, Fin.append_left, Fin.append_right]

/-- Fin-indexed Q family for stage 2 (same primitives, larger slots). -/
def Q_full2 : Fin (Fintype.card (CombinedIdx E G C)) →
    Blueprint.PrimitiveCall ((a + n + extra) + addC_full2 E G C) :=
  fun k => ⟨_, (combinedCallsFin E G C k).primitive,
    (combinedCallsFin E G C k).slot.trans (midEmb_full2 E G C)⟩

/-- Stage-2 Q preserves argument counts. -/
def Q_full2_argCount (k : Fin (Fintype.card (CombinedIdx E G C))) :
    (Q_full2 E G C k).argumentCount =
      (combinedCallsFin E G C k).argumentCount := rfl

/-- Stage-2 Q arguments agree with combined arguments at stage-2 lifts. -/
private theorem Q_full2_arguments (k : Fin (Fintype.card (CombinedIdx E G C)))
    (x : Blueprint.Space (a + n + extra))
    (l : Fin ((combinedCallsFin E G C k).argumentCount)) :
    (Q_full2 E G C k).arguments (liftM_full2 E G C x) (Q_full2_argCount E G C k ▸ l) =
      (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) l := by
  have hQ : (Q_full2 E G C k).arguments (liftM_full2 E G C x)
      (Q_full2_argCount E G C k ▸ l) =
      (liftM_full2 E G C x) ((Q_full2 E G C k).slot (Q_full2_argCount E G C k ▸ l)) := rfl
  have hR : (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) l =
      (Fin.append x (branchTuple E G C x)) ((combinedCallsFin E G C k).slot l) := rfl
  rw [hQ, hR]
  have hslot : (Q_full2 E G C k).slot (Q_full2_argCount E G C k ▸ l) =
      midEmb_full2 E G C ((combinedCallsFin E G C k).slot l) := rfl
  rw [hslot, midEmbEq_full2]

/-- Root positions in the stage-2 adjoined block. -/
def rootPosFull2 : Fin (RpowElim.rd E G C) ↪ Fin (addC_full2 E G C) :=
  (Fin.castAddEmb (atotV E G C + vtot E G C)).trans
    (Fin.natAddEmb (branchAdded E G C))

/-- Root positions compute. -/
private theorem rootPosFull2_apply (k : Fin (RpowElim.rd E G C)) :
    rootPosFull2 E G C k =
      Fin.natAdd (branchAdded E G C)
        (Fin.castAdd (atotV E G C + vtot E G C) k) := by
  simp only [rootPosFull2, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]

/-- Value positions in the stage-2 adjoined block. -/
def valPosV : ValIdx E G C ↪ Fin (addC_full2 E G C) :=
  (valSlot E G C).trans
    ((Fin.natAddEmb (atotV E G C)).trans
      ((Fin.natAddEmb (RpowElim.rd E G C)).trans
        (Fin.natAddEmb (branchAdded E G C))))

/-- Value positions compute. -/
theorem valPosV_apply (v : ValIdx E G C) :
    valPosV E G C v =
      Fin.natAdd (branchAdded E G C) (Fin.natAdd (RpowElim.rd E G C)
        (Fin.natAdd (atotV E G C) (valSlot E G C v))) := by
  simp only [valPosV, Function.Embedding.trans_apply, Fin.natAddEmb_apply]

/-- Value-stage block positions in the stage-2 adjoined block. -/
def occBlockFull2 (v : ValIdx E G C) :
    Fin (arityV E G C v) ↪ Fin (addC_full2 E G C) :=
  (occBlockV E G C v).trans
    ((Fin.castAddEmb (vtot E G C)).trans
      ((Fin.natAddEmb (RpowElim.rd E G C)).trans
        (Fin.natAddEmb (branchAdded E G C))))

/-- Value-stage block positions compute. -/
private theorem occBlockFull2_apply (v : ValIdx E G C) (l : Fin (arityV E G C v)) :
    occBlockFull2 E G C v l =
      Fin.natAdd (branchAdded E G C) (Fin.natAdd (RpowElim.rd E G C)
        (Fin.castAdd (vtot E G C) (occBlockV E G C v l))) := by
  simp only [occBlockFull2, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]

/-- Stage-2 lifts expose value-stage block values. -/
private theorem liftM_full2_analytic (x : Blueprint.Space (a + n + extra))
    (v : ValIdx E G C) (l : Fin (arityV E G C v)) :
    liftM_full2 E G C x (Fin.natAdd (a + n + extra) (occBlockFull2 E G C v l)) =
      ((valArgV E G C v l).eval (RpowElim.liftM_rpow E G C x)) := by
  rw [occBlockFull2_apply]
  simp only [liftM_full2, Fin.append_right, Fin.append_left]
  exact analyticValsV_block E G C x v l

/-- Stage-2 lifts expose values at value positions. -/
private theorem liftM_full2_val (x : Blueprint.Space (a + n + extra))
    (v : ValIdx E G C) :
    liftM_full2 E G C x (Fin.natAdd (a + n + extra) (valPosV E G C v)) =
      valVals E G C x (valSlot E G C v) := by
  rw [valPosV_apply]
  simp only [liftM_full2, Fin.append_right]

/-- Rpow-extra embedding into the stage-2 adjoined block. -/
def embRpowExtra2 : Fin (RpowElim.addC_rpow E G C) → Fin (addC_full2 E G C) :=
  fun t => Sum.elim
    (fun b => Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)
    (fun u => Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) u))
    (finSumFinEquiv.symm t)

/-- Rpow-extra embedding computation for branch block. -/
theorem embRpowExtra2_inl (b : Fin (branchAdded E G C)) :
    embRpowExtra2 E G C (Fin.castAdd (RpowElim.rd E G C) b) =
      Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b := by
  have h2 : finSumFinEquiv.symm (Fin.castAdd (RpowElim.rd E G C) b) =
      (Sum.inl b : Fin (branchAdded E G C) ⊕ Fin (RpowElim.rd E G C)) := by
    have h1 : Fin.castAdd (RpowElim.rd E G C) b =
        finSumFinEquiv (Sum.inl b : Fin (branchAdded E G C) ⊕ Fin (RpowElim.rd E G C)) :=
      (finSumFinEquiv_apply_left _).symm
    rw [h1, Equiv.symm_apply_apply]
  simp only [embRpowExtra2, h2, Sum.elim_inl]

/-- Rpow-extra embedding computation for root block. -/
theorem embRpowExtra2_inr (u : Fin (RpowElim.rd E G C)) :
    embRpowExtra2 E G C (Fin.natAdd (branchAdded E G C) u) =
      Fin.natAdd (branchAdded E G C) (Fin.castAdd (atotV E G C + vtot E G C) u) := by
  have h2 : finSumFinEquiv.symm (Fin.natAdd (branchAdded E G C) u) =
      (Sum.inr u : Fin (branchAdded E G C) ⊕ Fin (RpowElim.rd E G C)) := by
    have h1 : Fin.natAdd (branchAdded E G C) u =
        finSumFinEquiv (Sum.inr u : Fin (branchAdded E G C) ⊕ Fin (RpowElim.rd E G C)) :=
      (finSumFinEquiv_apply_right _).symm
    rw [h1, Equiv.symm_apply_apply]
  simp only [embRpowExtra2, h2, Sum.elim_inr]

/-- Stage-2 lifts agree with rpow lifts on the rpow-extra block. -/
private theorem liftM_full2_embRpowExtra2 (x : Blueprint.Space (a + n + extra))
    (t : Fin (RpowElim.addC_rpow E G C)) :
    liftM_full2 E G C x (Fin.natAdd (a + n + extra) (embRpowExtra2 E G C t)) =
      RpowElim.liftM_rpow E G C x (Fin.natAdd (a + n + extra) t) := by
  obtain ⟨s, hs⟩ : ∃ s : Fin (branchAdded E G C) ⊕ Fin (RpowElim.rd E G C),
      finSumFinEquiv s = t :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases s with
  | inl b =>
      have ht : t = Fin.castAdd (RpowElim.rd E G C) b := by
        rw [← hs]
        exact finSumFinEquiv_apply_left _
      rw [ht, embRpowExtra2_inl]
      simp only [liftM_full2, RpowElim.liftM_rpow, Fin.append_right,
        Fin.append_left, Fin.append_right]
  | inr u =>
      have ht : t = Fin.natAdd (branchAdded E G C) u := by
        rw [← hs]
        exact finSumFinEquiv_apply_right _
      rw [ht, embRpowExtra2_inr]
      simp only [liftM_full2, RpowElim.liftM_rpow, Fin.append_right,
        Fin.append_left, Fin.append_right]

/-- Rpow-space embedding into the stage-2 space (plain map for reindexing). -/
def embRpowFull2 : Fin ((a + n + extra) + RpowElim.addC_rpow E G C) →
    Fin ((a + n + extra) + addC_full2 E G C) :=
  fun s => match finSumFinEquiv.symm s with
    | Sum.inl i => Fin.castAdd (addC_full2 E G C) i
    | Sum.inr t => Fin.natAdd (a + n + extra) (embRpowExtra2 E G C t)

/-- Rpow-space embedding computation for old block. -/
theorem embRpowFull2_inl (i : Fin (a + n + extra)) :
    embRpowFull2 E G C (Fin.castAdd (RpowElim.addC_rpow E G C) i) =
      Fin.castAdd (addC_full2 E G C) i := by
  have h2 : finSumFinEquiv.symm (Fin.castAdd (RpowElim.addC_rpow E G C) i) =
      (Sum.inl i : Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C)) := by
    have h1 : Fin.castAdd (RpowElim.addC_rpow E G C) i =
        finSumFinEquiv (Sum.inl i :
          Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C)) :=
      (finSumFinEquiv_apply_left _).symm
    rw [h1, Equiv.symm_apply_apply]
  unfold embRpowFull2
  rw [h2]

/-- Rpow-space embedding computation for extra block. -/
theorem embRpowFull2_inr (t : Fin (RpowElim.addC_rpow E G C)) :
    embRpowFull2 E G C (Fin.natAdd (a + n + extra) t) =
      Fin.natAdd (a + n + extra) (embRpowExtra2 E G C t) := by
  have h2 : finSumFinEquiv.symm (Fin.natAdd (a + n + extra) t) =
      (Sum.inr t : Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C)) := by
    have h1 : Fin.natAdd (a + n + extra) t =
        finSumFinEquiv (Sum.inr t :
          Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C)) :=
      (finSumFinEquiv_apply_right _).symm
    rw [h1, Equiv.symm_apply_apply]
  unfold embRpowFull2
  rw [h2]

/-- Stage-2 lifts agree with rpow lifts through the embedding. -/
private theorem liftM_full2_embRpowFull2 (x : Blueprint.Space (a + n + extra))
    (s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C)) :
    liftM_full2 E G C x (embRpowFull2 E G C s) =
      RpowElim.liftM_rpow E G C x s := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C),
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (RpowElim.addC_rpow E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hs, embRpowFull2_inl]
      simp only [liftM_full2, RpowElim.liftM_rpow, Fin.append_left]
  | inr t =>
      have hs : s = Fin.natAdd (a + n + extra) t := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hs, embRpowFull2_inr, liftM_full2_embRpowExtra2]

/-- Remap rpow-stage affine coefficients into stage 2 by fiber sums. -/
noncomputable def remapFullCoeff2
    (cf : Blueprint.Space ((a + n + extra) + RpowElim.addC_rpow E G C)) :
    Blueprint.Space ((a + n + extra) + addC_full2 E G C) :=
  fun j' => ∑ s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C),
    if embRpowFull2 E G C s = j' then cf s else 0

/-- Remapped stage-2 coefficients evaluate correctly at stage-2 lifts. -/
private theorem remapFullCoeff2_eval
    (cf : Blueprint.Space ((a + n + extra) + RpowElim.addC_rpow E G C))
    (x : Blueprint.Space (a + n + extra)) :
    (∑ j' : Fin ((a + n + extra) + addC_full2 E G C),
      remapFullCoeff2 E G C cf j' * (liftM_full2 E G C x) j') =
    ∑ s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C),
      cf s * (RpowElim.liftM_rpow E G C x) s := by
  have key : ∀ j' : Fin ((a + n + extra) + addC_full2 E G C),
      remapFullCoeff2 E G C cf j' * (liftM_full2 E G C x) j' =
      ∑ s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C),
        (if embRpowFull2 E G C s = j' then
          cf s * (liftM_full2 E G C x) j' else 0) := by
    intro j'
    simp only [remapFullCoeff2, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with h <;> simp [h]
  simp only [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  exact liftM_full2_embRpowFull2 E G C x s

/-- Path lookup agrees with direct lookup at the pointed subterm. -/
private theorem nodeAt_correct {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top e : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (h : subtermAt top pre = some e) :
    nodeAt top pre = nodeAt e [] := by
  induction pre generalizing e top with
  | nil =>
      simp only [subtermAt] at h
      have he : top = e := by simpa using h
      subst he
      rfl
  | cons k rest ih =>
      cases top with
      | constant c => simp [subtermAt] at h
      | coordinate j => simp [subtermAt] at h
      | primitive j w => simp [subtermAt] at h
      | affineExponential c a => simp [subtermAt] at h
      | rationalPower j q => simp [subtermAt] at h
      | add f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at h
            simp [nodeAt]
            exact ih _ _ h
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at h
              simp [nodeAt]
              exact ih _ _ h
            · simp [subtermAt, h0, h1] at h
      | mul f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at h
            simp [nodeAt]
            exact ih _ _ h
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at h
              simp [nodeAt]
              exact ih _ _ h
            · simp [subtermAt, h0, h1] at h
      | inv f =>
          by_cases h0 : k = 4
          · subst h0
            simp [subtermAt] at h
            simp [nodeAt]
            exact ih _ _ h
          · simp [subtermAt, h0] at h
      | analytic a op args =>
          by_cases hl : k < a
          · simp [subtermAt, hl] at h
            simp [nodeAt, hl]
            exact ih _ _ h
          · simp [subtermAt, hl] at h

/-- A traversed analytic-node path lies in the collected path set. -/
private theorem pathMem {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (a : ℕ) (op : Blueprint.BoundedAnalyticOperation a)
    (args : Fin a → Blueprint.TerminalExpression Q)
    (h : subtermAt top pre =
      some (Blueprint.TerminalExpression.analytic a op args)) :
    pre ∈ pathsOfRel top := by
  induction pre generalizing top with
  | nil =>
      simp only [subtermAt] at h
      have he : top = Blueprint.TerminalExpression.analytic a op args := by simpa using h
      subst he
      simp only [pathsOfRel]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  | cons k rest ih =>
      cases top with
      | constant c => simp [subtermAt] at h
      | coordinate j => simp [subtermAt] at h
      | primitive j w => simp [subtermAt] at h
      | affineExponential c a => simp [subtermAt] at h
      | rationalPower j q => simp [subtermAt] at h
      | add f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at h
            have hr := ih _ h
            simp only [pathsOfRel]
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨rest, hr, rfl⟩)
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at h
              have hr := ih _ h
              simp only [pathsOfRel]
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨rest, hr, rfl⟩)
            · simp [subtermAt, h0, h1] at h
      | mul f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at h
            have hr := ih _ h
            simp only [pathsOfRel]
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨rest, hr, rfl⟩)
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at h
              have hr := ih _ h
              simp only [pathsOfRel]
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨rest, hr, rfl⟩)
            · simp [subtermAt, h0, h1] at h
      | inv f =>
          by_cases h0 : k = 4
          · subst h0
            simp [subtermAt] at h
            have hr := ih _ h
            simp only [pathsOfRel]
            exact Finset.mem_image.mpr ⟨rest, hr, rfl⟩
          · simp [subtermAt, h0] at h
      | analytic a' op' args' =>
          by_cases hl : k < a'
          · simp [subtermAt, hl] at h
            have hr := ih _ h
            simp only [pathsOfRel]
            refine Finset.mem_union_right _ ?_
            refine Finset.mem_biUnion.mpr ⟨⟨k, hl⟩, Finset.mem_univ _, ?_⟩
            exact Finset.mem_image.mpr ⟨rest, hr, rfl⟩
          · simp [subtermAt, hl] at h

/-- Lookup at a traversed analytic node returns its data. -/
private theorem valData_correct {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (a : ℕ) (op : Blueprint.BoundedAnalyticOperation a)
    (args : Fin a → Blueprint.TerminalExpression Q)
    (h : subtermAt top pre =
      some (Blueprint.TerminalExpression.analytic a op args)) :
    nodeAt top pre = some ⟨a, op, args⟩ := by
  have heq := nodeAt_correct top _ pre h
  rw [heq]
  rfl

/-- Equation-jet lookup correctness at traversed nodes. -/
private theorem valDataEq_correct (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (pre : List ℕ) (a : ℕ) (op : Blueprint.BoundedAnalyticOperation a)
    (args : Fin a → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (h : subtermAt (RpowElim.jetExprEqRpow E G C j w.1 (wLenProof G w.2)) pre =
      some (Blueprint.TerminalExpression.analytic a op args)) :
    valDataEq E G C j w pre = some ⟨a, op, args⟩ := by
  unfold valDataEq
  exact valData_correct _ pre a op args h

/-- Margin-jet lookup correctness at traversed nodes. -/
private theorem valDataMg_correct (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (pre : List ℕ) (a : ℕ) (op : Blueprint.BoundedAnalyticOperation a)
    (args : Fin a → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (h : subtermAt (RpowElim.jetExprMgRpow E G C j w.1 (wLenProof G w.2)) pre =
      some (Blueprint.TerminalExpression.analytic a op args)) :
    valDataMg E G C j w pre = some ⟨a, op, args⟩ := by
  unfold valDataMg
  exact valData_correct _ pre a op args h

/-- Path composition for subterm lookup. -/
private theorem subtermAt_append {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression Q) (p1 p2 : List ℕ) :
    subtermAt e (p1 ++ p2) = (subtermAt e p1).bind (fun s => subtermAt s p2) := by
  induction p1 generalizing e with
  | nil =>
      show subtermAt _ p2 = Option.bind (subtermAt _ []) (fun s => subtermAt s p2)
      simp only [subtermAt, Option.bind_some]
  | cons k rest ih =>
      cases e with
      | constant c => simp [subtermAt] at ⊢
      | coordinate j => simp [subtermAt] at ⊢
      | primitive j w => simp [subtermAt] at ⊢
      | affineExponential c a => simp [subtermAt] at ⊢
      | rationalPower j q => simp [subtermAt] at ⊢
      | add f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at ⊢
            exact ih _
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at ⊢
              exact ih _
            · simp [subtermAt, h0, h1] at ⊢
      | mul f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at ⊢
            exact ih _
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at ⊢
              exact ih _
            · simp [subtermAt, h0, h1] at ⊢
      | inv f =>
          by_cases h0 : k = 4
          · subst h0
            simp [subtermAt] at ⊢
            exact ih _
          · simp [subtermAt, h0] at ⊢
      | analytic a op args =>
          by_cases hl : k < a
          · simp [subtermAt, hl] at ⊢
            exact ih _
          · simp [subtermAt, hl] at ⊢

/-- Child lookup through binary constructors. -/
private theorem subtermAt_child_add0 {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (f g : Blueprint.TerminalExpression Q)
    (h : subtermAt top pre = some (.add f g)) :
    subtermAt top (pre ++ [0]) = some f := by
  have hc : subtermAt top (pre ++ [0]) = subtermAt (.add f g) [0] := by
    have hcomp := subtermAt_append top pre [0]
    rw [h, Option.bind_some] at hcomp
    exact hcomp
  rw [hc]
  simp [subtermAt]

private theorem subtermAt_child_add1 {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (f g : Blueprint.TerminalExpression Q)
    (h : subtermAt top pre = some (.add f g)) :
    subtermAt top (pre ++ [1]) = some g := by
  have hc : subtermAt top (pre ++ [1]) = subtermAt (.add f g) [1] := by
    have hcomp := subtermAt_append top pre [1]
    rw [h, Option.bind_some] at hcomp
    exact hcomp
  rw [hc]
  simp [subtermAt]

private theorem subtermAt_child_mul0 {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (f g : Blueprint.TerminalExpression Q)
    (h : subtermAt top pre = some (.mul f g)) :
    subtermAt top (pre ++ [0]) = some f := by
  have hc : subtermAt top (pre ++ [0]) = subtermAt (.mul f g) [0] := by
    have hcomp := subtermAt_append top pre [0]
    rw [h, Option.bind_some] at hcomp
    exact hcomp
  rw [hc]
  simp [subtermAt]

private theorem subtermAt_child_mul1 {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (f g : Blueprint.TerminalExpression Q)
    (h : subtermAt top pre = some (.mul f g)) :
    subtermAt top (pre ++ [1]) = some g := by
  have hc : subtermAt top (pre ++ [1]) = subtermAt (.mul f g) [1] := by
    have hcomp := subtermAt_append top pre [1]
    rw [h, Option.bind_some] at hcomp
    exact hcomp
  rw [hc]
  simp [subtermAt]

private theorem subtermAt_child_inv {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (f : Blueprint.TerminalExpression Q)
    (h : subtermAt top pre = some (.inv f)) :
    subtermAt top (pre ++ [4]) = some f := by
  have hc : subtermAt top (pre ++ [4]) = subtermAt (.inv f) [4] := by
    have hcomp := subtermAt_append top pre [4]
    rw [h, Option.bind_some] at hcomp
    exact hcomp
  rw [hc]
  simp [subtermAt]

private theorem subtermAt_child_ana {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (a : ℕ) (op : Blueprint.BoundedAnalyticOperation a)
    (args : Fin a → Blueprint.TerminalExpression Q) (l : Fin a)
    (h : subtermAt top pre = some (.analytic a op args)) :
    subtermAt top (pre ++ [l.val]) = some (args l) := by
  have hc : subtermAt top (pre ++ [l.val]) = subtermAt (.analytic a op args) [l.val] := by
    have hcomp := subtermAt_append top pre [l.val]
    rw [h, Option.bind_some] at hcomp
    exact hcomp
  rw [hc]
  have hl : l.val < a := l.isLt
  simp [subtermAt, hl]

/-- Rpow-extra positions land in the branch or root region. -/
private theorem embRpowExtra2_mem (t : Fin (RpowElim.addC_rpow E G C)) :
    (embRpowExtra2 E G C t).val < branchAdded E G C + RpowElim.rd E G C := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (branchAdded E G C) ⊕ Fin (RpowElim.rd E G C),
      finSumFinEquiv u = t :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases u with
  | inl b =>
      have ht : t = Fin.castAdd (RpowElim.rd E G C) b := by
        rw [← hu]
        exact finSumFinEquiv_apply_left _
      rw [ht, embRpowExtra2_inl]
      simp only [Fin.val_castAdd]
      have hb := b.isLt
      omega
  | inr u =>
      have ht : t = Fin.natAdd (branchAdded E G C) u := by
        rw [← hu]
        exact finSumFinEquiv_apply_right _
      rw [ht, embRpowExtra2_inr]
      simp only [Fin.val_natAdd, Fin.val_castAdd]
      have huu := u.isLt
      omega

/-- Rpow-space positions land outside the block/value region. -/
private theorem embRpowFull2_mem
    (s : Fin ((a + n + extra) + RpowElim.addC_rpow E G C)) :
    (embRpowFull2 E G C s).val <
      (a + n + extra) + (branchAdded E G C + RpowElim.rd E G C) := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C),
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (RpowElim.addC_rpow E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hs, embRpowFull2_inl]
      simp only [Fin.val_castAdd]
      have hi := i.isLt
      omega
  | inr t =>
      have hs : s = Fin.natAdd (a + n + extra) t := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hs, embRpowFull2_inr]
      simp only [Fin.val_natAdd]
      have hmem := embRpowExtra2_mem E G C t
      omega

/-- Remapped coefficients are supported on the embedding image. -/
private theorem remapFullCoeff2_mem
    (cf : Blueprint.Space ((a + n + extra) + RpowElim.addC_rpow E G C))
    (j' : Fin ((a + n + extra) + addC_full2 E G C))
    (h : remapFullCoeff2 E G C cf j' ≠ 0) :
    ∃ s, embRpowFull2 E G C s = j' := by
  by_contra hc
  simp only [not_exists] at hc
  apply h
  simp only [remapFullCoeff2]
  apply Finset.sum_eq_zero
  intro s _
  exact if_neg (hc s)

/-- Stage-2 primitive slots land in old or branch positions. -/
private theorem Q_full2_slot_mem (k : Fin (Fintype.card (CombinedIdx E G C)))
    (l : Fin ((Q_full2 E G C k).argumentCount)) :
    ((Q_full2 E G C k).slot l).val < (a + n + extra) + branchAdded E G C := by
  have hsl : (Q_full2 E G C k).slot l =
      midEmb_full2 E G C ((combinedCallsFin E G C k).slot l) := rfl
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
      finSumFinEquiv t = (combinedCallsFin E G C k).slot l :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : (combinedCallsFin E G C k).slot l =
          Fin.castAdd (branchAdded E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hsl, hs, midEmb_full2_inl]
      simp only [Fin.val_castAdd]
      have hi := i.isLt
      omega
  | inr b =>
      have hs : (combinedCallsFin E G C k).slot l =
          Fin.natAdd (a + n + extra) b := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hsl, hs, midEmb_full2_inr]
      simp only [Fin.val_natAdd, Fin.val_castAdd]
      have hb := b.isLt
      omega

/-- Embedded rpow positions as a finite set. -/
noncomputable def embRangeFin : Finset (Fin ((a + n + extra) + addC_full2 E G C)) :=
  Finset.univ.image (embRpowFull2 E G C)

/-- Value positions deeper than a bound, as full-space coordinates. -/
noncomputable def deepValFin (d : ℕ) :
    Finset (Fin ((a + n + extra) + addC_full2 E G C)) :=
  (Finset.univ.filter (fun v : ValIdx E G C => d < valDepth E G C v)).image
    (fun v => Fin.natAdd (a + n + extra) (valPosV E G C v))

/-- Stage-2 primitive slots land in the embedded range. -/
private theorem Qslot_mem_embRange (k : Fin (Fintype.card (CombinedIdx E G C)))
    (l : Fin ((Q_full2 E G C k).argumentCount)) :
    (Q_full2 E G C k).slot l ∈ embRangeFin E G C := by
  have hsl : (Q_full2 E G C k).slot l =
      midEmb_full2 E G C ((combinedCallsFin E G C k).slot l) := rfl
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
      finSumFinEquiv t = (combinedCallsFin E G C k).slot l :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : (combinedCallsFin E G C k).slot l =
          Fin.castAdd (branchAdded E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      refine Finset.mem_image.mpr ⟨Fin.castAdd (RpowElim.addC_rpow E G C) i,
        Finset.mem_univ _, ?_⟩
      rw [hsl, hs, midEmb_full2_inl, embRpowFull2_inl]
  | inr b =>
      have hs : (combinedCallsFin E G C k).slot l =
          Fin.natAdd (a + n + extra) b := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      refine Finset.mem_image.mpr ⟨Fin.natAdd (a + n + extra)
        (Fin.castAdd (RpowElim.rd E G C) b), Finset.mem_univ _, ?_⟩
      rw [hsl, hs, midEmb_full2_inr, embRpowFull2_inr]
      simp only [embRpowExtra2_inl]

/-- Folded elimination: reindex Q_rpow to Q_full2 and replace analytic nodes
by value coordinates at path slots. -/
noncomputable def elimA_gen (slotOf : List ℕ → Option (Fin (addC_full2 E G C))) :
    Blueprint.TerminalExpression (RpowElim.Q_rpow E G C) → List ℕ →
    Blueprint.TerminalExpression (Q_full2 E G C)
  | .constant c, _ => .constant c
  | .coordinate i, _ => .coordinate (embRpowFull2 E G C i)
  | .primitive k w, _ => .primitive k w
  | .affineExponential c a, _ => .affineExponential c (remapFullCoeff2 E G C a)
  | .rationalPower i q, _ => .rationalPower (embRpowFull2 E G C i) q
  | .add f g, pre =>
      .add (elimA_gen slotOf f (pre ++ [0])) (elimA_gen slotOf g (pre ++ [1]))
  | .mul f g, pre =>
      .mul (elimA_gen slotOf f (pre ++ [0])) (elimA_gen slotOf g (pre ++ [1]))
  | .inv f, pre => .inv (elimA_gen slotOf f (pre ++ [4]))
  | .analytic ar op args, pre =>
      match slotOf pre with
      | some s => .coordinate (Fin.natAdd (a + n + extra) s)
      | none => .constant 0

/-- Eliminated evaluations agree with original evaluations at stage-2 lifts. -/
private theorem elimA_gen_eval (top : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (slotOf : List ℕ → Option (Fin (addC_full2 E G C)))
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (pre : List ℕ) (x : Blueprint.Space (a + n + extra))
    (hsub : subtermAt top pre = some e)
    (hslot : ∀ p ar op args, subtermAt top p = some (.analytic ar op args) →
      ∃ s, slotOf p = some s ∧
      liftM_full2 E G C x (Fin.natAdd (a + n + extra) s) =
        op.value (fun l => (args l).eval (RpowElim.liftM_rpow E G C x))) :
    (elimA_gen E G C slotOf e pre).eval (liftM_full2 E G C x) =
    e.eval (RpowElim.liftM_rpow E G C x) := by
  induction e generalizing pre with
  | constant c => rfl
  | coordinate i =>
      show liftM_full2 E G C x (embRpowFull2 E G C i) = _
      exact liftM_full2_embRpowFull2 E G C x i
  | primitive k w =>
      have hargs : (Q_full2 E G C k).arguments (liftM_full2 E G C x) =
          (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact Q_full2_arguments E G C k x l
      have hargsR : (RpowElim.Q_rpow E G C k).arguments (RpowElim.liftM_rpow E G C x) =
          (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact RpowElim.Q_rpow_arguments E G C k x l
      have hprim : (Q_full2 E G C k).primitive.kernel.transfer =
          (RpowElim.Q_rpow E G C k).primitive.kernel.transfer := rfl
      simp only [elimA_gen, Blueprint.TerminalExpression.eval, Q_full2_argCount,
        RpowElim.Q_rpow_argCount, hargs, hargsR, hprim]
  | affineExponential c a =>
      simp only [elimA_gen, Blueprint.TerminalExpression.eval]
      congr 1
      congr 1
      exact remapFullCoeff2_eval E G C a x
  | rationalPower i q =>
      show Real.rpow (liftM_full2 E G C x (embRpowFull2 E G C i)) _ =
        Real.rpow (RpowElim.liftM_rpow E G C x i) _
      congr 1
      exact liftM_full2_embRpowFull2 E G C x i
  | add f g ihf ihg =>
      have hfsub := subtermAt_child_add0 top pre f g hsub
      have hgsub := subtermAt_child_add1 top pre f g hsub
      simp only [elimA_gen, Blueprint.TerminalExpression.eval,
        ihf _ hfsub, ihg _ hgsub]
  | mul f g ihf ihg =>
      have hfsub := subtermAt_child_mul0 top pre f g hsub
      have hgsub := subtermAt_child_mul1 top pre f g hsub
      simp only [elimA_gen, Blueprint.TerminalExpression.eval,
        ihf _ hfsub, ihg _ hgsub]
  | inv f ih =>
      have hfsub := subtermAt_child_inv top pre f hsub
      simp only [elimA_gen, Blueprint.TerminalExpression.eval, ih _ hfsub]
  | analytic a op args ih =>
      obtain ⟨st, hst, heq⟩ := hslot pre a op args hsub
      simp only [elimA_gen, hst, Blueprint.TerminalExpression.eval]
      exact heq

/-- Eliminated regularity follows from original regularity at stage-2 lifts. -/
private theorem elimA_gen_regular (top : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (slotOf : List ℕ → Option (Fin (addC_full2 E G C)))
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (pre : List ℕ) (x : Blueprint.Space (a + n + extra))
    (h : e.RegularAt (RpowElim.liftM_rpow E G C x))
    (hsub : subtermAt top pre = some e)
    (hslot : ∀ p ar op args, subtermAt top p = some (.analytic ar op args) →
      ∃ s, slotOf p = some s ∧
      liftM_full2 E G C x (Fin.natAdd (a + n + extra) s) =
        op.value (fun l => (args l).eval (RpowElim.liftM_rpow E G C x))) :
    (elimA_gen E G C slotOf e pre).RegularAt (liftM_full2 E G C x) := by
  induction e generalizing pre with
  | constant c => trivial
  | coordinate i => trivial
  | primitive k w =>
      have hargs : (Q_full2 E G C k).arguments (liftM_full2 E G C x) =
          (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact Q_full2_arguments E G C k x l
      have hargsR : (RpowElim.Q_rpow E G C k).arguments (RpowElim.liftM_rpow E G C x) =
          (combinedCallsFin E G C k).arguments (Fin.append x (branchTuple E G C x)) := by
        funext l
        exact RpowElim.Q_rpow_arguments E G C k x l
      have hprim : (Q_full2 E G C k).primitive =
          (RpowElim.Q_rpow E G C k).primitive := rfl
      simp only [elimA_gen, Blueprint.TerminalExpression.RegularAt] at h ⊢
      rw [hargsR] at h
      rw [hargs, hprim]
      exact h
  | affineExponential c a => trivial
  | rationalPower i q =>
      simp only [elimA_gen, Blueprint.TerminalExpression.RegularAt] at h ⊢
      have heq : liftM_full2 E G C x (embRpowFull2 E G C i) =
          RpowElim.liftM_rpow E G C x i :=
        liftM_full2_embRpowFull2 E G C x i
      rw [heq] at ⊢
      exact h
  | add f g ihf ihg =>
      have hfsub := subtermAt_child_add0 top pre f g hsub
      have hgsub := subtermAt_child_add1 top pre f g hsub
      simp only [elimA_gen, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hg⟩ := h
      exact ⟨ihf _ hf hfsub, ihg _ hg hgsub⟩
  | mul f g ihf ihg =>
      have hfsub := subtermAt_child_mul0 top pre f g hsub
      have hgsub := subtermAt_child_mul1 top pre f g hsub
      simp only [elimA_gen, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hg⟩ := h
      exact ⟨ihf _ hf hfsub, ihg _ hg hgsub⟩
  | inv f ih =>
      have hfsub := subtermAt_child_inv top pre f hsub
      simp only [elimA_gen, Blueprint.TerminalExpression.RegularAt] at h ⊢
      obtain ⟨hf, hne⟩ := h
      refine ⟨ih _ hf hfsub, ?_⟩
      have heq := elimA_gen_eval E G C top slotOf f (pre ++ [4]) x hfsub hslot
      rw [heq]
      exact hne
  | analytic a op args ih =>
      simp only [elimA_gen]
      split <;> trivial

/-- Elimination preserves rpow-freeness. -/
private theorem elimA_gen_rpowFree
    (slotOf : List ℕ → Option (Fin (addC_full2 E G C)))
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)) (h : RpowFree e)
    (pre : List ℕ) :
    RpowFree (elimA_gen E G C slotOf e pre) := by
  induction e generalizing pre with
  | constant c => trivial
  | coordinate i => trivial
  | primitive j w => trivial
  | affineExponential c a => trivial
  | rationalPower j q => exact False.elim h
  | add f g ihf ihg => exact ⟨ihf h.1 _, ihg h.2 _⟩
  | mul f g ihf ihg => exact ⟨ihf h.1 _, ihg h.2 _⟩
  | inv f ih => exact ih h _
  | analytic a op args ih =>
      simp only [elimA_gen]
      split <;> trivial

/-- Elimination removes all analytic nodes. -/
private theorem elimA_gen_afree
    (slotOf : List ℕ → Option (Fin (addC_full2 E G C)))
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)) (pre : List ℕ) :
    AnalyticFree (elimA_gen E G C slotOf e pre) := by
  induction e generalizing pre with
  | constant c => trivial
  | coordinate i => trivial
  | primitive j w => trivial
  | affineExponential c a => trivial
  | rationalPower j q => trivial
  | add f g ihf ihg => exact ⟨ihf _, ihg _⟩
  | mul f g ihf ihg => exact ⟨ihf _, ihg _⟩
  | inv f ih => exact ih _
  | analytic a op args ih =>
      simp only [elimA_gen]
      split <;> trivial

/-- Eliminated evaluations agree on the embedded range and deeper values.
Every coordinate the output can mention is either an embedded rpow position
or a value coordinate supplied by the slot map. -/
private theorem elimA_agree
    (slotOf : List ℕ → Option (Fin (addC_full2 E G C)))
    (d : ℕ)
    (hslot : ∀ (r : List ℕ) (s : Fin (addC_full2 E G C)),
      slotOf r = some s →
      Fin.natAdd (a + n + extra) s ∈ deepValFin E G C d)
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (pre : List ℕ)
    (z₁ z₂ : Blueprint.Space ((a + n + extra) + addC_full2 E G C))
    (hagree : ∀ j ∈ embRangeFin E G C ∪ deepValFin E G C d, z₁ j = z₂ j) :
    (elimA_gen E G C slotOf e pre).eval z₁ =
    (elimA_gen E G C slotOf e pre).eval z₂ := by
  induction e generalizing pre with
  | constant c => rfl
  | coordinate i =>
      simp only [elimA_gen, Blueprint.TerminalExpression.eval]
      exact hagree _ (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  | primitive k w =>
      have hargs : (Q_full2 E G C k).arguments z₁ =
          (Q_full2 E G C k).arguments z₂ := by
        funext l
        obtain ⟨s, _, hs⟩ :=
          Finset.mem_image.mp (Qslot_mem_embRange E G C k l)
        have hmem : (Q_full2 E G C k).slot l ∈
            embRangeFin E G C ∪ deepValFin E G C d :=
          Finset.mem_union.mpr (Or.inl
            (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩))
        have heq := hagree _ hmem
        simpa [Blueprint.PrimitiveCall.arguments] using heq
      simp only [elimA_gen, Blueprint.TerminalExpression.eval]
      rw [hargs]
  | affineExponential c cf =>
      have hvan : ∀ (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C))
          (j' : Fin ((a + n + extra) + addC_full2 E G C)),
          j' ∉ embRangeFin E G C →
          remapFullCoeff2 E G C cf j' * z j' = 0 := by
        intro z j' hj'
        have hz : remapFullCoeff2 E G C cf j' = 0 := by
          by_contra hne
          obtain ⟨s, hs⟩ := remapFullCoeff2_mem E G C cf j' hne
          exact hj' (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
        rw [hz, zero_mul]
      have hsum1 : (∑ j' : Fin ((a + n + extra) + addC_full2 E G C),
            remapFullCoeff2 E G C cf j' * z₁ j')
          = ∑ j' ∈ embRangeFin E G C,
            remapFullCoeff2 E G C cf j' * z₁ j' := by
        exact (Finset.sum_subset (Finset.subset_univ (embRangeFin E G C))
          (fun x _ hx => hvan z₁ x hx)).symm
      have hsum2 : (∑ j' : Fin ((a + n + extra) + addC_full2 E G C),
            remapFullCoeff2 E G C cf j' * z₂ j')
          = ∑ j' ∈ embRangeFin E G C,
            remapFullCoeff2 E G C cf j' * z₂ j' := by
        exact (Finset.sum_subset (Finset.subset_univ (embRangeFin E G C))
          (fun x _ hx => hvan z₂ x hx)).symm
      have hpoint : ∀ j' ∈ embRangeFin E G C, z₁ j' = z₂ j' := by
        intro j' hj'
        exact hagree _ (Finset.mem_union.mpr (Or.inl hj'))
      have hsum : (∑ j' : Fin ((a + n + extra) + addC_full2 E G C),
            remapFullCoeff2 E G C cf j' * z₁ j')
          = ∑ j' : Fin ((a + n + extra) + addC_full2 E G C),
            remapFullCoeff2 E G C cf j' * z₂ j' := by
        rw [hsum1, hsum2]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hpoint x hx]
      simp only [elimA_gen, Blueprint.TerminalExpression.eval]
      rw [hsum]
  | rationalPower i q =>
      have hmem : embRpowFull2 E G C i ∈
          embRangeFin E G C ∪ deepValFin E G C d :=
        Finset.mem_union.mpr (Or.inl
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      have he : z₁ (embRpowFull2 E G C i) = z₂ (embRpowFull2 E G C i) :=
        hagree _ hmem
      simp only [elimA_gen, Blueprint.TerminalExpression.eval]
      rw [he]
  | add f g ihf ihg =>
      have h1 : (elimA_gen E G C slotOf f (pre ++ [0])).eval z₁ =
          (elimA_gen E G C slotOf f (pre ++ [0])).eval z₂ := ihf _
      have h2 : (elimA_gen E G C slotOf g (pre ++ [1])).eval z₁ =
          (elimA_gen E G C slotOf g (pre ++ [1])).eval z₂ := ihg _
      simp only [elimA_gen, Blueprint.TerminalExpression.eval]
      rw [h1, h2]
  | mul f g ihf ihg =>
      have h1 : (elimA_gen E G C slotOf f (pre ++ [0])).eval z₁ =
          (elimA_gen E G C slotOf f (pre ++ [0])).eval z₂ := ihf _
      have h2 : (elimA_gen E G C slotOf g (pre ++ [1])).eval z₁ =
          (elimA_gen E G C slotOf g (pre ++ [1])).eval z₂ := ihg _
      simp only [elimA_gen, Blueprint.TerminalExpression.eval]
      rw [h1, h2]
  | inv f ih =>
      have h1 : (elimA_gen E G C slotOf f (pre ++ [4])).eval z₁ =
          (elimA_gen E G C slotOf f (pre ++ [4])).eval z₂ := ih _
      simp only [elimA_gen, Blueprint.TerminalExpression.eval]
      rw [h1]
  | analytic ar op args =>
      cases hslotpre : slotOf pre with
      | some s =>
        have hmem : Fin.natAdd (a + n + extra) s ∈
            embRangeFin E G C ∪ deepValFin E G C d :=
          Finset.mem_union.mpr (Or.inr (hslot _ _ hslotpre))
        have he : z₁ (Fin.natAdd (a + n + extra) s) =
            z₂ (Fin.natAdd (a + n + extra) s) :=
          hagree _ hmem
        simp only [elimA_gen, hslotpre, Blueprint.TerminalExpression.eval]
        exact he
      | none =>
        simp only [elimA_gen, hslotpre, Blueprint.TerminalExpression.eval]

section QuotSupportSection
open Classical

/-- Coordinate support of a stage-2 expression: every full-space coordinate
its evaluation can mention. Primitive nodes are supported on the embedded
rpow range (slots land there by `Qslot_mem_embRange`); affine nodes on
their nonzero coefficients. -/
private noncomputable def quotSupport (e : Blueprint.TerminalExpression (Q_full2 E G C)) :
    Finset (Fin ((a + n + extra) + addC_full2 E G C)) :=
  match e with
  | .constant _ => ∅
  | .coordinate i => {i}
  | .primitive _ _ => embRangeFin E G C
  | .affineExponential _ cf => Finset.univ.filter (fun j => cf j ≠ 0)
  | .rationalPower j _ => {j}
  | .add f g => quotSupport f ∪ quotSupport g
  | .mul f g => quotSupport f ∪ quotSupport g
  | .inv f => quotSupport f
  | .analytic _ _ args => Finset.univ.biUnion fun j => quotSupport (args j)
end QuotSupportSection

/-- Eliminated expressions are supported on the embedded range plus deep
value coordinates. Every coordinate the output can mention is either an
embedded rpow position or a value coordinate supplied by the slot map. -/
private theorem elimA_quotSupport_sub
    (slotOf : List ℕ → Option (Fin (addC_full2 E G C)))
    (d : ℕ)
    (hslot : ∀ (r : List ℕ) (s : Fin (addC_full2 E G C)),
      slotOf r = some s →
      Fin.natAdd (a + n + extra) s ∈ deepValFin E G C d)
    (e : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (pre : List ℕ) :
    quotSupport E G C (elimA_gen E G C slotOf e pre) ⊆
      embRangeFin E G C ∪ deepValFin E G C d := by
  induction e generalizing pre with
  | constant c =>
      simp only [elimA_gen, quotSupport]
      exact Finset.empty_subset _
  | coordinate i =>
      simp only [elimA_gen, quotSupport]
      intro j hj
      simp only [Finset.mem_singleton] at hj
      rw [hj]
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  | primitive k w =>
      simp only [elimA_gen, quotSupport]
      exact Finset.subset_union_left
  | affineExponential c cf =>
      simp only [elimA_gen, quotSupport]
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨s, hs⟩ := remapFullCoeff2_mem E G C cf j hj
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩))
  | rationalPower i q =>
      simp only [elimA_gen, quotSupport]
      intro j hj
      simp only [Finset.mem_singleton] at hj
      rw [hj]
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  | add f g ihf ihg =>
      simp only [elimA_gen, quotSupport]
      exact Finset.union_subset (ihf _) (ihg _)
  | mul f g ihf ihg =>
      simp only [elimA_gen, quotSupport]
      exact Finset.union_subset (ihf _) (ihg _)
  | inv f ih =>
      simp only [elimA_gen, quotSupport]
      exact ih _
  | analytic ar op args =>
      cases hslotpre : slotOf pre with
      | some s =>
          simp only [elimA_gen, hslotpre, quotSupport]
          intro j hj
          simp only [Finset.mem_singleton] at hj
          rw [hj]
          exact Finset.mem_union.mpr (Or.inr (hslot _ _ hslotpre))
      | none =>
          simp only [elimA_gen, hslotpre, quotSupport]
          exact Finset.empty_subset _

/-- Value slots for equation jets (some at traversed analytic nodes). -/
noncomputable def slotOfEq (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G }) :
    List ℕ → Option (Fin (addC_full2 E G C)) :=
  fun p => match h : subtermAt (RpowElim.jetExprEqRpow E G C j w.1 (wLenProof G w.2)) p with
    | some (.analytic a op args) =>
        some (valPosV E G C (Sum.inl ⟨j, w, ⟨p, pathMem _ _ _ _ _ h⟩⟩))
    | _ => none

/-- Value slots for margin jets (some at traversed analytic nodes). -/
noncomputable def slotOfMg (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G }) :
    List ℕ → Option (Fin (addC_full2 E G C)) :=
  fun p => match h : subtermAt (RpowElim.jetExprMgRpow E G C j w.1 (wLenProof G w.2)) p with
    | some (.analytic a op args) =>
        some (valPosV E G C (Sum.inr ⟨j, w, ⟨p, pathMem _ _ _ _ _ h⟩⟩))
    | _ => none

/-- Values resolve through slots at equation-jet occurrences. -/
private theorem valVals_slot_eq (x : Blueprint.Space (a + n + extra))
    (j : Fin m) (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEq E G C j w) :
    valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
    (((valDataEq E G C j w p).map (fun d =>
      d.2.1.value (fun l => (d.2.2 l).eval (RpowElim.liftM_rpow E G C x)))).getD 0) := by
  have hsymm : (Fintype.equivFin (ValIdx E G C)).symm
      ((Fintype.equivFin (ValIdx E G C)) (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
      Sum.inl ⟨j, w, ⟨p, hmem⟩⟩ :=
    Equiv.symm_apply_apply _ _
  simp only [valVals, valSlot, Equiv.toEmbedding_apply, hsymm]

/-- Equation slots carry analytic values at traversed nodes. -/
private theorem hslotEq (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (x : Blueprint.Space (a + n + extra)) (hM : JetReduction.BaseM E G C x) :
    ∀ p ar op args, subtermAt (RpowElim.jetExprEqRpow E G C j w.1 (wLenProof G w.2)) p =
        some (.analytic ar op args) →
      ∃ s, slotOfEq E G C j w p = some s ∧
      liftM_full2 E G C x (Fin.natAdd (a + n + extra) s) =
        op.value (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)) := by
  intro p ar op args h
  have hmem : p ∈ pathsEq E G C j w :=
    pathMem _ _ _ _ _ h
  refine ⟨valPosV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩), ?_, ?_⟩
  · simp only [slotOfEq]
    split
    · rfl
    · next h' => exact False.elim (h' ar op args h)
  · rw [liftM_full2_val, valVals_slot_eq E G C x j w p hmem,
      valDataEq_correct E G C j w p ar op args h, Option_map_getD_some]

/-- Values resolve through slots at margin-jet occurrences. -/
private theorem valVals_slot_eq_mg (x : Blueprint.Space (a + n + extra))
    (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEqMg E G C j w) :
    valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
    (((valDataMg E G C j w p).map (fun d =>
      d.2.1.value (fun l => (d.2.2 l).eval (RpowElim.liftM_rpow E G C x)))).getD 0) := by
  have hsymm : (Fintype.equivFin (ValIdx E G C)).symm
      ((Fintype.equivFin (ValIdx E G C)) (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
      Sum.inr ⟨j, w, ⟨p, hmem⟩⟩ :=
    Equiv.symm_apply_apply _ _
  simp only [valVals, valSlot, Equiv.toEmbedding_apply, hsymm]

/-- Margin slots carry analytic values at traversed nodes. -/
private theorem hslotMg (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (x : Blueprint.Space (a + n + extra)) (hM : JetReduction.BaseM E G C x) :
    ∀ p ar op args, subtermAt (RpowElim.jetExprMgRpow E G C j w.1 (wLenProof G w.2)) p =
        some (.analytic ar op args) →
      ∃ s, slotOfMg E G C j w p = some s ∧
      liftM_full2 E G C x (Fin.natAdd (a + n + extra) s) =
        op.value (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)) := by
  intro p ar op args h
  have hmem : p ∈ pathsEqMg E G C j w :=
    pathMem _ _ _ _ _ h
  refine ⟨valPosV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩), ?_, ?_⟩
  · simp only [slotOfMg]
    split
    · rfl
    · next h' => exact False.elim (h' ar op args h)
  · rw [liftM_full2_val, valVals_slot_eq_mg E G C x j w p hmem,
      valDataMg_correct E G C j w p ar op args h, Option_map_getD_some]

/-- Equation-jet slots return the value position of the occurrence at the
same path. -/
theorem slotOfEq_path (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (r : List ℕ) (s : Fin (addC_full2 E G C)) :
    slotOfEq E G C j w r = some s →
    ∃ hmem : r ∈ pathsEq E G C j w,
      s = valPosV E G C (Sum.inl ⟨j, w, ⟨r, hmem⟩⟩) := by
  intro h
  have hcase : ∃ a op args, subtermAt
      (RpowElim.jetExprEqRpow E G C j w.1 (wLenProof G w.2)) r =
      some (Blueprint.TerminalExpression.analytic a op args) := by
    by_contra hc
    simp only [not_exists] at hc
    have hnone : slotOfEq E G C j w r = none := by
      unfold slotOfEq
      split
      · next a op args h'' => exact absurd h'' (hc _ _ _)
      · rfl
    rw [hnone] at h
    cases h
  obtain ⟨a, op, args, hsub⟩ := hcase
  have hmem : r ∈ pathsEq E G C j w :=
    pathMem _ _ _ _ _ hsub
  have e1 : slotOfEq E G C j w r =
      some (valPosV E G C (Sum.inl ⟨j, w, ⟨r, hmem⟩⟩)) := by
    simp only [slotOfEq]
    split
    · rfl
    · next h' => exact False.elim (h' _ _ _ hsub)
  rw [e1] at h
  exact ⟨hmem, by injection h with h'; exact h'.symm⟩

/-- Margin-jet slots return the value position of the occurrence at the
same path. -/
theorem slotOfMg_path (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (r : List ℕ) (s : Fin (addC_full2 E G C)) :
    slotOfMg E G C j w r = some s →
    ∃ hmem : r ∈ pathsEqMg E G C j w,
      s = valPosV E G C (Sum.inr ⟨j, w, ⟨r, hmem⟩⟩) := by
  intro h
  have hcase : ∃ a op args, subtermAt
      (RpowElim.jetExprMgRpow E G C j w.1 (wLenProof G w.2)) r =
      some (Blueprint.TerminalExpression.analytic a op args) := by
    by_contra hc
    simp only [not_exists] at hc
    have hnone : slotOfMg E G C j w r = none := by
      unfold slotOfMg
      split
      · next a op args h'' => exact absurd h'' (hc _ _ _)
      · rfl
    rw [hnone] at h
    cases h
  obtain ⟨a, op, args, hsub⟩ := hcase
  have hmem : r ∈ pathsEqMg E G C j w :=
    pathMem _ _ _ _ _ hsub
  have e1 : slotOfMg E G C j w r =
      some (valPosV E G C (Sum.inr ⟨j, w, ⟨r, hmem⟩⟩)) := by
    simp only [slotOfMg]
    split
    · rfl
    · next h' => exact False.elim (h' _ _ _ hsub)
  rw [e1] at h
  exact ⟨hmem, by injection h with h'; exact h'.symm⟩

/-- Shifted equation-jet slots land strictly deeper than a shorter prefix.
An occurrence at `pre ++ q` has path length at least `pre.length`. -/
private theorem slotOfEq_shifted_deep (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p pre : List ℕ) (hpre : p.length < pre.length) (q : List ℕ)
    (s : Fin (addC_full2 E G C))
    (hs : slotOfEq E G C j w (pre ++ q) = some s) :
    Fin.natAdd (a + n + extra) s ∈ deepValFin E G C p.length := by
  obtain ⟨hmem, rfl⟩ := slotOfEq_path E G C j w (pre ++ q) s hs
  apply Finset.mem_image.mpr
  refine ⟨Sum.inl ⟨j, w, ⟨pre ++ q, hmem⟩⟩, ?_, rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  show p.length < (pre ++ q).length
  rw [List.length_append]
  omega

/-- Shifted margin-jet slots land strictly deeper than a shorter prefix. -/
private theorem slotOfMg_shifted_deep (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p pre : List ℕ) (hpre : p.length < pre.length) (q : List ℕ)
    (s : Fin (addC_full2 E G C))
    (hs : slotOfMg E G C j w (pre ++ q) = some s) :
    Fin.natAdd (a + n + extra) s ∈ deepValFin E G C p.length := by
  obtain ⟨hmem, rfl⟩ := slotOfMg_path E G C j w (pre ++ q) s hs
  apply Finset.mem_image.mpr
  refine ⟨Sum.inr ⟨j, w, ⟨pre ++ q, hmem⟩⟩, ?_, rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  show p.length < (pre ++ q).length
  rw [List.length_append]
  omega

/-- Fully eliminated equation jet expression over the stage-2 family
(rpow-free and analytic-free). -/
noncomputable def jetExprEqFull2 (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    Blueprint.TerminalExpression (Q_full2 E G C) :=
  let wSub : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G } :=
    ⟨w, RpowElim.allBigWords_mem G w hw⟩
  elimA_gen E G C (slotOfEq E G C j wSub)
    (RpowElim.jetExprEqRpow E G C j wSub.1 (wLenProof G wSub.2)) []

/-- Fully eliminated margin jet expression over the stage-2 family. -/
noncomputable def jetExprMgFull2 (j : Fin S.marginCount)
    (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    Blueprint.TerminalExpression (Q_full2 E G C) :=
  let wSub : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G } :=
    ⟨w, RpowElim.allBigWords_mem G w hw⟩
  elimA_gen E G C (slotOfMg E G C j wSub)
    (RpowElim.jetExprMgRpow E G C j wSub.1 (wLenProof G wSub.2)) []

/-- Fully eliminated equation jets have no rational powers. -/
private theorem jetExprEqFull2_free (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    RpowFree (jetExprEqFull2 E G C j w hw) := by
  have wmem : w ∈ RpowElim.allBigWords G := RpowElim.allBigWords_mem G w hw
  have hR := RpowElim.jetExprEqRpow_free E G C j w (wLenProof G wmem)
  simp only [jetExprEqFull2]
  exact elimA_gen_rpowFree E G C _ _ hR _

/-- Fully eliminated margin jets have no rational powers. -/
private theorem jetExprMgFull2_free (j : Fin S.marginCount)
    (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    RpowFree (jetExprMgFull2 E G C j w hw) := by
  have wmem : w ∈ RpowElim.allBigWords G := RpowElim.allBigWords_mem G w hw
  have hR := RpowElim.jetExprMgRpow_free E G C j w (wLenProof G wmem)
  simp only [jetExprMgFull2]
  exact elimA_gen_rpowFree E G C _ _ hR _

/-- Fully eliminated equation jets have no analytic nodes. -/
private theorem jetExprEqFull2_afree (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    AnalyticFree (jetExprEqFull2 E G C j w hw) := by
  simp only [jetExprEqFull2]
  exact elimA_gen_afree E G C _ _ _

/-- Fully eliminated margin jets have no analytic nodes. -/
private theorem jetExprMgFull2_afree (j : Fin S.marginCount)
    (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) :
    AnalyticFree (jetExprMgFull2 E G C j w hw) := by
  simp only [jetExprMgFull2]
  exact elimA_gen_afree E G C _ _ _

/-- Fully eliminated equation evals equal old big jets on the base. -/
private theorem jetExprEqFull2_eval (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprEqFull2 E G C j w hw).eval (liftM_full2 E G C x) =
      Blueprint.independentJet w (fun y => S.equation (S.original extra y) j) x := by
  have wmem : w ∈ RpowElim.allBigWords G := RpowElim.allBigWords_mem G w hw
  have hRpow := RpowElim.jetExprEqRpow_eval E G C j w (wLenProof G wmem) x hM
  have hslot := hslotEq E G C j ⟨w, wmem⟩ x hM
  have hsub : subtermAt
      (RpowElim.jetExprEqRpow E G C j w (wLenProof G wmem)) ([] : List ℕ) =
      some (RpowElim.jetExprEqRpow E G C j w (wLenProof G wmem)) := by
    simp [subtermAt]
  have helim := elimA_gen_eval E G C
    (RpowElim.jetExprEqRpow E G C j w (wLenProof G wmem))
    (slotOfEq E G C j ⟨w, wmem⟩)
    (RpowElim.jetExprEqRpow E G C j w (wLenProof G wmem))
    ([] : List ℕ) x hsub hslot
  simp only [jetExprEqFull2]
  rw [helim]
  exact hRpow

/-- Fully eliminated margin evals equal old big jets on the base. -/
private theorem jetExprMgFull2_eval (j : Fin S.marginCount)
    (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprMgFull2 E G C j w hw).eval (liftM_full2 E G C x) =
      Blueprint.independentJet w (fun y => S.margin j (S.original extra y)) x := by
  have wmem : w ∈ RpowElim.allBigWords G := RpowElim.allBigWords_mem G w hw
  have hRpow := RpowElim.jetExprMgRpow_eval E G C j w (wLenProof G wmem) x hM
  have hslot := hslotMg E G C j ⟨w, wmem⟩ x hM
  have hsub : subtermAt
      (RpowElim.jetExprMgRpow E G C j w (wLenProof G wmem)) ([] : List ℕ) =
      some (RpowElim.jetExprMgRpow E G C j w (wLenProof G wmem)) := by
    simp [subtermAt]
  have helim := elimA_gen_eval E G C
    (RpowElim.jetExprMgRpow E G C j w (wLenProof G wmem))
    (slotOfMg E G C j ⟨w, wmem⟩)
    (RpowElim.jetExprMgRpow E G C j w (wLenProof G wmem))
    ([] : List ℕ) x hsub hslot
  simp only [jetExprMgFull2]
  rw [helim]
  exact hRpow

/-- Fully eliminated equation jets stay regular on the base. -/
private theorem jetExprEqFull2_regular (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprEqFull2 E G C j w hw).RegularAt (liftM_full2 E G C x) := by
  have wmem : w ∈ RpowElim.allBigWords G := RpowElim.allBigWords_mem G w hw
  have hR := RpowElim.jetExprEqRpow_regular E G C j w (wLenProof G wmem) x hM
  have hslot := hslotEq E G C j ⟨w, wmem⟩ x hM
  have hsub : subtermAt
      (RpowElim.jetExprEqRpow E G C j w (wLenProof G wmem)) ([] : List ℕ) =
      some (RpowElim.jetExprEqRpow E G C j w (wLenProof G wmem)) := by
    simp [subtermAt]
  simp only [jetExprEqFull2]
  exact elimA_gen_regular E G C
    (RpowElim.jetExprEqRpow E G C j w (wLenProof G wmem))
    (slotOfEq E G C j ⟨w, wmem⟩)
    (RpowElim.jetExprEqRpow E G C j w (wLenProof G wmem))
    ([] : List ℕ) x hR hsub hslot

/-- Fully eliminated margin jets stay regular on the base. -/
private theorem jetExprMgFull2_regular (j : Fin S.marginCount)
    (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprMgFull2 E G C j w hw).RegularAt (liftM_full2 E G C x) := by
  have wmem : w ∈ RpowElim.allBigWords G := RpowElim.allBigWords_mem G w hw
  have hR := RpowElim.jetExprMgRpow_regular E G C j w (wLenProof G wmem) x hM
  have hslot := hslotMg E G C j ⟨w, wmem⟩ x hM
  have hsub : subtermAt
      (RpowElim.jetExprMgRpow E G C j w (wLenProof G wmem)) ([] : List ℕ) =
      some (RpowElim.jetExprMgRpow E G C j w (wLenProof G wmem)) := by
    simp [subtermAt]
  simp only [jetExprMgFull2]
  exact elimA_gen_regular E G C
    (RpowElim.jetExprMgRpow E G C j w (wLenProof G wmem))
    (slotOfMg E G C j ⟨w, wmem⟩)
    (RpowElim.jetExprMgRpow E G C j w (wLenProof G wmem))
    ([] : List ℕ) x hR hsub hslot

namespace LimitStage

/-- Every collected path points to an analytic node. -/
private theorem paths_mem_analytic {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression Q) (p : List ℕ)
    (h : p ∈ pathsOfRel e) :
    ∃ ar op args,
      subtermAt e p = some (Blueprint.TerminalExpression.analytic ar op args) := by
  induction e generalizing p with
  | constant c => simp [pathsOfRel] at h
  | coordinate j => simp [pathsOfRel] at h
  | primitive j w => simp [pathsOfRel] at h
  | affineExponential c a => simp [pathsOfRel] at h
  | rationalPower j q => simp [pathsOfRel] at h
  | add f g ihf ihg =>
      simp only [pathsOfRel, Finset.mem_union, Finset.mem_image] at h
      rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨ar, op, args, heq⟩ := ihf _ hq
        exact ⟨ar, op, args, by simpa [subtermAt] using heq⟩
      · obtain ⟨ar, op, args, heq⟩ := ihg _ hq
        exact ⟨ar, op, args, by simpa [subtermAt] using heq⟩
  | mul f g ihf ihg =>
      simp only [pathsOfRel, Finset.mem_union, Finset.mem_image] at h
      rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨ar, op, args, heq⟩ := ihf _ hq
        exact ⟨ar, op, args, by simpa [subtermAt] using heq⟩
      · obtain ⟨ar, op, args, heq⟩ := ihg _ hq
        exact ⟨ar, op, args, by simpa [subtermAt] using heq⟩
  | inv f ih =>
      simp only [pathsOfRel, Finset.mem_image] at h
      obtain ⟨q, hq, rfl⟩ := h
      obtain ⟨ar, op, args, heq⟩ := ih _ hq
      exact ⟨ar, op, args, by simpa [subtermAt] using heq⟩
  | analytic a op args ih =>
      simp only [pathsOfRel, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image] at h
      rcases h with rfl | ⟨l, q, hq, rfl⟩
      · exact ⟨a, op, args, by simp [subtermAt]⟩
      · obtain ⟨ar, op', args', heq⟩ := ih l _ hq
        have hl : l.val < a := l.isLt
        exact ⟨ar, op', args', by simpa [subtermAt, hl] using heq⟩

/-- Regularity descends to pointed subterms. -/
private theorem regularAt_subterm {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top s : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (x : Blueprint.Space D) (hR : top.RegularAt x)
    (hsub : subtermAt top pre = some s) :
    s.RegularAt x := by
  induction pre generalizing s top with
  | nil =>
      simp only [subtermAt] at hsub
      have he : top = s := by simpa using hsub
      subst he
      exact hR
  | cons k rest ih =>
      cases top with
      | constant c => simp [subtermAt] at hsub
      | coordinate j => simp [subtermAt] at hsub
      | primitive j w => simp [subtermAt] at hsub
      | affineExponential c a => simp [subtermAt] at hsub
      | rationalPower j q => simp [subtermAt] at hsub
      | add f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at hsub
            simp [Blueprint.TerminalExpression.RegularAt] at hR
            exact ih _ _ hR.1 hsub
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at hsub
              simp [Blueprint.TerminalExpression.RegularAt] at hR
              exact ih _ _ hR.2 hsub
            · simp [subtermAt, h0, h1] at hsub
      | mul f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at hsub
            simp [Blueprint.TerminalExpression.RegularAt] at hR
            exact ih _ _ hR.1 hsub
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at hsub
              simp [Blueprint.TerminalExpression.RegularAt] at hR
              exact ih _ _ hR.2 hsub
            · simp [subtermAt, h0, h1] at hsub
      | inv f =>
          by_cases h0 : k = 4
          · subst h0
            simp [subtermAt] at hsub
            simp [Blueprint.TerminalExpression.RegularAt] at hR
            exact ih _ _ hR.1 hsub
          · simp [subtermAt, h0] at hsub
      | analytic a op args =>
          by_cases hl : k < a
          · simp [subtermAt, hl] at hsub
            simp [Blueprint.TerminalExpression.RegularAt] at hR
            exact ih _ _ (hR.1 ⟨k, hl⟩) hsub
          · simp [subtermAt, hl] at hsub

/-- Equation-jet analytic arguments lie in their operation ball at base lifts. -/
private theorem args_ball_eq (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEq E G C j w)
    (x : Blueprint.Space (a + n + extra)) (hM : JetReduction.BaseM E G C x) :
    ∃ (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
      (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)),
      valDataEq E G C j w p = some ⟨ar, op, args⟩ ∧
      (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)) ∈
        Metric.ball op.center op.radius := by
  have hsub0 := paths_mem_analytic
    (RpowElim.jetExprEqRpow E G C j w.1 (wLenProof G w.2)) p hmem
  obtain ⟨ar, op, args, hsub⟩ := hsub0
  have hR := RpowElim.jetExprEqRpow_regular E G C j w.1 (wLenProof G w.2) x hM
  have hRs := regularAt_subterm _ _ p _ hR hsub
  simp only [Blueprint.TerminalExpression.RegularAt] at hRs
  refine ⟨ar, op, args, valDataEq_correct E G C j w p ar op args hsub, hRs.2⟩

/-- Margin-jet analytic arguments lie in their operation ball at base lifts. -/
private theorem args_ball_mg (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEqMg E G C j w)
    (x : Blueprint.Space (a + n + extra)) (hM : JetReduction.BaseM E G C x) :
    ∃ (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
      (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)),
      valDataMg E G C j w p = some ⟨ar, op, args⟩ ∧
      (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)) ∈
        Metric.ball op.center op.radius := by
  have hsub0 := paths_mem_analytic
    (RpowElim.jetExprMgRpow E G C j w.1 (wLenProof G w.2)) p hmem
  obtain ⟨ar, op, args, hsub⟩ := hsub0
  have hR := RpowElim.jetExprMgRpow_regular E G C j w.1 (wLenProof G w.2) x hM
  have hRs := regularAt_subterm _ _ p _ hR hsub
  simp only [Blueprint.TerminalExpression.RegularAt] at hRs
  refine ⟨ar, op, args, valDataMg_correct E G C j w p ar op args hsub, hRs.2⟩

/-- Equation-jet node data exists at every collected path (pure syntax). -/
private theorem valData_some_inl (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEq E G C j w) :
    ∃ (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
      (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)),
      valDataEq E G C j w p = some ⟨ar, op, args⟩ := by
  obtain ⟨ar, op, args, hsub⟩ := paths_mem_analytic
    (RpowElim.jetExprEqRpow E G C j w.1 (wLenProof G w.2)) p hmem
  exact ⟨ar, op, args, valDataEq_correct E G C j w p ar op args hsub⟩

/-- Margin-jet node data exists at every collected path (pure syntax). -/
private theorem valData_some_inr (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEqMg E G C j w) :
    ∃ (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
      (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)),
      valDataMg E G C j w p = some ⟨ar, op, args⟩ := by
  obtain ⟨ar, op, args, hsub⟩ := paths_mem_analytic
    (RpowElim.jetExprMgRpow E G C j w.1 (wLenProof G w.2)) p hmem
  exact ⟨ar, op, args, valDataMg_correct E G C j w p ar op args hsub⟩

/-- Arity at an equation-jet value slot equals the node arity. -/
private theorem arityV_eq_inl (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEq E G C j w)
    (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
    (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (hsome : valDataEq E G C j w p = some ⟨ar, op, args⟩) :
    arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar := by
  simp only [arityV, hsome, Option_map_getD_some]

/-- Arity at a margin-jet value slot equals the node arity. -/
private theorem arityV_eq_inr (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEqMg E G C j w)
    (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
    (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (hsome : valDataMg E G C j w p = some ⟨ar, op, args⟩) :
    arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar := by
  simp only [arityV, hsome, Option_map_getD_some]

/-- Value-stage argument evals agree with node argument evals (equation side). -/
private theorem valArgV_eval_inl (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEq E G C j w)
    (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
    (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (hsome : valDataEq E G C j w p = some ⟨ar, op, args⟩)
    (x : Blueprint.Space (a + n + extra))
    (l : Fin (arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) :
    (valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) l).eval
      (RpowElim.liftM_rpow E G C x) =
    (fun l' : Fin ar => (args l').eval (RpowElim.liftM_rpow E G C x))
      (Fin.cast (arityV_eq_inl E G C j w p hmem ar op args hsome) l) := by
  have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
    arityV_eq_inl E G C j w p hmem ar op args hsome
  have e1 : valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) l =
      (match h : valDataEq E G C j w p with
        | some ⟨ar', op', args'⟩ =>
            args' (Fin.cast (by simp [arityV, h, Option_map_getD_some]) l)
        | none => .constant 0) := rfl
  have hval : valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) l =
      args (Fin.cast har l) := by
    rw [e1]
    split
    next a b c d =>
      have hEq : (some ⟨a, b, c⟩ : Option (Σ ar : ℕ,
          Blueprint.BoundedAnalyticOperation ar ×
          (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
          some ⟨ar, op, args⟩ := d.symm.trans hsome
      cases hEq
      rfl
    next a =>
      simp [hsome] at a
  rw [hval]

/-- Value-stage argument evals agree with node argument evals (margin side). -/
private theorem valArgV_eval_inr (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEqMg E G C j w)
    (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
    (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (hsome : valDataMg E G C j w p = some ⟨ar, op, args⟩)
    (x : Blueprint.Space (a + n + extra))
    (l : Fin (arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) :
    (valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) l).eval
      (RpowElim.liftM_rpow E G C x) =
    (fun l' : Fin ar => (args l').eval (RpowElim.liftM_rpow E G C x))
      (Fin.cast (arityV_eq_inr E G C j w p hmem ar op args hsome) l) := by
  have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
    arityV_eq_inr E G C j w p hmem ar op args hsome
  have e1 : valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) l =
      (match h : valDataMg E G C j w p with
        | some ⟨ar', op', args'⟩ =>
            args' (Fin.cast (by simp [arityV, h, Option_map_getD_some]) l)
        | none => .constant 0) := rfl
  have hval : valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) l =
      args (Fin.cast har l) := by
    rw [e1]
    split
    next a b c d =>
      have hEq : (some ⟨a, b, c⟩ : Option (Σ ar : ℕ,
          Blueprint.BoundedAnalyticOperation ar ×
          (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
          some ⟨ar, op, args⟩ := d.symm.trans hsome
      cases hEq
      rfl
    next a =>
      simp [hsome] at a
  rw [hval]

/-- Each value block is uniformly bounded along the corner subsequence. -/
private theorem block_bound (v : ValIdx E G C) :
    ∃ B : ℝ, ∀ (l : Fin (arityV E G C v)) (q : ℕ),
      |(valArgV E G C v l).eval
        (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))| ≤ B := by
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ := valData_some_inl E G C j w p hmem
      refine ⟨‖op.center‖ + op.radius, fun l q => ?_⟩
      have hM : JetReduction.BaseM E G C (sequence (C.subsequence q)) :=
        seqBaseM_full E G C q
      have hball : (fun l' : Fin ar => (args l').eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))) ∈
          Metric.ball op.center op.radius := by
        obtain ⟨ar', op', args', hsome', hball'⟩ :=
          args_ball_eq E G C j w p hmem _ hM
        have hT : (⟨ar', op', args'⟩ : Σ ar : ℕ,
            Blueprint.BoundedAnalyticOperation ar ×
            (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))) =
            ⟨ar, op, args⟩ :=
          Option.some_inj.mp (hsome'.symm.trans hsome)
        have hAr : ar' = ar := congrArg Sigma.fst hT
        subst hAr
        have hPair : (op', args') = (op, args) := by
          injection hT
        have hOp : op' = op := congrArg Prod.fst hPair
        have hArgs : args' = args := congrArg Prod.snd hPair
        subst hOp
        subst hArgs
        exact hball'
      have hcast := arityV_eq_inl E G C j w p hmem ar op args hsome
      have hval := valArgV_eval_inl E G C j w p hmem ar op args hsome
        (sequence (C.subsequence q)) l
      rw [hval]
      set tup : Fin ar → ℝ :=
        fun l' => (args l').eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence q))) with htup
      have hball' : tup ∈ Metric.ball op.center op.radius := by
        simpa [← htup] using hball
      have hlt : dist tup op.center < op.radius := hball'
      have hcoord : dist (tup (Fin.cast hcast l)) (op.center (Fin.cast hcast l)) ≤
          dist tup op.center := by
        have heq : ‖(tup - op.center) (Fin.cast hcast l)‖ ≤ ‖tup - op.center‖ :=
          norm_le_pi_norm (tup - op.center) (Fin.cast hcast l)
        simpa [dist_eq_norm, Pi.sub_apply] using heq
      calc |(fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C (sequence (C.subsequence q))))
            (Fin.cast hcast l)|
          = ‖tup (Fin.cast hcast l)‖ := by
            rw [htup]
            exact (Real.norm_eq_abs _).symm
        _ ≤ ‖tup (Fin.cast hcast l) - op.center (Fin.cast hcast l)‖ +
              ‖op.center (Fin.cast hcast l)‖ := by
            have hdecomp : tup (Fin.cast hcast l) =
                (tup (Fin.cast hcast l) - op.center (Fin.cast hcast l)) +
                op.center (Fin.cast hcast l) := by
              rw [sub_add_cancel]
            conv_lhs => rw [hdecomp]
            exact norm_add_le _ _
        _ = dist (tup (Fin.cast hcast l)) (op.center (Fin.cast hcast l)) +
              ‖op.center (Fin.cast hcast l)‖ := by
            rw [dist_eq_norm]
        _ ≤ op.radius + ‖op.center‖ := by
            have h2 : ‖op.center (Fin.cast hcast l)‖ ≤ ‖op.center‖ :=
              norm_le_pi_norm op.center (Fin.cast hcast l)
            linarith [hlt, hcoord, h2]
        _ = ‖op.center‖ + op.radius := by ring
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ := valData_some_inr E G C j w p hmem
      refine ⟨‖op.center‖ + op.radius, fun l q => ?_⟩
      have hM : JetReduction.BaseM E G C (sequence (C.subsequence q)) :=
        seqBaseM_full E G C q
      have hball : (fun l' : Fin ar => (args l').eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))) ∈
          Metric.ball op.center op.radius := by
        obtain ⟨ar', op', args', hsome', hball'⟩ :=
          args_ball_mg E G C j w p hmem _ hM
        have hT : (⟨ar', op', args'⟩ : Σ ar : ℕ,
            Blueprint.BoundedAnalyticOperation ar ×
            (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))) =
            ⟨ar, op, args⟩ :=
          Option.some_inj.mp (hsome'.symm.trans hsome)
        have hAr : ar' = ar := congrArg Sigma.fst hT
        subst hAr
        have hPair : (op', args') = (op, args) := by
          injection hT
        have hOp : op' = op := congrArg Prod.fst hPair
        have hArgs : args' = args := congrArg Prod.snd hPair
        subst hOp
        subst hArgs
        exact hball'
      have hcast := arityV_eq_inr E G C j w p hmem ar op args hsome
      have hval := valArgV_eval_inr E G C j w p hmem ar op args hsome
        (sequence (C.subsequence q)) l
      rw [hval]
      set tup : Fin ar → ℝ :=
        fun l' => (args l').eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence q))) with htup
      have hball' : tup ∈ Metric.ball op.center op.radius := by
        simpa [← htup] using hball
      have hlt : dist tup op.center < op.radius := hball'
      have hcoord : dist (tup (Fin.cast hcast l)) (op.center (Fin.cast hcast l)) ≤
          dist tup op.center := by
        have heq : ‖(tup - op.center) (Fin.cast hcast l)‖ ≤ ‖tup - op.center‖ :=
          norm_le_pi_norm (tup - op.center) (Fin.cast hcast l)
        simpa [dist_eq_norm, Pi.sub_apply] using heq
      calc |(fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C (sequence (C.subsequence q))))
            (Fin.cast hcast l)|
          = ‖tup (Fin.cast hcast l)‖ := by
            rw [htup]
            exact (Real.norm_eq_abs _).symm
        _ ≤ ‖tup (Fin.cast hcast l) - op.center (Fin.cast hcast l)‖ +
              ‖op.center (Fin.cast hcast l)‖ := by
            have hdecomp : tup (Fin.cast hcast l) =
                (tup (Fin.cast hcast l) - op.center (Fin.cast hcast l)) +
                op.center (Fin.cast hcast l) := by
              rw [sub_add_cancel]
            conv_lhs => rw [hdecomp]
            exact norm_add_le _ _
        _ = dist (tup (Fin.cast hcast l)) (op.center (Fin.cast hcast l)) +
              ‖op.center (Fin.cast hcast l)‖ := by
            rw [dist_eq_norm]
        _ ≤ op.radius + ‖op.center‖ := by
            have h2 : ‖op.center (Fin.cast hcast l)‖ ≤ ‖op.center‖ :=
              norm_le_pi_norm op.center (Fin.cast hcast l)
            linarith [hlt, hcoord, h2]
        _ = ‖op.center‖ + op.radius := by ring

/-- The analytic-block value tuples are uniformly bounded along the subsequence. -/
private theorem analyticVals_bounded :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ q, analyticValsV E G C (sequence (C.subsequence q)) ∈
      Metric.closedBall 0 R := by
  choose Bblock hBblock using block_bound E G C
  have hfin : ((Finset.univ.image Bblock) : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨R, hR⟩ := hfin.bddAbove
  have hRu : ∀ v, Bblock v ≤ R := fun v =>
    hR (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
  refine ⟨max R 0, le_max_right _ _, fun q => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr ?_
  intro b
  obtain ⟨⟨v, l⟩, hb⟩ :=
    (Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have hocc : occBlockV E G C v l =
      (Fintype.equivFin _) ⟨v, l⟩ := occBlockV_apply E G C v l
  have heq : analyticValsV E G C (sequence (C.subsequence q)) b =
      (valArgV E G C v l).eval
        (RpowElim.liftM_rpow E G C (sequence (C.subsequence q))) := by
    rw [← hb, ← hocc]
    exact analyticValsV_block E G C _ v l
  rw [heq, Real.norm_eq_abs]
  exact le_trans (le_trans (hBblock v l q) (hRu v)) (le_max_left _ _)

/-- Each analytic value is uniformly bounded along the corner subsequence. -/
private theorem val_bound (v : ValIdx E G C) :
    ∃ B : ℝ, ∀ q : ℕ,
      |valVals E G C (sequence (C.subsequence q)) (valSlot E G C v)| ≤ B := by
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ := valData_some_inl E G C j w p hmem
      have hcomp : IsCompact (Metric.closedBall op.center op.radius) :=
        isCompact_closedBall _ _
      have hsub : Metric.closedBall op.center op.radius ⊆
          Metric.ball op.center (2 * op.radius) :=
        Metric.closedBall_subset_ball (by linarith [op.radius_positive])
      have hcont : ContinuousOn op.value (Metric.closedBall op.center op.radius) :=
        op.analytic.continuousOn.mono hsub
      have hbdd := (hcomp.image_of_continuousOn hcont).isBounded
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
      refine ⟨R, fun q => ?_⟩
      have hM : JetReduction.BaseM E G C (sequence (C.subsequence q)) :=
        seqBaseM_full E G C q
      obtain ⟨ar', op', args', hsome', hball'⟩ :=
        args_ball_eq E G C j w p hmem _ hM
      have hT : (⟨ar', op', args'⟩ : Σ ar : ℕ,
          Blueprint.BoundedAnalyticOperation ar ×
          (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))) =
          ⟨ar, op, args⟩ :=
        Option.some_inj.mp (hsome'.symm.trans hsome)
      have hAr : ar' = ar := congrArg Sigma.fst hT
      subst hAr
      have hPair : (op', args') = (op, args) := by
        injection hT
      have hOp : op' = op := congrArg Prod.fst hPair
      have hArgs : args' = args := congrArg Prod.snd hPair
      rw [hOp, hArgs] at hball' hsome'
      have hslot : valVals E G C (sequence (C.subsequence q))
          (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l => (args l).eval
            (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))) := by
        have hvs := valVals_slot_eq E G C (sequence (C.subsequence q)) j w p hmem
        rw [hsome'] at hvs
        simpa [Option_map_getD_some] using hvs
      rw [hslot]
      have hmemBall : (fun l => (args l).eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))) ∈
          Metric.closedBall op.center op.radius :=
        Metric.ball_subset_closedBall hball'
      have himg : op.value (fun l => (args l).eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))) ∈
          op.value '' Metric.closedBall op.center op.radius :=
        Set.mem_image_of_mem _ hmemBall
      have hclosed := hR himg
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hclosed
      exact hclosed
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ := valData_some_inr E G C j w p hmem
      have hcomp : IsCompact (Metric.closedBall op.center op.radius) :=
        isCompact_closedBall _ _
      have hsub : Metric.closedBall op.center op.radius ⊆
          Metric.ball op.center (2 * op.radius) :=
        Metric.closedBall_subset_ball (by linarith [op.radius_positive])
      have hcont : ContinuousOn op.value (Metric.closedBall op.center op.radius) :=
        op.analytic.continuousOn.mono hsub
      have hbdd := (hcomp.image_of_continuousOn hcont).isBounded
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
      refine ⟨R, fun q => ?_⟩
      have hM : JetReduction.BaseM E G C (sequence (C.subsequence q)) :=
        seqBaseM_full E G C q
      obtain ⟨ar', op', args', hsome', hball'⟩ :=
        args_ball_mg E G C j w p hmem _ hM
      have hT : (⟨ar', op', args'⟩ : Σ ar : ℕ,
          Blueprint.BoundedAnalyticOperation ar ×
          (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))) =
          ⟨ar, op, args⟩ :=
        Option.some_inj.mp (hsome'.symm.trans hsome)
      have hAr : ar' = ar := congrArg Sigma.fst hT
      subst hAr
      have hPair : (op', args') = (op, args) := by
        injection hT
      have hOp : op' = op := congrArg Prod.fst hPair
      have hArgs : args' = args := congrArg Prod.snd hPair
      rw [hOp, hArgs] at hball' hsome'
      have hslot : valVals E G C (sequence (C.subsequence q))
          (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l => (args l).eval
            (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))) := by
        have hvs := valVals_slot_eq_mg E G C (sequence (C.subsequence q)) j w p hmem
        rw [hsome'] at hvs
        simpa [Option_map_getD_some] using hvs
      rw [hslot]
      have hmemBall : (fun l => (args l).eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))) ∈
          Metric.closedBall op.center op.radius :=
        Metric.ball_subset_closedBall hball'
      have himg : op.value (fun l => (args l).eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence q)))) ∈
          op.value '' Metric.closedBall op.center op.radius :=
        Set.mem_image_of_mem _ hmemBall
      have hclosed := hR himg
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hclosed
      exact hclosed

/-- The analytic value tuples are uniformly bounded along the subsequence. -/
private theorem valVals_bounded :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ q, valVals E G C (sequence (C.subsequence q)) ∈
      Metric.closedBall 0 R := by
  choose Bval hBval using val_bound E G C
  have hfin : ((Finset.univ.image Bval) : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨R, hR⟩ := hfin.bddAbove
  have hRu : ∀ v, Bval v ≤ R := fun v =>
    hR (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
  refine ⟨max R 0, le_max_right _ _, fun q => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr ?_
  intro b
  obtain ⟨v, hb⟩ := (Fintype.equivFin (ValIdx E G C)).surjective b
  have heq : valSlot E G C v = b := hb
  rw [← heq, Real.norm_eq_abs]
  exact le_trans (hBval v q) (le_trans (hRu v) (le_max_left _ _))

/-- One common subsequence makes all block and value tuples converge. -/
private theorem bw_refine :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∃ limA, Tendsto (fun q => analyticValsV E G C (sequence (C.subsequence (φ q))))
        atTop (nhds limA)) ∧
      (∃ limV, Tendsto (fun q => valVals E G C (sequence (C.subsequence (φ q))))
        atTop (nhds limV)) := by
  obtain ⟨R₁, _, hmem₁⟩ := analyticVals_bounded E G C
  obtain ⟨limA, _, φ₁, hφ₁, hconvA⟩ :=
    IsCompact.tendsto_subseq (isCompact_closedBall 0 R₁) (fun q => hmem₁ q)
  obtain ⟨R₂, _, hmem₂⟩ := valVals_bounded E G C
  obtain ⟨limV, _, φ₂, hφ₂, hconvV⟩ :=
    IsCompact.tendsto_subseq (isCompact_closedBall 0 R₂) (fun q => hmem₂ (φ₁ q))
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ⟨limA, ?_⟩, ⟨limV, ?_⟩⟩
  · have hcomp : (fun q => analyticValsV E G C (sequence (C.subsequence ((φ₁ ∘ φ₂) q)))) =
        (fun q => analyticValsV E G C (sequence (C.subsequence (φ₁ q)))) ∘ φ₂ := rfl
    rw [hcomp]
    exact hconvA.comp hφ₂.tendsto_atTop
  · have hcomp : (fun q => valVals E G C (sequence (C.subsequence ((φ₁ ∘ φ₂) q)))) =
        (fun q => valVals E G C (sequence (C.subsequence (φ₁ q)))) ∘ φ₂ := rfl
    rw [hcomp]
    exact hconvV

/-- Per-kernel bounded corners from the jet corner. -/
noncomputable def cornerBCC (j : UsedOld E) :=
  Classical.choice (C.bounded j.1 j.2)

/-- Branch coordinates converge along any refinement of the corner subsequence. -/
private theorem branchTuple_converges (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ blim : Blueprint.Space (branchAdded E G C),
      Tendsto (fun q => branchTuple E G C (sequence (C.subsequence (φ q)))) atTop
        (nhds blim) := by
  classical
  have hper : ∀ c : BranchCoords E G C,
      Tendsto (fun q => branchTuple E G C (sequence (C.subsequence (φ q)))
        (branchPos E G C c)) atTop
        (nhds ((cornerBCC E G C c.1).limit (Fin.natAdd _ c.2))) := by
    rintro ⟨j, m⟩
    have hconv := (cornerBCC E G C (⟨j, m⟩ : BranchCoords E G C).1).converges.comp
      hφ.tendsto_atTop
    have hcoord := ((continuous_apply
      (Fin.natAdd _ (⟨j, m⟩ : BranchCoords E G C).2)).tendsto _).comp hconv
    simpa [Function.comp_def, Function.comp_apply, branchTuple_pos, oldArgs,
      Fin.append_right] using hcoord
  have hpos : ∀ b : Fin (branchAdded E G C),
      branchPos E G C ((Fintype.equivFin (BranchCoords E G C)).symm b) = b := by
    intro b
    simp only [branchPos, Equiv.toEmbedding_apply]
    exact Equiv.apply_symm_apply _ _
  refine ⟨fun b => (cornerBCC E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1).limit
    (Fin.natAdd _ ((Fintype.equivFin (BranchCoords E G C)).symm b).2), ?_⟩
  rw [tendsto_pi_nhds]
  intro b
  have h := hper ((Fintype.equivFin (BranchCoords E G C)).symm b)
  rwa [hpos b] at h

/-- Root values converge along any refinement with convergent branches. -/
private theorem rootVals_converges (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (blim : Blueprint.Space (branchAdded E G C))
    (hbranch : Tendsto (fun q => branchTuple E G C (sequence (C.subsequence (φ q)))) atTop
      (nhds blim)) :
    ∃ rlim : Blueprint.Space (RpowElim.rd E G C),
      Tendsto (fun q => RpowElim.rootVals E G C (sequence (C.subsequence (φ q)))) atTop
        (nhds rlim) := by
  classical
  have hx : Tendsto (fun q => sequence (C.subsequence (φ q))) atTop
      (nhds C.originalLimit) :=
    C.original_converges.comp hφ.tendsto_atTop
  have hmid : ∀ k : Fin (RpowElim.rd E G C),
      Tendsto (fun q => (Fin.append (sequence (C.subsequence (φ q)))
        (branchTuple E G C (sequence (C.subsequence (φ q)))))
        (RpowElim.rootBase E G C k)) atTop
        (nhds ((Fin.append C.originalLimit blim) (RpowElim.rootBase E G C k))) := by
    intro k
    obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
        finSumFinEquiv t = RpowElim.rootBase E G C k :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    cases t with
    | inl i =>
        have hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i := by
          rw [← ht]
          exact finSumFinEquiv_apply_left _
        have hlim : (Fin.append C.originalLimit blim) (RpowElim.rootBase E G C k) =
            C.originalLimit i := by
          rw [hk, Fin.append_left]
        rw [hlim]
        have hxi : Tendsto (fun q => (sequence (C.subsequence (φ q))) i) atTop
            (nhds (C.originalLimit i)) :=
          ((continuous_apply i).tendsto _).comp hx
        simpa [Fin.append_left, hk] using hxi
    | inr b =>
        have hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b := by
          rw [← ht]
          exact finSumFinEquiv_apply_right _
        have hlim : (Fin.append C.originalLimit blim) (RpowElim.rootBase E G C k) =
            blim b := by
          rw [hk, Fin.append_right]
        rw [hlim]
        have hbr : Tendsto (fun q => branchTuple E G C (sequence (C.subsequence (φ q))) b)
            atTop (nhds (blim b)) :=
          ((continuous_apply b).tendsto _).comp hbranch
        simpa [Fin.append_right, hk] using hbr
  have hpos : ∀ (k : Fin (RpowElim.rd E G C)) (q : ℕ), 0 <
      (Fin.append (sequence (C.subsequence (φ q)))
        (branchTuple E G C (sequence (C.subsequence (φ q)))))
        (RpowElim.rootBase E G C k) := by
    intro k q
    exact RpowElim.rootPositive_rpow E G C _ (seqBaseM_full E G C _) k
  refine ⟨fun k => Real.rpow ((Fin.append C.originalLimit blim) (RpowElim.rootBase E G C k))
    ((1 : ℝ) / RpowElim.rootB E G C k), ?_⟩
  rw [tendsto_pi_nhds]
  intro k
  have hnn : 0 ≤ (Fin.append C.originalLimit blim) (RpowElim.rootBase E G C k) :=
    ge_of_tendsto (hmid k) (Filter.Eventually.of_forall (fun q => le_of_lt (hpos k q)))
  have hM := _root_.Hilbert16.GeneratorJets.M4_proof
    (fun q => (Fin.append (sequence (C.subsequence (φ q)))
      (branchTuple E G C (sequence (C.subsequence (φ q)))))
      (RpowElim.rootBase E G C k))
    ((Fin.append C.originalLimit blim) (RpowElim.rootBase E G C k))
    (RpowElim.rootB E G C k)
    (RpowElim.rootB_pos E G C k) (hpos k) hnn (hmid k)
  simpa [RpowElim.rootVals] using hM

/-- Finite appends preserve convergence. -/
private theorem tendsto_append {m₁ m₂ : ℕ} {f₁ : ℕ → Blueprint.Space m₁}
    {f₂ : ℕ → Blueprint.Space m₂} {a₁ : Blueprint.Space m₁} {a₂ : Blueprint.Space m₂}
    (h₁ : Tendsto f₁ atTop (nhds a₁)) (h₂ : Tendsto f₂ atTop (nhds a₂)) :
    Tendsto (fun q => Fin.append (f₁ q) (f₂ q)) atTop (nhds (Fin.append a₁ a₂)) := by
  rw [tendsto_pi_nhds]
  intro i
  obtain ⟨t, ht⟩ : ∃ t : Fin m₁ ⊕ Fin m₂, finSumFinEquiv t = i :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl j =>
      have hi : i = Fin.castAdd m₂ j := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hi]
      have hfun : (fun q => Fin.append (f₁ q) (f₂ q) (Fin.castAdd m₂ j)) =
          (fun q => f₁ q j) := by
        funext q
        exact (Fin.append_left _ _) j
      rw [hfun]
      have hlim : (Fin.append a₁ a₂) (Fin.castAdd m₂ j) = a₁ j :=
        (Fin.append_left _ _) j
      rw [hlim]
      exact (((continuous_apply j).tendsto _).comp h₁)
  | inr j =>
      have hi : i = Fin.natAdd m₁ j := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hi]
      have hfun : (fun q => Fin.append (f₁ q) (f₂ q) (Fin.natAdd m₁ j)) =
          (fun q => f₂ q j) := by
        funext q
        exact (Fin.append_right _ _) j
      rw [hfun]
      have hlim : (Fin.append a₁ a₂) (Fin.natAdd m₁ j) = a₂ j :=
        (Fin.append_right _ _) j
      rw [hlim]
      exact (((continuous_apply j).tendsto _).comp h₂)

-- Fixed refinement and limits for the assembly (chosen once).
noncomputable def limPhi : ℕ → ℕ := Classical.choose (bw_refine E G C)

private theorem limPhi_mono : StrictMono (limPhi E G C) :=
  (Classical.choose_spec (bw_refine E G C)).1

private theorem limPhi_blockEx :
    ∃ limA, Tendsto (fun q => analyticValsV E G C (sequence (C.subsequence (limPhi E G C q))))
      atTop (nhds limA) :=
  (Classical.choose_spec (bw_refine E G C)).2.1

private theorem limPhi_valEx :
    ∃ limV, Tendsto (fun q => valVals E G C (sequence (C.subsequence (limPhi E G C q))))
      atTop (nhds limV) :=
  (Classical.choose_spec (bw_refine E G C)).2.2

noncomputable def limBlock : Blueprint.Space (atotV E G C) :=
  Classical.choose (limPhi_blockEx E G C)

private theorem limBlock_conv : Tendsto
    (fun q => analyticValsV E G C (sequence (C.subsequence (limPhi E G C q)))) atTop
    (nhds (limBlock E G C)) :=
  Classical.choose_spec (limPhi_blockEx E G C)

noncomputable def limVal : Blueprint.Space (vtot E G C) :=
  Classical.choose (limPhi_valEx E G C)

private theorem limVal_conv : Tendsto
    (fun q => valVals E G C (sequence (C.subsequence (limPhi E G C q)))) atTop
    (nhds (limVal E G C)) :=
  Classical.choose_spec (limPhi_valEx E G C)

noncomputable def limBranch : Blueprint.Space (branchAdded E G C) :=
  fun b => (cornerBCC E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1).limit
    (Fin.natAdd _ ((Fintype.equivFin (BranchCoords E G C)).symm b).2)

private theorem limBranch_conv : Tendsto
    (fun q => branchTuple E G C (sequence (C.subsequence (limPhi E G C q)))) atTop
    (nhds (limBranch E G C)) := by
  classical
  have hper : ∀ c : BranchCoords E G C,
      Tendsto (fun q => branchTuple E G C (sequence (C.subsequence (limPhi E G C q)))
        (branchPos E G C c)) atTop
        (nhds ((cornerBCC E G C c.1).limit (Fin.natAdd _ c.2))) := by
    rintro ⟨j, m⟩
    have hconv := (cornerBCC E G C (⟨j, m⟩ : BranchCoords E G C).1).converges.comp
      (limPhi_mono E G C).tendsto_atTop
    have hcoord := ((continuous_apply
      (Fin.natAdd _ (⟨j, m⟩ : BranchCoords E G C).2)).tendsto _).comp hconv
    simpa [Function.comp_def, Function.comp_apply, branchTuple_pos, oldArgs,
      Fin.append_right] using hcoord
  have hpos : ∀ b : Fin (branchAdded E G C),
      branchPos E G C ((Fintype.equivFin (BranchCoords E G C)).symm b) = b := by
    intro b
    simp only [branchPos, Equiv.toEmbedding_apply]
    exact Equiv.apply_symm_apply _ _
  rw [tendsto_pi_nhds]
  intro b
  have h := hper ((Fintype.equivFin (BranchCoords E G C)).symm b)
  rwa [hpos b] at h

noncomputable def limRoot : Blueprint.Space (RpowElim.rd E G C) :=
  Classical.choose (rootVals_converges E G C (limPhi E G C) (limPhi_mono E G C)
    (limBranch E G C) (limBranch_conv E G C))

private theorem limRoot_conv : Tendsto
    (fun q => RpowElim.rootVals E G C (sequence (C.subsequence (limPhi E G C q)))) atTop
    (nhds (limRoot E G C)) :=
  Classical.choose_spec (rootVals_converges E G C (limPhi E G C) (limPhi_mono E G C)
    (limBranch E G C) (limBranch_conv E G C))

/-- The full stage-2 limit point. -/
noncomputable def limFull : Blueprint.Space ((a + n + extra) + addC_full2 E G C) :=
  Fin.append C.originalLimit (Fin.append (limBranch E G C)
    (Fin.append (limRoot E G C)
      (Fin.append (limBlock E G C) (limVal E G C))))

/-- Stage-2 lifts converge to the full limit along the fixed refinement. -/
private theorem liftM_full2_converges :
    Tendsto (fun q => liftM_full2 E G C (sequence (C.subsequence (limPhi E G C q)))) atTop
      (nhds (limFull E G C)) := by
  have hx : Tendsto (fun q => sequence (C.subsequence (limPhi E G C q))) atTop
      (nhds C.originalLimit) :=
    C.original_converges.comp (limPhi_mono E G C).tendsto_atTop
  have h34 := tendsto_append (limBlock_conv E G C) (limVal_conv E G C)
  have h234 := tendsto_append (limRoot_conv E G C) h34
  have h1234 := tendsto_append (limBranch_conv E G C) h234
  have hall := tendsto_append hx h1234
  exact hall

/-- Base points converge along the fixed refinement. -/
private theorem seqPhi_converges :
    Tendsto (fun q => sequence (C.subsequence (limPhi E G C q))) atTop
      (nhds C.originalLimit) :=
  C.original_converges.comp (limPhi_mono E G C).tendsto_atTop

/-- Old arguments converge to old arguments of the original limit. -/
private theorem oldArgs_lim (j : UsedOld E) :
    Tendsto (fun q => oldArgs E j (sequence (C.subsequence (limPhi E G C q)))) atTop
      (nhds (oldArgs E j C.originalLimit)) := by
  have hx := seqPhi_converges E G C
  have horig : Continuous (S.original extra) := by
    unfold Blueprint.OpenSystem.original
    exact continuous_pi fun _ => continuous_apply _
  have hargs : Continuous (fun y : Blueprint.Space (a + n) =>
      (E.call j.1).arguments y) := by
    unfold Blueprint.PrimitiveCall.arguments
    exact continuous_pi fun _ => continuous_apply _
  have hcont : Continuous (fun x : Blueprint.Space (a + n + extra) =>
      oldArgs E j x) := by
    unfold oldArgs
    exact hargs.comp horig
  exact (hcont.tendsto _).comp hx

/-- Corner limits agree with old arguments of the original limit on old blocks. -/
private theorem bccOld_char (j : UsedOld E) (i : Fin (E.call j.1).argumentCount) :
    (cornerBCC E G C j).limit (finSumFinEquiv (Sum.inl i)) =
      oldArgs E j C.originalLimit i := by
  classical
  have hconv := (cornerBCC E G C j).converges
  have hcomp := ((continuous_apply (finSumFinEquiv (Sum.inl i))).tendsto _).comp hconv
  have hold : Tendsto (fun q => oldArgs E j (sequence (C.subsequence q)) i) atTop
      (nhds (oldArgs E j C.originalLimit i)) := by
    have hx : Tendsto (fun q => sequence (C.subsequence q)) atTop
        (nhds C.originalLimit) := C.original_converges
    have horig : Continuous (S.original extra) := by
      unfold Blueprint.OpenSystem.original
      exact continuous_pi fun _ => continuous_apply _
    have hargs : Continuous (fun y : Blueprint.Space (a + n) =>
        (E.call j.1).arguments y) := by
      unfold Blueprint.PrimitiveCall.arguments
      exact continuous_pi fun _ => continuous_apply _
    have hcont : Continuous (fun x : Blueprint.Space (a + n + extra) =>
        oldArgs E j x) := by
      unfold oldArgs
      exact hargs.comp horig
    exact ((continuous_apply i).tendsto _).comp ((hcont.tendsto _).comp hx)
  -- normalize hcomp's function to old-argument form
  have hcomp2 : Tendsto (fun q => oldArgs E j (sequence (C.subsequence q)) i) atTop
      (nhds ((cornerBCC E G C j).limit (finSumFinEquiv (Sum.inl i)))) := by
    simpa [Function.comp_def, Function.comp_apply, Fin.append_right, Fin.append_left,
      finSumFinEquiv_apply_left, oldArgs, Blueprint.OpenSystem.original,
      Blueprint.PrimitiveCall.arguments] using hcomp
  exact tendsto_nhds_unique hcomp2 hold

/-- Stage-2 lifts agree with mid tuples at the limit through the embedding. -/
private theorem midEmb_limit (s : Fin (midDim E G C)) :
    limFull E G C (midEmb_full2 E G C s) =
      Fin.append C.originalLimit (limBranch E G C) s := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
      finSumFinEquiv t = s := ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (branchAdded E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hs, midEmb_full2_inl]
      simp only [limFull, Fin.append_left]
  | inr b =>
      have hs : s = Fin.natAdd (a + n + extra) b := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hs, midEmb_full2_inr]
      simp only [limFull, Fin.append_right, Fin.append_left]

/-- Stage-2 Q arguments agree with combined arguments at the full limit. -/
private theorem Q_full2_arguments_lim (k : Fin (Fintype.card (CombinedIdx E G C)))
    (l : Fin ((combinedCallsFin E G C k).argumentCount)) :
    (Q_full2 E G C k).arguments (limFull E G C) (Q_full2_argCount E G C k ▸ l) =
      (combinedCallsFin E G C k).arguments
        (Fin.append C.originalLimit (limBranch E G C)) l := by
  have hQ : (Q_full2 E G C k).arguments (limFull E G C)
      (Q_full2_argCount E G C k ▸ l) =
      (limFull E G C) ((Q_full2 E G C k).slot (Q_full2_argCount E G C k ▸ l)) := rfl
  have hR : (combinedCallsFin E G C k).arguments
      (Fin.append C.originalLimit (limBranch E G C)) l =
      (Fin.append C.originalLimit (limBranch E G C))
        ((combinedCallsFin E G C k).slot l) := rfl
  rw [hQ, hR]
  have hslot : (Q_full2 E G C k).slot (Q_full2_argCount E G C k ▸ l) =
      midEmb_full2 E G C ((combinedCallsFin E G C k).slot l) := rfl
  rw [hslot, midEmb_limit]

/-- Canonical index transport for combined arguments (single named form so all
transports match syntactically; opaque `Eq.rec` must be matched, never rewritten). -/
noncomputable def transportQ (j : UsedOld E)
    (k' : Fin (cornerRewriting E G C j).callCount)
    (l : Fin (((cornerRewriting E G C j).call k').argumentCount)) :
    Fin ((Q_full2 E G C (combinedIdx E G C j k')).argumentCount) :=
  Q_full2_argCount E G C _ ▸
    ((combinedCallsFin_argCount E G C j k').symm ▸ l)

/-- Combined arguments at the full limit equal rewriting arguments at corner
limits, pointwise (transports make the index types match). -/
private theorem fin_transport_heq_general {n m : ℕ} (h : n = m)
    (i : Fin m) : HEq (h.symm ▸ i : Fin n) i := by
  cases h
  rfl

private theorem midCornerBCC_emb (j : UsedOld E)
    (s : Fin ((E.call j.1).argumentCount + (cornerRewriting E G C j).extra)) :
    (Fin.append C.originalLimit (limBranch E G C)) (embCorner E G C j s) =
      (cornerBCC E G C j).limit s := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (E.call j.1).argumentCount ⊕
      Fin (cornerRewriting E G C j).extra, finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = finSumFinEquiv (Sum.inl i) := ht.symm
      rw [hs, embCorner_inl, Fin.append_left, embCornerLeft_apply,
        finSumFinEquiv_apply_left]
      have hold : C.originalLimit (Fin.castAdd extra ((E.call j.1).slot i)) =
          oldArgs E j C.originalLimit i := by
        simp [oldArgs, Blueprint.OpenSystem.original,
          Blueprint.PrimitiveCall.arguments]
      exact hold.trans (bccOld_char E G C j i).symm
  | inr m =>
      have hs : s = finSumFinEquiv (Sum.inr m) := ht.symm
      rw [hs, embCorner_inr, Fin.append_right, finSumFinEquiv_apply_right]
      have hc : branchCore E G C j m = branchPos E G C ⟨j, m⟩ := rfl
      rw [hc]
      simp only [limBranch, branchPos, Equiv.toEmbedding_apply]
      have hcoord :
          (Fintype.equivFin (BranchCoords E G C)).symm
            ((Fintype.equivFin (BranchCoords E G C)) ⟨j, m⟩) = ⟨j, m⟩ :=
        Equiv.symm_apply_apply _ _
      exact congrArg (fun b : BranchCoords E G C =>
        (cornerBCC E G C b.1).limit
          (Fin.natAdd (E.call b.1.1).argumentCount b.2)) hcoord
private theorem combinedArgs_lim_apply (j : UsedOld E)
    (k' : Fin (cornerRewriting E G C j).callCount)
    (l : Fin (((cornerRewriting E G C j).call k').argumentCount)) :
    (Q_full2 E G C (combinedIdx E G C j k')).arguments (limFull E G C)
      (transportQ E G C j k' l) =
    (((cornerRewriting E G C j).call k').arguments
      ((cornerBCC E G C j).limit)) l := by
  classical
  have hCount := combinedCallsFin_argCount E G C j k'
  have hLim := Q_full2_arguments_lim E G C (combinedIdx E G C j k')
    (hCount.symm ▸ l)
  unfold transportQ
  rw [hLim]
  have hIdx : combinedCallsFin E G C (combinedIdx E G C j k') =
      combinedCalls E G C ⟨j, k'⟩ := by
    simp only [combinedCallsFin, combinedIdx]
    rw [Equiv.symm_apply_apply]
  have hArgs := args_heq_general _ _ hIdx
    (Fin.append C.originalLimit (limBranch E G C))
  have hIndex := fin_transport_heq_general hCount l
  have hValueEq := congr_heq hArgs hIndex
  rw [hValueEq]
  change (Fin.append C.originalLimit (limBranch E G C))
      (embCorner E G C j (((cornerRewriting E G C j).call k').slot l)) =
    (cornerBCC E G C j).limit (((cornerRewriting E G C j).call k').slot l)
  exact midCornerBCC_emb E G C j (((cornerRewriting E G C j).call k').slot l)

/-- Canonical transported Q-arguments tuple over rewriting indices. -/
noncomputable def QargsR (j : UsedOld E)
    (k' : Fin (cornerRewriting E G C j).callCount) :
    Blueprint.Space (((cornerRewriting E G C j).call k').argumentCount) :=
  fun l => (Q_full2 E G C (combinedIdx E G C j k')).arguments (limFull E G C)
    (transportQ E G C j k' l)

/-- Test whether direct combined counts are definitionally equal. -/
private theorem count_direct_test (j : UsedOld E)
    (k' : Fin (cornerRewriting E G C j).callCount) :
    (combinedCalls E G C ⟨j, k'⟩).argumentCount =
      (((cornerRewriting E G C j).call k').argumentCount) := rfl

end LimitStage

namespace QuotientStage

open LimitStage

/-- An analytic extension of one primitive transfer gives a local quotient
for every independent jet of that transfer. -/
private theorem primitiveQuotient_of_extension {D : ℕ}
    (P : Blueprint.PrimitiveCall D)
    (w : List (Fin P.argumentCount))
    (z₀ : Blueprint.Space D)
    (U : Set (Blueprint.Space P.argumentCount))
    (f : Blueprint.Space P.argumentCount → ℝ)
    (hUopen : IsOpen U)
    (hz₀ : P.arguments z₀ ∈ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hagree : ∀ y ∈ U ∩ P.primitive.kernel.domain,
      f y = P.primitive.kernel.transfer y) :
    ∃ num den : Blueprint.Space D → ℝ,
    ∃ W : Set (Blueprint.Space D),
      AnalyticAt ℝ num z₀ ∧ AnalyticAt ℝ den z₀ ∧
      IsOpen W ∧ z₀ ∈ W ∧
      ∀ z : Blueprint.Space D, z ∈ W →
        P.arguments z ∈ P.primitive.kernel.domain →
        (Blueprint.independentJet w P.primitive.kernel.transfer (P.arguments z) =
          num z / den z ∧ den z ≠ 0) := by
  let arg : Blueprint.Space D →L[ℝ] Blueprint.Space P.argumentCount :=
    ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (P.slot l)
  have harg (z : Blueprint.Space D) : arg z = P.arguments z := by
    funext l
    rfl
  let num : Blueprint.Space D → ℝ := fun z =>
    Blueprint.independentJet w f (arg z)
  let den : Blueprint.Space D → ℝ := fun _ => 1
  let W : Set (Blueprint.Space D) := arg ⁻¹' U
  have hnum : AnalyticAt ℝ num z₀ := by
    have hjetOn : AnalyticOnNhd ℝ (Blueprint.independentJet w f) U :=
      Hilbert16.MatchingSystems.analyticOnNhd_independentJet w hUopen hf
    have hjet : AnalyticAt ℝ (Blueprint.independentJet w f) (arg z₀) :=
      hjetOn (arg z₀) (by rw [harg]; exact hz₀)
    change AnalyticAt ℝ ((Blueprint.independentJet w f) ∘ arg) z₀
    exact hjet.comp (arg.analyticAt z₀)
  have hden : AnalyticAt ℝ den z₀ := by
    exact analyticAt_const
  have hWopen : IsOpen W := by
    exact IsOpen.preimage arg.continuous hUopen
  have hz₀W : z₀ ∈ W := by
    change arg z₀ ∈ U
    rw [harg]
    exact hz₀
  refine ⟨num, den, W, hnum, hden, hWopen, hz₀W, ?_⟩
  intro z hz hdom
  have hargU : arg z ∈ U := hz
  have hargDom : arg z ∈ P.primitive.kernel.domain := by
    rw [harg]
    exact hdom
  have hfg : f =ᶠ[𝓝 (arg z)] P.primitive.kernel.transfer := by
    filter_upwards [(hUopen.inter P.primitive.kernel.domain_open).mem_nhds
      ⟨hargU, hargDom⟩] with y hy
    exact hagree y hy
  have hjet := Hilbert16.GeneratorJets.ProjectionJets.jet_agree
    w f P.primitive.kernel.transfer (arg z) hfg
  constructor
  · dsimp [num, den]
    simp only [div_one]
    rw [harg]
    exact hjet.symm
  · simp [den]

private theorem heq_symm_general {α β : Sort _} {x : α} {y : β}
    (h : HEq x y) : HEq y x := by
  cases h
  rfl

private theorem heq_trans_general {α β γ : Sort _} {x : α} {y : β} {z : γ}
    (hxy : HEq x y) (hyz : HEq y z) : HEq x z := by
  cases hxy
  cases hyz
  rfl

private theorem primitive_heq_of_call_eq {D : ℕ}
    (P Q : Blueprint.PrimitiveCall D) (h : P = Q) : HEq P.primitive Q.primitive := by
  cases h
  rfl

private theorem arguments_eq_of_call_eq {D : ℕ}
    (P Q : Blueprint.PrimitiveCall D) (h : P = Q)
    (z : Blueprint.Space D) (l : Fin P.argumentCount) :
    Q.arguments z ((congrArg (fun R : Blueprint.PrimitiveCall D => R.argumentCount) h) ▸ l) =
      P.arguments z l := by
  cases h
  rfl

private theorem kernel_heq_of_primitive_heq {a b : ℕ} (hcount : a = b)
    (P : Blueprint.AdmittedPrimitive a) (Q : Blueprint.AdmittedPrimitive b)
    (h : HEq P Q) : HEq P.kernel Q.kernel := by
  cases hcount
  cases h
  rfl

private theorem kernel_domain_heq_iff {a b : ℕ}
    (K₁ : Blueprint.ScalarKernel a) (K₂ : Blueprint.ScalarKernel b)
    (h : a = b) (hK : HEq K₁ K₂)
    (x : Blueprint.Space a) (y : Blueprint.Space b) (hxy : HEq x y) :
    (x ∈ K₁.domain) ↔ (y ∈ K₂.domain) := by
  cases h
  cases hK
  cases hxy
  rfl

private theorem kernel_transfer_heq_apply {a b : ℕ}
    (K₁ : Blueprint.ScalarKernel a) (K₂ : Blueprint.ScalarKernel b)
    (h : a = b) (hK : HEq K₁ K₂)
    (x : Blueprint.Space a) (y : Blueprint.Space b) (hxy : HEq x y) :
    K₁.transfer x = K₂.transfer y := by
  cases h
  cases hK
  cases hxy
  rfl

private theorem castSpace_heq {a b : ℕ} (h : a = b) (x : Blueprint.Space a) :
    HEq x (fun j : Fin b => x (Fin.cast h.symm j)) := by
  cases h
  rfl

private theorem fin_cast_chain {a b c d : ℕ}
    (h₀ : a = b) (h₁ : a = c) (h₂ : c = d) (i : Fin d) :
    Fin.cast ((h₀.symm.trans (h₁.trans h₂)).symm) i =
      h₀ ▸ (h₁ ▸ (h₂.symm ▸ i)) := by
  cases h₀
  cases h₁
  cases h₂
  rfl

/-- Quotient data for one primitive node over the stage-2 family.
The numerator/denominator are analytic at the full limit; on the base inside
a limit neighbourhood they represent the primitive jet with nonzero
denominator. The proof eliminates `rationalPower`/`analytic` first (they never
occur here) and replaces transfers by primitive extensions; transports must
match syntactically (opaque `Eq.rec` is never rewritten). -/
private theorem primQuotient (k : Fin (Fintype.card (CombinedIdx E G C)))
    (w : List (Fin ((Q_full2 E G C k).argumentCount))) :
    ∃ num den : Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ,
    ∃ W : Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C)),
      AnalyticAt ℝ num (LimitStage.limFull E G C) ∧
      AnalyticAt ℝ den (LimitStage.limFull E G C) ∧
      IsOpen W ∧ LimitStage.limFull E G C ∈ W ∧
      ∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x → liftM_full2 E G C x ∈ W →
        (Blueprint.TerminalExpression.primitive k w).RegularAt
          (liftM_full2 E G C x) →
        ((Blueprint.TerminalExpression.primitive k w).eval (liftM_full2 E G C x) =
          num (liftM_full2 E G C x) / den (liftM_full2 E G C x) ∧
          den (liftM_full2 E G C x) ≠ 0) := by
  classical
  let c := (Fintype.equivFin (CombinedIdx E G C)).symm k
  let j : UsedOld E := c.1
  let k' : Fin (cornerRewriting E G C j).callCount := c.2
  let R := (cornerRewriting E G C j).call k'
  let Q := Q_full2 E G C k
  let Q₀ := Q_full2 E G C (combinedIdx E G C j k')
  have hidx : combinedIdx E G C j k' = k := by
    dsimp [combinedIdx, j, k', c]
    exact Equiv.apply_symm_apply _ _
  have hQeq : Q₀ = Q := congrArg (Q_full2 E G C) hidx
  have hQcount : Q₀.argumentCount = Q.argumentCount :=
    congrArg (fun P : Blueprint.PrimitiveCall _ => P.argumentCount) hQeq
  have hRcount : (combinedCallsFin E G C (combinedIdx E G C j k')).argumentCount =
      R.argumentCount := combinedCallsFin_argCount E G C j k'
  have hQArg : Q₀.argumentCount =
      (combinedCallsFin E G C (combinedIdx E G C j k')).argumentCount :=
    Q_full2_argCount E G C _
  have hQ₀R : Q₀.argumentCount = R.argumentCount := hQArg.trans hRcount
  have hcount : Q.argumentCount = R.argumentCount := hQcount.symm.trans hQ₀R
  let T : Blueprint.Space Q.argumentCount →L[ℝ] Blueprint.Space R.argumentCount :=
    ContinuousLinearMap.pi fun l =>
      ContinuousLinearMap.proj (Fin.cast hcount.symm l)
  have htransport (l : Fin R.argumentCount) :
      Fin.cast hcount.symm l = hQcount ▸ transportQ E G C j k' l := by
    exact fin_cast_chain hQcount hQArg hRcount l
  have hargsLim : T (Q.arguments (limFull E G C)) =
      R.arguments ((cornerBCC E G C j).limit) := by
    funext l
    change Q.arguments (limFull E G C) (Fin.cast hcount.symm l) =
      R.arguments ((cornerBCC E G C j).limit) l
    rw [htransport]
    calc
      Q.arguments (limFull E G C) (hQcount ▸ transportQ E G C j k' l) =
          Q₀.arguments (limFull E G C) (transportQ E G C j k' l) :=
        arguments_eq_of_call_eq Q₀ Q hQeq (limFull E G C)
          (transportQ E G C j k' l)
      _ = R.arguments ((cornerBCC E G C j).limit) l :=
        combinedArgs_lim_apply E G C j k' l
  rcases (cornerBCC E G C j).primitive_extension k' with
    ⟨U, f, hU, hpoint, hf, hext⟩
  let UQ : Set (Blueprint.Space Q.argumentCount) := T ⁻¹' U
  let fQ : Blueprint.Space Q.argumentCount → ℝ := fun y => f (T y)
  have hUQ : IsOpen UQ := IsOpen.preimage T.continuous hU
  have hpointQ : Q.arguments (limFull E G C) ∈ UQ := by
    change T (Q.arguments (limFull E G C)) ∈ U
    rw [hargsLim]
    exact hpoint
  have hfQ : AnalyticOnNhd ℝ fQ UQ := by
    change AnalyticOnNhd ℝ (f ∘ T) UQ
    exact hf.comp (T.analyticOnNhd UQ) (by intro y hy; exact hy)
  have hcall : combinedCallsFin E G C (combinedIdx E G C j k') =
      combinedCalls E G C ⟨j, k'⟩ := by
    simp only [combinedCallsFin, combinedIdx]
    rw [Equiv.symm_apply_apply]
  have hprim₀ : HEq Q₀.primitive R.primitive := by
    change HEq
      (combinedCallsFin E G C (combinedIdx E G C j k')).primitive R.primitive
    have ht := primitive_heq_of_call_eq
      (combinedCallsFin E G C (combinedIdx E G C j k'))
      (combinedCalls E G C ⟨j, k'⟩) hcall
    exact ht
  have hprim : HEq Q.primitive R.primitive :=
    heq_trans_general (heq_symm_general
      (primitive_heq_of_call_eq Q₀ Q hQeq)) hprim₀
  have hkernel : HEq Q.primitive.kernel R.primitive.kernel :=
    kernel_heq_of_primitive_heq hcount Q.primitive R.primitive hprim
  have hextQ : ∀ y ∈ UQ ∩ Q.primitive.kernel.domain,
      fQ y = Q.primitive.kernel.transfer y := by
    intro y hy
    have hxy : HEq y (T y) := by
      simpa [T] using castSpace_heq hcount y
    have hdomain := kernel_domain_heq_iff Q.primitive.kernel R.primitive.kernel
      hcount hkernel y (T y) hxy
    have htransfer := kernel_transfer_heq_apply Q.primitive.kernel R.primitive.kernel
      hcount hkernel y (T y) hxy
    calc
      fQ y = f (T y) := rfl
      _ = R.primitive.kernel.transfer (T y) := hext (T y) ⟨hy.1, hdomain.mp hy.2⟩
      _ = Q.primitive.kernel.transfer y := htransfer.symm
  obtain ⟨num, den, W, hnum, hden, hW, hlim, hrep⟩ :=
    primitiveQuotient_of_extension Q w (limFull E G C) UQ fQ hUQ hpointQ hfQ hextQ
  refine ⟨num, den, W, hnum, hden, hW, hlim, ?_⟩
  intro x _hM hWlift hregular
  have hdomain : Q.arguments (liftM_full2 E G C x) ∈ Q.primitive.kernel.domain := by
    exact hregular
  have hresult := hrep (liftM_full2 E G C x) hWlift hdomain
  exact ⟨by simpa [Blueprint.TerminalExpression.eval] using hresult.1, hresult.2⟩

/-- Every rpow/analytic-free stage-2 expression has analytic quotient data at
the full limit, representing its evals with nonzero denominator on the base
inside a limit neighbourhood. -/
private theorem quotients_exist
    (e : Blueprint.TerminalExpression (Q_full2 E G C))
    (hR : RpowFree e) (hA : AnalyticFree e) :
    ∃ num den : Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ,
    ∃ W : Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C)),
      AnalyticAt ℝ num (LimitStage.limFull E G C) ∧
      AnalyticAt ℝ den (LimitStage.limFull E G C) ∧
      IsOpen W ∧ LimitStage.limFull E G C ∈ W ∧
      ∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x → liftM_full2 E G C x ∈ W →
        e.RegularAt (liftM_full2 E G C x) →
        (e.eval (liftM_full2 E G C x) =
          num (liftM_full2 E G C x) / den (liftM_full2 E G C x) ∧
          den (liftM_full2 E G C x) ≠ 0) := by
  induction e with
  | constant c =>
      refine ⟨fun _ => c, fun _ => 1, Set.univ, analyticAt_const, analyticAt_const,
        isOpen_univ, Set.mem_univ _, fun x _ _ _ => ?_⟩
      refine ⟨?_, one_ne_zero⟩
      simp only [Blueprint.TerminalExpression.eval, div_one]
  | coordinate i =>
      refine ⟨fun x => x i, fun _ => 1, Set.univ, ?_, analyticAt_const,
        isOpen_univ, Set.mem_univ _, fun x _ _ _ => ?_⟩
      · let coord : Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj i
        have hcoord : AnalyticAt ℝ
            (fun y : Blueprint.Space ((a + n + extra) + addC_full2 E G C) => y i)
            (LimitStage.limFull E G C) := by
          apply (coord.analyticAt (LimitStage.limFull E G C)).congr
          filter_upwards [] with y
          simp only [coord, ContinuousLinearMap.proj_apply]
        exact hcoord
      · refine ⟨?_, one_ne_zero⟩
        simp only [Blueprint.TerminalExpression.eval, div_one]
  | primitive k w =>
      exact primQuotient E G C k w
  | affineExponential cc cf =>
      refine ⟨fun x => Real.exp (cc + ∑ j, cf j * x j), fun _ => 1, Set.univ, ?_,
        analyticAt_const, isOpen_univ, Set.mem_univ _, fun x _ _ _ => ?_⟩
      · let linear : Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ :=
          ∑ j : Fin ((a + n + extra) + addC_full2 E G C),
            cf j • (ContinuousLinearMap.proj j)
        have hlinear (y : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
            linear y = ∑ j, cf j * y j := by
          simp only [linear, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
            smul_eq_mul]
        have harg : AnalyticAt ℝ
            (fun y : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              cc + linear y) (LimitStage.limFull E G C) :=
          analyticAt_const.add (linear.analyticAt (LimitStage.limFull E G C))
        have hcomp := analyticAt_rexp.comp harg
        apply hcomp.congr
        filter_upwards [] with y
        simp only [Function.comp_apply, Blueprint.TerminalExpression.eval, hlinear]
      · refine ⟨?_, one_ne_zero⟩
        simp only [Blueprint.TerminalExpression.eval, div_one]
  | rationalPower j q =>
      exact False.elim hR
  | add f g ihf ihg =>
      obtain ⟨nf, df, Wf, hnfA, hdfA, hWfO, hWfM, ihf⟩ := ihf hR.1 hA.1
      obtain ⟨ng, dg, Wg, hngA, hdgA, hWgO, hWgM, ihg⟩ := ihg hR.2 hA.2
      refine ⟨fun x => nf x * dg x + ng x * df x, fun x => df x * dg x,
        Wf ∩ Wg, (hnfA.mul hdgA).add (hngA.mul hdfA), hdfA.mul hdgA,
        hWfO.inter hWgO, Set.mem_inter hWfM hWgM, fun x hM hW hReg => ?_⟩
      simp only [Blueprint.TerminalExpression.RegularAt] at hReg
      obtain ⟨hfr, hgr⟩ := hReg
      have hmWf : liftM_full2 E G C x ∈ Wf := Set.mem_of_mem_inter_left hW
      have hmWg : liftM_full2 E G C x ∈ Wg := Set.mem_of_mem_inter_right hW
      obtain ⟨hef, hdfne⟩ := ihf x hM hmWf hfr
      obtain ⟨heg, hdgne⟩ := ihg x hM hmWg hgr
      refine ⟨?_, mul_ne_zero hdfne hdgne⟩
      simp only [Blueprint.TerminalExpression.eval]
      rw [hef, heg]
      field_simp
  | mul f g ihf ihg =>
      obtain ⟨nf, df, Wf, hnfA, hdfA, hWfO, hWfM, ihf⟩ := ihf hR.1 hA.1
      obtain ⟨ng, dg, Wg, hngA, hdgA, hWgO, hWgM, ihg⟩ := ihg hR.2 hA.2
      refine ⟨fun x => nf x * ng x, fun x => df x * dg x,
        Wf ∩ Wg, hnfA.mul hngA, hdfA.mul hdgA,
        hWfO.inter hWgO, Set.mem_inter hWfM hWgM, fun x hM hW hReg => ?_⟩
      simp only [Blueprint.TerminalExpression.RegularAt] at hReg
      obtain ⟨hfr, hgr⟩ := hReg
      have hmWf : liftM_full2 E G C x ∈ Wf := Set.mem_of_mem_inter_left hW
      have hmWg : liftM_full2 E G C x ∈ Wg := Set.mem_of_mem_inter_right hW
      obtain ⟨hef, hdfne⟩ := ihf x hM hmWf hfr
      obtain ⟨heg, hdgne⟩ := ihg x hM hmWg hgr
      refine ⟨?_, mul_ne_zero hdfne hdgne⟩
      simp only [Blueprint.TerminalExpression.eval]
      rw [hef, heg]
      field_simp
  | inv f ih =>
      obtain ⟨nf, df, Wf, hnfA, hdfA, hWfO, hWfM, ih⟩ := ih hR hA
      refine ⟨df, nf, Wf, hdfA, hnfA,
        hWfO, hWfM, fun x hM hW hReg => ?_⟩
      simp only [Blueprint.TerminalExpression.RegularAt] at hReg
      obtain ⟨hfr, hne⟩ := hReg
      obtain ⟨hef, hdfne⟩ := ih x hM hW hfr
      have hnfne : nf (liftM_full2 E G C x) ≠ 0 := by
        intro hz
        apply hne
        rw [hef, hz, zero_div]
      refine ⟨?_, hnfne⟩
      simp only [Blueprint.TerminalExpression.eval]
      rw [hef, inv_div]
  | analytic a op args =>
      exact False.elim hA

/-- Freeness descends to pointed subterms. -/
private theorem rpowFree_subterm {D qn : ℕ} {Q : Fin qn → Blueprint.PrimitiveCall D}
    (top s : Blueprint.TerminalExpression Q) (pre : List ℕ)
    (h : RpowFree top) (hsub : subtermAt top pre = some s) :
    RpowFree s := by
  induction pre generalizing s top with
  | nil =>
      simp only [subtermAt] at hsub
      have he : top = s := by simpa using hsub
      subst he
      exact h
  | cons k rest ih =>
      cases top with
      | constant c => simp [subtermAt] at hsub
      | coordinate j => simp [subtermAt] at hsub
      | primitive j w => simp [subtermAt] at hsub
      | affineExponential c a => simp [subtermAt] at hsub
      | rationalPower j q => simp [subtermAt] at hsub
      | add f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at hsub
            simp only [RpowFree] at h
            exact ih _ _ h.1 hsub
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at hsub
              simp only [RpowFree] at h
              exact ih _ _ h.2 hsub
            · simp [subtermAt, h0, h1] at hsub
      | mul f g =>
          by_cases h0 : k = 0
          · subst h0
            simp [subtermAt] at hsub
            simp only [RpowFree] at h
            exact ih _ _ h.1 hsub
          · by_cases h1 : k = 1
            · subst h1
              simp [subtermAt] at hsub
              simp only [RpowFree] at h
              exact ih _ _ h.2 hsub
            · simp [subtermAt, h0, h1] at hsub
      | inv f =>
          by_cases h0 : k = 4
          · subst h0
            simp [subtermAt] at hsub
            simp only [RpowFree] at h
            exact ih _ _ h hsub
          · simp [subtermAt, h0] at hsub
      | analytic a op args =>
          by_cases hl : k < a
          · simp [subtermAt, hl] at hsub
            simp only [RpowFree] at h
            exact ih _ _ (h ⟨k, hl⟩) hsub
          · simp [subtermAt, hl] at hsub

/-- Nested elimination plus quotients for a subterm argument (generic in the
jet top; slots are inherited through extended paths). -/
private theorem blockQuotientAux
    (top : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (slotOfTop : List ℕ → Option (Fin (addC_full2 E G C)))
    (hslotTop : ∀ (x : Blueprint.Space (a + n + extra)) (hM : JetReduction.BaseM E G C x)
      (p : List ℕ) (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
      (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)),
      subtermAt top p = some (Blueprint.TerminalExpression.analytic ar op args) →
      ∃ s, slotOfTop p = some s ∧
      liftM_full2 E G C x (Fin.natAdd (a + n + extra) s) =
        op.value (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)))
    (hTopFree : RpowFree top)
    (hTopReg : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x),
      top.RegularAt (RpowElim.liftM_rpow E G C x))
    (arg : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (pre : List ℕ) (hsub : subtermAt top pre = some arg) :
    ∃ num den : Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ,
    ∃ W : Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C)),
      AnalyticAt ℝ num (LimitStage.limFull E G C) ∧
      AnalyticAt ℝ den (LimitStage.limFull E G C) ∧
      IsOpen W ∧ LimitStage.limFull E G C ∈ W ∧
      ∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x → liftM_full2 E G C x ∈ W →
        arg.RegularAt (RpowElim.liftM_rpow E G C x) →
        (arg.eval (RpowElim.liftM_rpow E G C x) =
          num (liftM_full2 E G C x) / den (liftM_full2 E G C x) ∧
          den (liftM_full2 E G C x) ≠ 0) := by
  have hArgFree : RpowFree arg := rpowFree_subterm _ _ pre hTopFree hsub
  have hArgReg : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x),
      arg.RegularAt (RpowElim.liftM_rpow E G C x) := by
    intro x hM
    exact LimitStage.regularAt_subterm _ _ pre _ (hTopReg x hM) hsub
  have hslotArg : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x)
      (p : List ℕ) (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
      (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)),
      subtermAt arg p = some (Blueprint.TerminalExpression.analytic ar op args) →
      ∃ s, (fun q => slotOfTop (pre ++ q)) p = some s ∧
      liftM_full2 E G C x (Fin.natAdd (a + n + extra) s) =
        op.value (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)) := by
    intro x hM p ar op args hsub2
    have hcomp : subtermAt top (pre ++ p) =
        subtermAt arg p := by
      have h := subtermAt_append top pre p
      rw [hsub, Option.bind_some] at h
      exact h
    have htop := hslotTop x hM (pre ++ p) ar op args (hcomp ▸ hsub2)
    obtain ⟨s, hs1, hs2⟩ := htop
    exact ⟨s, hs1, hs2⟩
  set Ef : Blueprint.TerminalExpression (Q_full2 E G C) :=
    elimA_gen E G C (fun q => slotOfTop (pre ++ q)) arg [] with hE
  have hEsub : subtermAt arg ([] : List ℕ) = some arg := by
    simp [subtermAt]
  have hEeval : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x),
      Ef.eval (liftM_full2 E G C x) =
        arg.eval (RpowElim.liftM_rpow E G C x) := by
    intro x hM
    exact elimA_gen_eval E G C arg (fun q => slotOfTop (pre ++ q)) arg
      ([] : List ℕ) x hEsub (hslotArg x hM)
  have hEreg : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x),
      Ef.RegularAt (liftM_full2 E G C x) := by
    intro x hM
    exact elimA_gen_regular E G C arg (fun q => slotOfTop (pre ++ q)) arg
      ([] : List ℕ) x (hArgReg x hM) hEsub (hslotArg x hM)
  have hEfree : RpowFree Ef :=
    elimA_gen_rpowFree E G C _ _ hArgFree _
  have hEafree : AnalyticFree Ef :=
    elimA_gen_afree E G C _ _ _
  obtain ⟨num, den, W, hnumA, hdenA, hWO, hWM, hID⟩ :=
    quotients_exist E G C Ef hEfree hEafree
  refine ⟨num, den, W, hnumA, hdenA, hWO, hWM, fun x hM hW hR => ?_⟩
  obtain ⟨hEq, hne⟩ := hID x hM hW (hEreg x hM)
  have hEv := hEeval x hM
  have hEq2 : arg.eval (RpowElim.liftM_rpow E G C x) =
      num (liftM_full2 E G C x) / den (liftM_full2 E G C x) := by
    rw [← hEv]
    exact hEq
  exact ⟨hEq2, hne⟩

/-- Quotient data for one value-block argument, via nested elimination. -/
private theorem blockQuotient (v : ValIdx E G C) (l : Fin (arityV E G C v)) :
    ∃ num den : Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ,
    ∃ W : Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C)),
      AnalyticAt ℝ num (LimitStage.limFull E G C) ∧
      AnalyticAt ℝ den (LimitStage.limFull E G C) ∧
      IsOpen W ∧ LimitStage.limFull E G C ∈ W ∧
      ∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x → liftM_full2 E G C x ∈ W →
        ((valArgV E G C v l).eval (RpowElim.liftM_rpow E G C x) =
          num (liftM_full2 E G C x) / den (liftM_full2 E G C x) ∧
          den (liftM_full2 E G C x) ≠ 0) := by
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : valDataEq E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have harg : ∀ x : Blueprint.Space (a + n + extra),
          (valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) l).eval
          (RpowElim.liftM_rpow E G C x) =
          ((args (Fin.cast har l)).eval
            (RpowElim.liftM_rpow E G C x)) := by
        intro x
        have hval := LimitStage.valArgV_eval_inl E G C j w p hmem ar op args hsome x l
        simpa using hval
      -- extended path to the argument inside the jet top
      have hlt : (Fin.cast har l).val < ar := by
        have := l.isLt
        simpa [har] using this
      have hpre : subtermAt
          (RpowElim.jetExprEqRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (p ++ [(Fin.cast har l).val]) =
          some (args (Fin.cast har l)) :=
        subtermAt_child_ana _ _ _ _ _ ⟨(Fin.cast har l).val, hlt⟩ hsubA
      obtain ⟨num, den, W, hnumA, hdenA, hWO, hWM, hID⟩ :=
        blockQuotientAux E G C
          (RpowElim.jetExprEqRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.slotOfEq E G C j w)
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.hslotEq E G C j w)
          (RpowElim.jetExprEqRpow_free E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (fun x hM => RpowElim.jetExprEqRpow_regular E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM)
          (args (Fin.cast har l)) (p ++ [(Fin.cast har l).val]) hpre
      refine ⟨num, den, W, hnumA, hdenA, hWO, hWM, fun x hM hW => ?_⟩
      have hR : (args (Fin.cast har l)).RegularAt
          (RpowElim.liftM_rpow E G C x) := by
        have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
        exact LimitStage.regularAt_subterm _ _ _ _ hRtop hpre
      obtain ⟨hEq, hne⟩ := hID x hM hW hR
      rw [← harg x] at hEq
      exact ⟨hEq, hne⟩
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : valDataMg E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have harg : ∀ x : Blueprint.Space (a + n + extra),
          (valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) l).eval
          (RpowElim.liftM_rpow E G C x) =
          ((args (Fin.cast har l)).eval
            (RpowElim.liftM_rpow E G C x)) := by
        intro x
        have hval := LimitStage.valArgV_eval_inr E G C j w p hmem ar op args hsome x l
        simpa using hval
      have hlt : (Fin.cast har l).val < ar := by
        have := l.isLt
        simpa [har] using this
      have hpre : subtermAt
          (RpowElim.jetExprMgRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (p ++ [(Fin.cast har l).val]) =
          some (args (Fin.cast har l)) :=
        subtermAt_child_ana _ _ _ _ _ ⟨(Fin.cast har l).val, hlt⟩ hsubA
      obtain ⟨num, den, W, hnumA, hdenA, hWO, hWM, hID⟩ :=
        blockQuotientAux E G C
          (RpowElim.jetExprMgRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.slotOfMg E G C j w)
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.hslotMg E G C j w)
          (RpowElim.jetExprMgRpow_free E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (fun x hM => RpowElim.jetExprMgRpow_regular E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM)
          (args (Fin.cast har l)) (p ++ [(Fin.cast har l).val]) hpre
      refine ⟨num, den, W, hnumA, hdenA, hWO, hWM, fun x hM hW => ?_⟩
      have hR : (args (Fin.cast har l)).RegularAt
          (RpowElim.liftM_rpow E G C x) := by
        have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
        exact LimitStage.regularAt_subterm _ _ _ _ hRtop hpre
      obtain ⟨hEq, hne⟩ := hID x hM hW hR
      rw [← harg x] at hEq
      exact ⟨hEq, hne⟩

/-- An analytic extension of one primitive transfer gives local quotients
with an explicit analyticity domain. -/
private theorem primitiveQuotient_of_extensionDom {D : ℕ}
    (P : Blueprint.PrimitiveCall D)
    (w : List (Fin P.argumentCount))
    (z₀ : Blueprint.Space D)
    (U : Set (Blueprint.Space P.argumentCount))
    (f : Blueprint.Space P.argumentCount → ℝ)
    (hUopen : IsOpen U)
    (hz₀ : P.arguments z₀ ∈ U)
    (hf : AnalyticOnNhd ℝ f U)
    (hagree : ∀ y ∈ U ∩ P.primitive.kernel.domain,
      f y = P.primitive.kernel.transfer y) :
    ∃ num den : Blueprint.Space D → ℝ,
    ∃ W U' : Set (Blueprint.Space D),
      AnalyticOnNhd ℝ num U' ∧ AnalyticOnNhd ℝ den U' ∧
      z₀ ∈ U' ∧ IsOpen U' ∧
      IsOpen W ∧ z₀ ∈ W ∧
      (∀ z : Blueprint.Space D, z ∈ W →
        P.arguments z ∈ P.primitive.kernel.domain →
        (Blueprint.independentJet w P.primitive.kernel.transfer (P.arguments z) =
          num z / den z ∧ den z ≠ 0)) ∧
      ∀ z₁ z₂ : Blueprint.Space D,
        (∀ j ∈ Finset.univ.image P.slot, z₁ j = z₂ j) →
        num z₁ = num z₂ ∧ den z₁ = den z₂ := by
  let arg : Blueprint.Space D →L[ℝ] Blueprint.Space P.argumentCount :=
    ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (P.slot l)
  have harg (z : Blueprint.Space D) : arg z = P.arguments z := by
    funext l
    rfl
  let num : Blueprint.Space D → ℝ := fun z =>
    Blueprint.independentJet w f (arg z)
  let den : Blueprint.Space D → ℝ := fun _ => 1
  let W : Set (Blueprint.Space D) := arg ⁻¹' U
  have hjetOn : AnalyticOnNhd ℝ (Blueprint.independentJet w f) U :=
    Hilbert16.MatchingSystems.analyticOnNhd_independentJet w hUopen hf
  have hnumOn : AnalyticOnNhd ℝ num W := by
    have hcomp := hjetOn.comp (arg.analyticOnNhd W) (fun z hz => hz)
    change AnalyticOnNhd ℝ ((Blueprint.independentJet w f) ∘ arg) W
    exact hcomp
  have hdenOn : AnalyticOnNhd ℝ den W := by
    show AnalyticOnNhd ℝ (fun _ : Blueprint.Space D => (1 : ℝ)) W
    exact analyticOnNhd_const
  have hz₀W : z₀ ∈ W := by
    change arg z₀ ∈ U
    rw [harg]
    exact hz₀
  have hWopen : IsOpen W := by
    exact IsOpen.preimage arg.continuous hUopen
  refine ⟨num, den, W, W, hnumOn, hdenOn, hz₀W, hWopen, hWopen, hz₀W, ?_, ?_⟩
  · intro z hz hdom
    have hargU : arg z ∈ U := hz
    have hargDom : arg z ∈ P.primitive.kernel.domain := by
      rw [harg]
      exact hdom
    have hfg : f =ᶠ[𝓝 (arg z)] P.primitive.kernel.transfer := by
      filter_upwards [(hUopen.inter P.primitive.kernel.domain_open).mem_nhds
        ⟨hargU, hargDom⟩] with y hy
      exact hagree y hy
    have hjet := Hilbert16.GeneratorJets.ProjectionJets.jet_agree
      w f P.primitive.kernel.transfer (arg z) hfg
    constructor
    · dsimp [num, den]
      simp only [div_one]
      rw [harg]
      exact hjet.symm
    · simp [den]
  · intro z₁ z₂ hag12
    have harg12 : arg z₁ = arg z₂ := by
      funext l
      simp only [harg]
      have he := hag12 (P.slot l)
        (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)
      simpa [Blueprint.PrimitiveCall.arguments] using he
    refine ⟨?_, rfl⟩
    dsimp [num]
    rw [harg12]

/-- Quotient data for one primitive node with an explicit analyticity domain.
Mirrors `primQuotient`, additionally returning the neighbourhood on which the
numerator and denominator are analytic. -/
private theorem primQuotientDom (k : Fin (Fintype.card (CombinedIdx E G C)))
    (w : List (Fin ((Q_full2 E G C k).argumentCount))) :
    ∃ num den : Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ,
    ∃ W U' : Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C)),
      AnalyticOnNhd ℝ num U' ∧ AnalyticOnNhd ℝ den U' ∧
      LimitStage.limFull E G C ∈ U' ∧ IsOpen U' ∧
      IsOpen W ∧ LimitStage.limFull E G C ∈ W ∧
      (∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x → liftM_full2 E G C x ∈ W →
        (Blueprint.TerminalExpression.primitive k w).RegularAt
          (liftM_full2 E G C x) →
        ((Blueprint.TerminalExpression.primitive k w).eval (liftM_full2 E G C x) =
          num (liftM_full2 E G C x) / den (liftM_full2 E G C x) ∧
          den (liftM_full2 E G C x) ≠ 0)) ∧
      ∀ z₁ z₂ : Blueprint.Space ((a + n + extra) + addC_full2 E G C),
        (∀ j ∈ embRangeFin E G C, z₁ j = z₂ j) →
        num z₁ = num z₂ ∧ den z₁ = den z₂ := by
  classical
  let c := (Fintype.equivFin (CombinedIdx E G C)).symm k
  let j : UsedOld E := c.1
  let k' : Fin (cornerRewriting E G C j).callCount := c.2
  let R := (cornerRewriting E G C j).call k'
  let Q := Q_full2 E G C k
  let Q₀ := Q_full2 E G C (combinedIdx E G C j k')
  have hidx : combinedIdx E G C j k' = k := by
    dsimp [combinedIdx, j, k', c]
    exact Equiv.apply_symm_apply _ _
  have hQeq : Q₀ = Q := congrArg (Q_full2 E G C) hidx
  have hQcount : Q₀.argumentCount = Q.argumentCount :=
    congrArg (fun P : Blueprint.PrimitiveCall _ => P.argumentCount) hQeq
  have hRcount : (combinedCallsFin E G C (combinedIdx E G C j k')).argumentCount =
      R.argumentCount := combinedCallsFin_argCount E G C j k'
  have hQArg : Q₀.argumentCount =
      (combinedCallsFin E G C (combinedIdx E G C j k')).argumentCount :=
    Q_full2_argCount E G C _
  have hQ₀R : Q₀.argumentCount = R.argumentCount := hQArg.trans hRcount
  have hcount : Q.argumentCount = R.argumentCount := hQcount.symm.trans hQ₀R
  let T : Blueprint.Space Q.argumentCount →L[ℝ] Blueprint.Space R.argumentCount :=
    ContinuousLinearMap.pi fun l =>
      ContinuousLinearMap.proj (Fin.cast hcount.symm l)
  have htransport (l : Fin R.argumentCount) :
      Fin.cast hcount.symm l = hQcount ▸ transportQ E G C j k' l := by
    exact fin_cast_chain hQcount hQArg hRcount l
  have hargsLim : T (Q.arguments (limFull E G C)) =
      R.arguments ((cornerBCC E G C j).limit) := by
    funext l
    change Q.arguments (limFull E G C) (Fin.cast hcount.symm l) =
      R.arguments ((cornerBCC E G C j).limit) l
    rw [htransport]
    calc
      Q.arguments (limFull E G C) (hQcount ▸ transportQ E G C j k' l) =
          Q₀.arguments (limFull E G C) (transportQ E G C j k' l) :=
        arguments_eq_of_call_eq Q₀ Q hQeq (limFull E G C)
          (transportQ E G C j k' l)
      _ = R.arguments ((cornerBCC E G C j).limit) l :=
        combinedArgs_lim_apply E G C j k' l
  rcases (cornerBCC E G C j).primitive_extension k' with
    ⟨U, f, hU, hpoint, hf, hext⟩
  let UQ : Set (Blueprint.Space Q.argumentCount) := T ⁻¹' U
  let fQ : Blueprint.Space Q.argumentCount → ℝ := fun y => f (T y)
  have hUQ : IsOpen UQ := IsOpen.preimage T.continuous hU
  have hpointQ : Q.arguments (limFull E G C) ∈ UQ := by
    change T (Q.arguments (limFull E G C)) ∈ U
    rw [hargsLim]
    exact hpoint
  have hfQ : AnalyticOnNhd ℝ fQ UQ := by
    change AnalyticOnNhd ℝ (f ∘ T) UQ
    exact hf.comp (T.analyticOnNhd UQ) (by intro y hy; exact hy)
  have hcall : combinedCallsFin E G C (combinedIdx E G C j k') =
      combinedCalls E G C ⟨j, k'⟩ := by
    simp only [combinedCallsFin, combinedIdx]
    rw [Equiv.symm_apply_apply]
  have hprim₀ : HEq Q₀.primitive R.primitive := by
    change HEq
      (combinedCallsFin E G C (combinedIdx E G C j k')).primitive R.primitive
    have ht := primitive_heq_of_call_eq
      (combinedCallsFin E G C (combinedIdx E G C j k'))
      (combinedCalls E G C ⟨j, k'⟩) hcall
    exact ht
  have hprim : HEq Q.primitive R.primitive :=
    heq_trans_general (heq_symm_general
      (primitive_heq_of_call_eq Q₀ Q hQeq)) hprim₀
  have hkernel : HEq Q.primitive.kernel R.primitive.kernel :=
    kernel_heq_of_primitive_heq hcount Q.primitive R.primitive hprim
  have hextQ : ∀ y ∈ UQ ∩ Q.primitive.kernel.domain,
      fQ y = Q.primitive.kernel.transfer y := by
    intro y hy
    have hxy : HEq y (T y) := by
      simpa [T] using castSpace_heq hcount y
    have hdomain := kernel_domain_heq_iff Q.primitive.kernel R.primitive.kernel
      hcount hkernel y (T y) hxy
    have htransfer := kernel_transfer_heq_apply Q.primitive.kernel R.primitive.kernel
      hcount hkernel y (T y) hxy
    calc
      fQ y = f (T y) := rfl
      _ = R.primitive.kernel.transfer (T y) := hext (T y) ⟨hy.1, hdomain.mp hy.2⟩
      _ = Q.primitive.kernel.transfer y := htransfer.symm
  obtain ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hW, hlim, hID, hAgree⟩ :=
    primitiveQuotient_of_extensionDom Q w (limFull E G C) UQ fQ hUQ hpointQ hfQ hextQ
  refine ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hW, hlim, ?_, ?_⟩
  · intro x _hM hWlift hregular
    have hdomain : Q.arguments (liftM_full2 E G C x) ∈ Q.primitive.kernel.domain :=
      hregular
    have hresult := hID (liftM_full2 E G C x) hWlift hdomain
    exact ⟨by simpa [Blueprint.TerminalExpression.eval] using hresult.1, hresult.2⟩
  · intro z₁ z₂ hagree
    have hsub : Finset.univ.image Q.slot ⊆ embRangeFin E G C := by
      intro j hj
      obtain ⟨l, _, hls⟩ := Finset.mem_image.mp hj
      rw [← hls]
      exact Qslot_mem_embRange E G C k l
    exact hAgree z₁ z₂ (fun j hj => hagree j (hsub hj))

/-- Every rpow/analytic-free stage-2 expression has analytic quotient data at
the full limit with an explicit analyticity domain. Mirrors
`quotients_exist`, additionally returning the neighbourhood on which the
numerator and denominator are analytic. -/
private theorem quotientsDom_exist
    (e : Blueprint.TerminalExpression (Q_full2 E G C))
    (hR : RpowFree e) (hA : AnalyticFree e) :
    ∃ num den : Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ,
    ∃ W U' : Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C)),
      AnalyticOnNhd ℝ num U' ∧ AnalyticOnNhd ℝ den U' ∧
      LimitStage.limFull E G C ∈ U' ∧ IsOpen U' ∧
      IsOpen W ∧ LimitStage.limFull E G C ∈ W ∧
      (∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x → liftM_full2 E G C x ∈ W →
        e.RegularAt (liftM_full2 E G C x) →
        (e.eval (liftM_full2 E G C x) =
          num (liftM_full2 E G C x) / den (liftM_full2 E G C x) ∧
          den (liftM_full2 E G C x) ≠ 0)) ∧
      ∀ z₁ z₂ : Blueprint.Space ((a + n + extra) + addC_full2 E G C),
        (∀ j ∈ quotSupport E G C e, z₁ j = z₂ j) →
        num z₁ = num z₂ ∧ den z₁ = den z₂ := by
  induction e with
  | constant c =>
      refine ⟨fun _ => c, fun _ => 1, Set.univ, Set.univ, analyticOnNhd_const,
        analyticOnNhd_const, Set.mem_univ _, isOpen_univ, isOpen_univ,
        Set.mem_univ _, (fun x _ _ _ => ?_), ?_⟩
      · refine ⟨?_, one_ne_zero⟩
        simp only [Blueprint.TerminalExpression.eval, div_one]
      · intro z₁ z₂ _
        exact ⟨rfl, rfl⟩
  | coordinate i =>
      refine ⟨fun x => x i, fun _ => 1, Set.univ, Set.univ, ?_,
        analyticOnNhd_const, Set.mem_univ _, isOpen_univ, isOpen_univ,
        Set.mem_univ _, (fun x _ _ _ => ?_), ?_⟩
      · exact (ContinuousLinearMap.proj i :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _
      · refine ⟨?_, one_ne_zero⟩
        simp only [Blueprint.TerminalExpression.eval, div_one]
      · intro z₁ z₂ hagree
        exact ⟨hagree i (Finset.mem_singleton.mpr rfl), rfl⟩
  | primitive k w =>
      exact primQuotientDom E G C k w
  | affineExponential cc cf =>
      refine ⟨fun x => Real.exp (cc + ∑ j, cf j * x j), fun _ => 1, Set.univ,
        Set.univ, ?_, analyticOnNhd_const, Set.mem_univ _, isOpen_univ,
        isOpen_univ, Set.mem_univ _, (fun x _ _ _ => ?_), ?_⟩
      · let linear : Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ :=
          ∑ j : Fin ((a + n + extra) + addC_full2 E G C),
            cf j • (ContinuousLinearMap.proj j)
        have hlinear (y : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
            linear y = ∑ j, cf j * y j := by
          simp only [linear, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
            smul_eq_mul]
        have harg : AnalyticOnNhd ℝ
            (fun y : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              cc + linear y) Set.univ :=
          analyticOnNhd_const.add (linear.analyticOnNhd _)
        have hcomp := analyticOnNhd_rexp.comp harg (fun y _ => Set.mem_univ _)
        simpa [Function.comp_def, hlinear] using hcomp
      · refine ⟨?_, one_ne_zero⟩
        simp only [Blueprint.TerminalExpression.eval, div_one]
      · intro z₁ z₂ hagree
        classical
        have hterm : ∀ j : Fin ((a + n + extra) + addC_full2 E G C),
            cf j * z₁ j = cf j * z₂ j := by
          intro j
          by_cases hj : cf j = 0
          · rw [hj, zero_mul, zero_mul]
          · have hmem : j ∈ Finset.univ.filter (fun j => cf j ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            rw [hagree j hmem]
        have hsum : (∑ j', cf j' * z₁ j') = ∑ j', cf j' * z₂ j' :=
          Finset.sum_congr rfl (fun j _ => hterm j)
        refine ⟨?_, rfl⟩
        show Real.exp (cc + ∑ j', cf j' * z₁ j') =
          Real.exp (cc + ∑ j', cf j' * z₂ j')
        rw [hsum]
  | rationalPower j q =>
      exact False.elim hR
  | add f g ihf ihg =>
      obtain ⟨nf, df, Wf, Uf, hnfOn, hdfOn, hUfM, hUfO, hWfO, hWfM, ihf, hagreef⟩ :=
        ihf hR.1 hA.1
      obtain ⟨ng, dg, Wg, Ug, hngOn, hdgOn, hUgM, hUgO, hWgO, hWgM, ihg, hagreeg⟩ :=
        ihg hR.2 hA.2
      refine ⟨fun x => nf x * dg x + ng x * df x, fun x => df x * dg x,
        Wf ∩ Wg, Uf ∩ Ug, ?_, ?_, Set.mem_inter hUfM hUgM,
        hUfO.inter hUgO, hWfO.inter hWgO, Set.mem_inter hWfM hWgM,
        (fun x hM hW hReg => ?_), ?_⟩
      · exact ((hnfOn.mono Set.inter_subset_left).mul
          (hdgOn.mono Set.inter_subset_right)).add
          ((hngOn.mono Set.inter_subset_right).mul
          (hdfOn.mono Set.inter_subset_left))
      · exact (hdfOn.mono Set.inter_subset_left).mul
          (hdgOn.mono Set.inter_subset_right)
      · simp only [Blueprint.TerminalExpression.RegularAt] at hReg
        obtain ⟨hfr, hgr⟩ := hReg
        have hmWf : liftM_full2 E G C x ∈ Wf := Set.mem_of_mem_inter_left hW
        have hmWg : liftM_full2 E G C x ∈ Wg := Set.mem_of_mem_inter_right hW
        obtain ⟨hef, hdfne⟩ := ihf x hM hmWf hfr
        obtain ⟨heg, hdgne⟩ := ihg x hM hmWg hgr
        refine ⟨?_, mul_ne_zero hdfne hdgne⟩
        simp only [Blueprint.TerminalExpression.eval]
        rw [hef, heg]
        field_simp
      · intro z₁ z₂ hagree
        have hf := hagreef z₁ z₂
          (fun j hj => hagree j (Finset.mem_union.mpr (Or.inl hj)))
        have hg := hagreeg z₁ z₂
          (fun j hj => hagree j (Finset.mem_union.mpr (Or.inr hj)))
        refine ⟨?_, ?_⟩
        · show nf z₁ * dg z₁ + ng z₁ * df z₁ = nf z₂ * dg z₂ + ng z₂ * df z₂
          rw [hf.1, hg.1, hf.2, hg.2]
        · show df z₁ * dg z₁ = df z₂ * dg z₂
          rw [hf.2, hg.2]
  | mul f g ihf ihg =>
      obtain ⟨nf, df, Wf, Uf, hnfOn, hdfOn, hUfM, hUfO, hWfO, hWfM, ihf, hagreef⟩ :=
        ihf hR.1 hA.1
      obtain ⟨ng, dg, Wg, Ug, hngOn, hdgOn, hUgM, hUgO, hWgO, hWgM, ihg, hagreeg⟩ :=
        ihg hR.2 hA.2
      refine ⟨fun x => nf x * ng x, fun x => df x * dg x,
        Wf ∩ Wg, Uf ∩ Ug, ?_, ?_, Set.mem_inter hUfM hUgM,
        hUfO.inter hUgO, hWfO.inter hWgO, Set.mem_inter hWfM hWgM,
        (fun x hM hW hReg => ?_), ?_⟩
      · exact (hnfOn.mono Set.inter_subset_left).mul
          (hngOn.mono Set.inter_subset_right)
      · exact (hdfOn.mono Set.inter_subset_left).mul
          (hdgOn.mono Set.inter_subset_right)
      · simp only [Blueprint.TerminalExpression.RegularAt] at hReg
        obtain ⟨hfr, hgr⟩ := hReg
        have hmWf : liftM_full2 E G C x ∈ Wf := Set.mem_of_mem_inter_left hW
        have hmWg : liftM_full2 E G C x ∈ Wg := Set.mem_of_mem_inter_right hW
        obtain ⟨hef, hdfne⟩ := ihf x hM hmWf hfr
        obtain ⟨heg, hdgne⟩ := ihg x hM hmWg hgr
        refine ⟨?_, mul_ne_zero hdfne hdgne⟩
        simp only [Blueprint.TerminalExpression.eval]
        rw [hef, heg]
        field_simp
      · intro z₁ z₂ hagree
        have hf := hagreef z₁ z₂
          (fun j hj => hagree j (Finset.mem_union.mpr (Or.inl hj)))
        have hg := hagreeg z₁ z₂
          (fun j hj => hagree j (Finset.mem_union.mpr (Or.inr hj)))
        refine ⟨?_, ?_⟩
        · show nf z₁ * ng z₁ = nf z₂ * ng z₂
          rw [hf.1, hg.1]
        · show df z₁ * dg z₁ = df z₂ * dg z₂
          rw [hf.2, hg.2]
  | inv f ih =>
      obtain ⟨nf, df, Wf, Uf, hnfOn, hdfOn, hUfM, hUfO, hWfO, hWfM, ih, hagreeSub⟩ :=
        ih hR hA
      refine ⟨df, nf, Wf, Uf, hdfOn, hnfOn, hUfM, hUfO,
        hWfO, hWfM, (fun x hM hW hReg => ?_), ?_⟩
      · simp only [Blueprint.TerminalExpression.RegularAt] at hReg
        obtain ⟨hfr, hne⟩ := hReg
        obtain ⟨hef, hdfne⟩ := ih x hM hW hfr
        have hnfne : nf (liftM_full2 E G C x) ≠ 0 := by
          intro hz
          apply hne
          rw [hef, hz, zero_div]
        refine ⟨?_, hnfne⟩
        simp only [Blueprint.TerminalExpression.eval]
        rw [hef, inv_div]
      · intro z₁ z₂ hagree
        have h := hagreeSub z₁ z₂ (fun j hj => hagree j hj)
        exact ⟨h.2, h.1⟩
  | analytic a op args =>
      exact False.elim hA

/-- Nested elimination plus quotients with an explicit analyticity domain.
Mirrors `blockQuotientAux`, additionally returning the neighbourhood on which
the numerator and denominator are analytic. -/
private theorem blockQuotientAuxDom
    (top : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (slotOfTop : List ℕ → Option (Fin (addC_full2 E G C)))
    (hslotTop : ∀ (x : Blueprint.Space (a + n + extra)) (hM : JetReduction.BaseM E G C x)
      (p : List ℕ) (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
      (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)),
      subtermAt top p = some (Blueprint.TerminalExpression.analytic ar op args) →
      ∃ s, slotOfTop p = some s ∧
      liftM_full2 E G C x (Fin.natAdd (a + n + extra) s) =
        op.value (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)))
    (hTopFree : RpowFree top)
    (hTopReg : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x),
      top.RegularAt (RpowElim.liftM_rpow E G C x))
    (arg : Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (pre : List ℕ) (hsub : subtermAt top pre = some arg) :
    ∃ num den : Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ,
    ∃ W U' : Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C)),
      AnalyticOnNhd ℝ num U' ∧ AnalyticOnNhd ℝ den U' ∧
      LimitStage.limFull E G C ∈ U' ∧ IsOpen U' ∧
      IsOpen W ∧ LimitStage.limFull E G C ∈ W ∧
      (∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x → liftM_full2 E G C x ∈ W →
        arg.RegularAt (RpowElim.liftM_rpow E G C x) →
        (arg.eval (RpowElim.liftM_rpow E G C x) =
          num (liftM_full2 E G C x) / den (liftM_full2 E G C x) ∧
          den (liftM_full2 E G C x) ≠ 0)) ∧
      ∀ z₁ z₂ : Blueprint.Space ((a + n + extra) + addC_full2 E G C),
        (∀ j ∈ quotSupport E G C
          (elimA_gen E G C (fun q => slotOfTop (pre ++ q)) arg []),
          z₁ j = z₂ j) →
        num z₁ = num z₂ ∧ den z₁ = den z₂ := by
  have hArgFree : RpowFree arg := rpowFree_subterm _ _ pre hTopFree hsub
  have hArgReg : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x),
      arg.RegularAt (RpowElim.liftM_rpow E G C x) := by
    intro x hM
    exact LimitStage.regularAt_subterm _ _ pre _ (hTopReg x hM) hsub
  have hslotArg : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x)
      (p : List ℕ) (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
      (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)),
      subtermAt arg p = some (Blueprint.TerminalExpression.analytic ar op args) →
      ∃ s, (fun q => slotOfTop (pre ++ q)) p = some s ∧
      liftM_full2 E G C x (Fin.natAdd (a + n + extra) s) =
        op.value (fun l => (args l).eval (RpowElim.liftM_rpow E G C x)) := by
    intro x hM p ar op args hsub2
    have hcomp : subtermAt top (pre ++ p) =
        subtermAt arg p := by
      have h := subtermAt_append top pre p
      rw [hsub, Option.bind_some] at h
      exact h
    have htop := hslotTop x hM (pre ++ p) ar op args (hcomp ▸ hsub2)
    obtain ⟨s, hs1, hs2⟩ := htop
    exact ⟨s, hs1, hs2⟩
  set Ef : Blueprint.TerminalExpression (Q_full2 E G C) :=
    elimA_gen E G C (fun q => slotOfTop (pre ++ q)) arg [] with hE
  have hEsub : subtermAt arg ([] : List ℕ) = some arg := by
    simp [subtermAt]
  have hEeval : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x),
      Ef.eval (liftM_full2 E G C x) =
        arg.eval (RpowElim.liftM_rpow E G C x) := by
    intro x hM
    exact elimA_gen_eval E G C arg (fun q => slotOfTop (pre ++ q)) arg
      ([] : List ℕ) x hEsub (hslotArg x hM)
  have hEreg : ∀ (x : Blueprint.Space (a + n + extra))
      (hM : JetReduction.BaseM E G C x),
      Ef.RegularAt (liftM_full2 E G C x) := by
    intro x hM
    exact elimA_gen_regular E G C arg (fun q => slotOfTop (pre ++ q)) arg
      ([] : List ℕ) x (hArgReg x hM) hEsub (hslotArg x hM)
  have hEfree : RpowFree Ef :=
    elimA_gen_rpowFree E G C _ _ hArgFree _
  have hEafree : AnalyticFree Ef :=
    elimA_gen_afree E G C _ _ _
  obtain ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hWO, hWM, hID, hAgreeQ⟩ :=
    quotientsDom_exist E G C Ef hEfree hEafree
  refine ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hWO, hWM,
    (fun x hM hW hR => ?_), ?_⟩
  · obtain ⟨hEq, hne⟩ := hID x hM hW (hEreg x hM)
    have hEv := hEeval x hM
    have hEq2 : arg.eval (RpowElim.liftM_rpow E G C x) =
        num (liftM_full2 E G C x) / den (liftM_full2 E G C x) := by
      rw [← hEv]
      exact hEq
    exact ⟨hEq2, hne⟩
  · intro z₁ z₂ hagree
    have hEf : Ef = elimA_gen E G C (fun q => slotOfTop (pre ++ q)) arg [] := hE
    rw [hEf] at hAgreeQ
    exact hAgreeQ z₁ z₂ hagree

/-- Quotient data with an explicit analyticity domain for one value-block
argument, via nested elimination. Mirrors `blockQuotient`. -/
private theorem blockQuotientDom (v : ValIdx E G C) (l : Fin (arityV E G C v)) :
    ∃ num den : Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ,
    ∃ W U' : Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C)),
      AnalyticOnNhd ℝ num U' ∧ AnalyticOnNhd ℝ den U' ∧
      LimitStage.limFull E G C ∈ U' ∧ IsOpen U' ∧
      IsOpen W ∧ LimitStage.limFull E G C ∈ W ∧
      (∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x → liftM_full2 E G C x ∈ W →
        ((valArgV E G C v l).eval (RpowElim.liftM_rpow E G C x) =
          num (liftM_full2 E G C x) / den (liftM_full2 E G C x) ∧
          den (liftM_full2 E G C x) ≠ 0)) ∧
      ∀ z₁ z₂ : Blueprint.Space ((a + n + extra) + addC_full2 E G C),
        (∀ j ∈ embRangeFin E G C ∪ deepValFin E G C (valDepth E G C v),
          z₁ j = z₂ j) →
        num z₁ = num z₂ ∧ den z₁ = den z₂ := by
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : valDataEq E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have harg : ∀ x : Blueprint.Space (a + n + extra),
          (valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) l).eval
          (RpowElim.liftM_rpow E G C x) =
          ((args (Fin.cast har l)).eval
            (RpowElim.liftM_rpow E G C x)) := by
        intro x
        have hval := LimitStage.valArgV_eval_inl E G C j w p hmem ar op args hsome x l
        simpa using hval
      have hlt : (Fin.cast har l).val < ar := by
        have := l.isLt
        simpa [har] using this
      have hpre : subtermAt
          (RpowElim.jetExprEqRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (p ++ [(Fin.cast har l).val]) =
          some (args (Fin.cast har l)) :=
        subtermAt_child_ana _ _ _ _ _ ⟨(Fin.cast har l).val, hlt⟩ hsubA
      obtain ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hWO, hWM, hID,
          hAgreeAux⟩ :=
        blockQuotientAuxDom E G C
          (RpowElim.jetExprEqRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.slotOfEq E G C j w)
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.hslotEq E G C j w)
          (RpowElim.jetExprEqRpow_free E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (fun x hM => RpowElim.jetExprEqRpow_regular E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM)
          (args (Fin.cast har l)) (p ++ [(Fin.cast har l).val]) hpre
      have hprelen : p.length < (p ++ [(Fin.cast har l).val]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hsub := elimA_quotSupport_sub E G C
        (fun q => (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.slotOfEq
          E G C j w) ((p ++ [(Fin.cast har l).val]) ++ q)) p.length
        (fun r s' h => slotOfEq_shifted_deep E G C j w p
          (p ++ [(Fin.cast har l).val]) hprelen r s' h)
        (args (Fin.cast har l)) []
      refine ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hWO, hWM,
        (fun x hM hW => ?_), ?_⟩
      · have hR : (args (Fin.cast har l)).RegularAt
            (RpowElim.liftM_rpow E G C x) := by
          have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
          exact LimitStage.regularAt_subterm _ _ _ _ hRtop hpre
        obtain ⟨hEq, hne⟩ := hID x hM hW hR
        rw [← harg x] at hEq
        exact ⟨hEq, hne⟩
      · intro z₁ z₂ hagree
        exact hAgreeAux z₁ z₂ (fun j hj => hagree j (hsub hj))
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : valDataMg E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have harg : ∀ x : Blueprint.Space (a + n + extra),
          (valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) l).eval
          (RpowElim.liftM_rpow E G C x) =
          ((args (Fin.cast har l)).eval
            (RpowElim.liftM_rpow E G C x)) := by
        intro x
        have hval := LimitStage.valArgV_eval_inr E G C j w p hmem ar op args hsome x l
        simpa using hval
      have hlt : (Fin.cast har l).val < ar := by
        have := l.isLt
        simpa [har] using this
      have hpre : subtermAt
          (RpowElim.jetExprMgRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (p ++ [(Fin.cast har l).val]) =
          some (args (Fin.cast har l)) :=
        subtermAt_child_ana _ _ _ _ _ ⟨(Fin.cast har l).val, hlt⟩ hsubA
      obtain ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hWO, hWM, hID,
          hAgreeAux⟩ :=
        blockQuotientAuxDom E G C
          (RpowElim.jetExprMgRpow E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.slotOfMg E G C j w)
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.hslotMg E G C j w)
          (RpowElim.jetExprMgRpow_free E G C j w.1 (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (fun x hM => RpowElim.jetExprMgRpow_regular E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM)
          (args (Fin.cast har l)) (p ++ [(Fin.cast har l).val]) hpre
      have hprelen : p.length < (p ++ [(Fin.cast har l).val]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hsub := elimA_quotSupport_sub E G C
        (fun q => (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.slotOfMg
          E G C j w) ((p ++ [(Fin.cast har l).val]) ++ q)) p.length
        (fun r s' h => slotOfMg_shifted_deep E G C j w p
          (p ++ [(Fin.cast har l).val]) hprelen r s' h)
        (args (Fin.cast har l)) []
      refine ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hWO, hWM,
        (fun x hM hW => ?_), ?_⟩
      · have hR : (args (Fin.cast har l)).RegularAt
            (RpowElim.liftM_rpow E G C x) := by
          have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
          exact LimitStage.regularAt_subterm _ _ _ _ hRtop hpre
        obtain ⟨hEq, hne⟩ := hID x hM hW hR
        rw [← harg x] at hEq
        exact ⟨hEq, hne⟩
      · intro z₁ z₂ hagree
        exact hAgreeAux z₁ z₂ (fun j hj => hagree j (hsub hj))

end QuotientStage

namespace GraphStage

/-- Jet word subtype for the finite quotient family. -/
abbrev JetWord : Type :=
  { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G }

instance JetWord.fintype : Fintype (JetWord G) := by
  unfold JetWord
  infer_instance

/-- Block argument slot type (finite). -/
abbrev BlockIdx : Type :=
  Σ v : ValIdx E G C, Fin (arityV E G C v)

instance BlockIdx.fintype : Fintype (BlockIdx E G C) := by
  unfold BlockIdx
  infer_instance

/-- Quotient triple type (single choice, projected consistently). -/
abbrev QuotTriple : Type :=
  (Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ) ×
  (Blueprint.Space ((a + n + extra) + addC_full2 E G C) → ℝ) ×
  Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C))

/-- Equation-jet quotients repackaged for clean choice. -/
private theorem jetQuotEq_exists (j : Fin m) (w : JetWord G) :
    ∃ t : QuotTriple E G C,
      AnalyticAt ℝ t.1 (LimitStage.limFull E G C) ∧
      AnalyticAt ℝ t.2.1 (LimitStage.limFull E G C) ∧
      IsOpen t.2.2 ∧ LimitStage.limFull E G C ∈ t.2.2 ∧
      ∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x →
        liftM_full2 E G C x ∈ t.2.2 →
        (jetExprEqFull2 E G C j w.1 (wLenProof G w.2)).RegularAt
          (liftM_full2 E G C x) →
        ((jetExprEqFull2 E G C j w.1 (wLenProof G w.2)).eval
          (liftM_full2 E G C x) =
          t.1 (liftM_full2 E G C x) / t.2.1 (liftM_full2 E G C x) ∧
          t.2.1 (liftM_full2 E G C x) ≠ 0) := by
  obtain ⟨n, d, W, hA1, hA2, hO, hM, hID⟩ := QuotientStage.quotients_exist E G C
    (jetExprEqFull2 E G C j w.1 (wLenProof G w.2))
    (jetExprEqFull2_free E G C j w.1 (wLenProof G w.2))
    (jetExprEqFull2_afree E G C j w.1 (wLenProof G w.2))
  exact ⟨⟨n, d, W⟩, hA1, hA2, hO, hM, hID⟩

/-- Chosen equation-jet quotient triple. -/
noncomputable def jetQuotEq (j : Fin m) (w : JetWord G) : QuotTriple E G C :=
  Classical.choose (jetQuotEq_exists E G C j w)

/-- Margin-jet quotients repackaged for clean choice. -/
private theorem jetQuotMg_exists (j : Fin S.marginCount) (w : JetWord G) :
    ∃ t : QuotTriple E G C,
      AnalyticAt ℝ t.1 (LimitStage.limFull E G C) ∧
      AnalyticAt ℝ t.2.1 (LimitStage.limFull E G C) ∧
      IsOpen t.2.2 ∧ LimitStage.limFull E G C ∈ t.2.2 ∧
      ∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x →
        liftM_full2 E G C x ∈ t.2.2 →
        (jetExprMgFull2 E G C j w.1 (wLenProof G w.2)).RegularAt
          (liftM_full2 E G C x) →
        ((jetExprMgFull2 E G C j w.1 (wLenProof G w.2)).eval
          (liftM_full2 E G C x) =
          t.1 (liftM_full2 E G C x) / t.2.1 (liftM_full2 E G C x) ∧
          t.2.1 (liftM_full2 E G C x) ≠ 0) := by
  obtain ⟨n, d, W, hA1, hA2, hO, hM, hID⟩ := QuotientStage.quotients_exist E G C
    (jetExprMgFull2 E G C j w.1 (wLenProof G w.2))
    (jetExprMgFull2_free E G C j w.1 (wLenProof G w.2))
    (jetExprMgFull2_afree E G C j w.1 (wLenProof G w.2))
  exact ⟨⟨n, d, W⟩, hA1, hA2, hO, hM, hID⟩

/-- Chosen margin-jet quotient triple. -/
noncomputable def jetQuotMg (j : Fin S.marginCount) (w : JetWord G) : QuotTriple E G C :=
  Classical.choose (jetQuotMg_exists E G C j w)

/-- Block-argument quotients repackaged for clean choice. -/
private theorem blockQuot_exists (s : BlockIdx E G C) :
    ∃ t : QuotTriple E G C,
      AnalyticAt ℝ t.1 (LimitStage.limFull E G C) ∧
      AnalyticAt ℝ t.2.1 (LimitStage.limFull E G C) ∧
      IsOpen t.2.2 ∧ LimitStage.limFull E G C ∈ t.2.2 ∧
      ∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x →
        liftM_full2 E G C x ∈ t.2.2 →
        ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x) =
          t.1 (liftM_full2 E G C x) / t.2.1 (liftM_full2 E G C x) ∧
          t.2.1 (liftM_full2 E G C x) ≠ 0) := by
  obtain ⟨num, den, W, hA1, hA2, hO, hM, hID⟩ :=
    QuotientStage.blockQuotient E G C s.1 s.2
  exact ⟨⟨num, den, W⟩, hA1, hA2, hO, hM, hID⟩

/-- Chosen block-argument quotient triple. -/
noncomputable def blockQuot (s : BlockIdx E G C) : QuotTriple E G C :=
  Classical.choose (blockQuot_exists E G C s)

/-- BaseM as a set is open (finite intersection of opens). -/
private theorem baseM_open :
    IsOpen { x : Blueprint.Space (a + n + extra) | JetReduction.BaseM E G C x } := by
  classical
  have hG : IsOpen G.domain :=
    Hilbert16.Blueprint.OpenSystem.Generated.isOpen_domain G
  have horig : Continuous (S.original extra) := by
    continuity
  have hpre : ∀ j : UsedOld E, IsOpen
      ((fun x : Blueprint.Space (a + n + extra) => oldArgs E j x) ⁻¹'
        (cornerRewriting E G C j).graph.base) := by
    intro j
    apply IsOpen.preimage _ (cornerRewriting E G C j).graph.base_open
    have hargs : Continuous (fun y : Blueprint.Space (a + n) =>
        (E.call j.1).arguments y) := by
      continuity
    unfold oldArgs
    exact hargs.comp horig
  have hEq : { x : Blueprint.Space (a + n + extra) | JetReduction.BaseM E G C x } =
      (⋂ j : UsedOld E, ((fun x => oldArgs E j x) ⁻¹'
        (cornerRewriting E G C j).graph.base)) ∩ G.domain := by
    ext x
    unfold JetReduction.BaseM
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_inter_iff]
  rw [hEq]
  exact (isOpen_iInter_of_finite fun j => hpre j).inter hG

/-- Full-space branch positions (right-nested, matching the stage-2 lift). -/
def posBranch (b : Fin (branchAdded E G C)) :
    Fin ((a + n + extra) + addC_full2 E G C) :=
  Fin.natAdd (a + n + extra)
    (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)

/-- Stage-2 lifts expose branches at branch positions. -/
private theorem liftM_posBranch (x : Blueprint.Space (a + n + extra))
    (b : Fin (branchAdded E G C)) :
    liftM_full2 E G C x (posBranch E G C b) =
      (branchTuple E G C x) b := by
  simp only [posBranch, liftM_full2, Fin.append_right, Fin.append_left]




/-- Branch-block equations (rewriting equations pulled back along old arguments). -/
noncomputable def eqBranch (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (branchAdded E G C) :=
  fun b =>
    let c := (Fintype.equivFin (BranchCoords E G C)).symm b
    let xj : Blueprint.Space (E.call c.1.1).argumentCount :=
      fun i => z (Fin.castAdd (addC_full2 E G C)
        (Fin.castAdd extra (((E.call c.1.1).slot) i)))
    let yj : Blueprint.Space (cornerRewriting E G C c.1).extra :=
      fun m => z (posBranch E G C (branchPos E G C ⟨c.1, m⟩))
    (cornerRewriting E G C c.1).graph.equation (Fin.append xj yj)
      ((Fintype.equivFin (BranchCoords E G C)).symm b).2

/-- Full-space root positions. -/
def posRoot (k : Fin (RpowElim.rd E G C)) :
    Fin ((a + n + extra) + addC_full2 E G C) :=
  Fin.natAdd (a + n + extra) (rootPosFull2 E G C k)

/-- Mid base coordinate as an explicit base function (for root equations). -/
noncomputable def midCoord (k : Fin (RpowElim.rd E G C))
    (x : Blueprint.Space (a + n + extra)) : ℝ :=
  (Fin.append x (branchTuple E G C x)) (RpowElim.rootBase E G C k)

/-- Root-block equations (positive B-th roots of mid base coordinates). -/
noncomputable def eqRoot (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (RpowElim.rd E G C) :=
  fun k =>
    let u := z (posRoot E G C k)
    let t := (Fin.append
      (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
      (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)))
      (RpowElim.rootBase E G C k)
    u ^ (RpowElim.rootB E G C k) - t

/-- Full-space block positions. -/
def posBlock (s : BlockIdx E G C) :
    Fin ((a + n + extra) + addC_full2 E G C) :=
  Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
    (Fin.natAdd (RpowElim.rd E G C)
      (Fin.castAdd (vtot E G C) (occBlockV E G C s.1 s.2))))

/-- Direct block evaluation (transparent arg-eval depending only on base
coordinates through rpow lifts; no quotients, no denominators). -/
noncomputable def blockEval (s : BlockIdx E G C)
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) : ℝ :=
  (valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C
    (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i)))

/-- Block-block equations (unit diagonal over direct arg evaluations). -/
noncomputable def eqBlock (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (atotV E G C) :=
  fun b =>
    let s := (Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b
    z (posBlock E G C s) - blockEval E G C s z

/-- Full-space value positions. -/
def posVal (v : ValIdx E G C) :
    Fin ((a + n + extra) + addC_full2 E G C) :=
  Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
    (Fin.natAdd (RpowElim.rd E G C)
      (Fin.natAdd (atotV E G C) (valSlot E G C v))))

/-- Value equation at one value slot (unit diagonal over operation values). -/
noncomputable def eqValAt (v : ValIdx E G C)
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) : ℝ :=
  z (posVal E G C v) - match v with
  | Sum.inl ⟨j, w, ⟨p, hmem⟩⟩ =>
      match h : valDataEq E G C j w p with
      | some ⟨ar, op, args⟩ =>
          op.value (fun l => z (posBlock E G C
            ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args h).symm l⟩))
      | none => 0
  | Sum.inr ⟨j, w, ⟨p, hmem⟩⟩ =>
      match h : valDataMg E G C j w p with
      | some ⟨ar, op, args⟩ =>
          op.value (fun l => z (posBlock E G C
            ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args h).symm l⟩))
      | none => 0

/-- Value-block equations (unit diagonal over analytic operation values). -/
noncomputable def eqVal (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (vtot E G C) :=
  fun b => eqValAt E G C ((Fintype.equivFin (ValIdx E G C)).symm b) z

/-- Preimage intersected with an open continuous-on domain is open. -/
private theorem preimage_inter_open {D D' : ℕ} (f : Blueprint.Space D → Blueprint.Space D')
    (s : Set (Blueprint.Space D)) (U : Set (Blueprint.Space D'))
    (hs : IsOpen s) (hf : ContinuousOn f s) (hU : IsOpen U) :
    IsOpen (f ⁻¹' U ∩ s) := by
  have hcont : ∀ x ∈ f ⁻¹' U ∩ s, ContinuousAt f x := by
    intro x hx
    have hx' : x ∈ f ⁻¹' U ∧ x ∈ s := hx
    obtain ⟨hxU, hxs⟩ := hx'
    have hcw : Tendsto f (nhdsWithin x s) (nhds (f x)) := hf x hxs
    have hnhds : s ∈ nhds x := hs.mem_nhds hxs
    have heq : nhdsWithin x s = nhds x := nhdsWithin_eq_nhds.mpr hnhds
    rw [heq] at hcw
    exact hcw
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx' : x ∈ f ⁻¹' U ∧ x ∈ s := hx
  obtain ⟨hxU, hxs⟩ := hx'
  have hmemU : f x ∈ U := hxU
  exact Filter.inter_mem ((hcont x hx).preimage_mem_nhds (hU.mem_nhds hmemU))
    (hs.mem_nhds hxs)

/-- BaseM set for openness reasoning. -/
private theorem baseM_set_eq :
    { x : Blueprint.Space (a + n + extra) | JetReduction.BaseM E G C x } =
    (⋂ j : UsedOld E, ((fun x : Blueprint.Space (a + n + extra) => oldArgs E j x) ⁻¹'
      (cornerRewriting E G C j).graph.base)) ∩ G.domain := by
  ext x
  unfold JetReduction.BaseM
  simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
    Set.mem_inter_iff]

/-- Old arguments are globally continuous. -/
private theorem oldArgs_continuous (j : UsedOld E) :
    Continuous (fun x : Blueprint.Space (a + n + extra) => oldArgs E j x) := by
  have horig : Continuous (S.original extra) := by
    continuity
  have hargs : Continuous (fun y : Blueprint.Space (a + n) =>
      (E.call j.1).arguments y) := by
    continuity
  unfold oldArgs
  exact hargs.comp horig

/-- Branch tuples are continuous on the base set. -/
private theorem branchTuple_continuousOn :
    ContinuousOn (fun x : Blueprint.Space (a + n + extra) => branchTuple E G C x)
      { x | JetReduction.BaseM E G C x } := by
  rw [continuousOn_pi]
  intro b
  have hpos : branchPos E G C ((Fintype.equivFin (BranchCoords E G C)).symm b) = b := by
    simp only [branchPos, Equiv.toEmbedding_apply]
    exact Equiv.apply_symm_apply _ _
  -- composition function with explicit projections (no destructuring)
  have hcomp : ContinuousOn
      (fun x : Blueprint.Space (a + n + extra) =>
        (cornerRewriting E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch
          (oldArgs E ((Fintype.equivFin (BranchCoords E G C)).symm b).1 x)
          ((Fintype.equivFin (BranchCoords E G C)).symm b).2)
      { x | JetReduction.BaseM E G C x } := by
    have hana := (cornerRewriting E G C
        ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch_analytic
    have hcont : ContinuousOn
        (fun y : Blueprint.Space
            (E.call ((Fintype.equivFin (BranchCoords E G C)).symm b).1.1).argumentCount =>
          (cornerRewriting E G C
            ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch y)
        (cornerRewriting E G C
          ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.base :=
      hana.continuousOn
    have happ : ContinuousOn
        (fun z : Blueprint.Space _ => z ((Fintype.equivFin (BranchCoords E G C)).symm b).2)
        (Set.univ) :=
      (continuous_apply _).continuousOn
    have hbr : ContinuousOn
        (fun y : Blueprint.Space
            (E.call ((Fintype.equivFin (BranchCoords E G C)).symm b).1.1).argumentCount =>
          (cornerRewriting E G C
            ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch y
            ((Fintype.equivFin (BranchCoords E G C)).symm b).2)
        (cornerRewriting E G C
          ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.base :=
      happ.comp hcont (fun y _ => Set.mem_univ _)
    have hold : ContinuousOn
        (fun x : Blueprint.Space (a + n + extra) =>
          oldArgs E ((Fintype.equivFin (BranchCoords E G C)).symm b).1 x)
        { x | JetReduction.BaseM E G C x } :=
      (oldArgs_continuous E
        ((Fintype.equivFin (BranchCoords E G C)).symm b).1).continuousOn
    have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
        JetReduction.BaseM E G C x },
        oldArgs E ((Fintype.equivFin (BranchCoords E G C)).symm b).1 x ∈
        (cornerRewriting E G C
          ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.base := by
      intro x hx
      exact hx.1 ((Fintype.equivFin (BranchCoords E G C)).symm b).1
    have hcomp2 := hbr.comp hold hmaps
    exact hcomp2
  -- transfer to branchTuple coordinate via pointwise equality (reals, no motive issue)
  refine hcomp.congr ?_
  intro x hx
  show branchTuple E G C x b =
    (cornerRewriting E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch
      (oldArgs E ((Fintype.equivFin (BranchCoords E G C)).symm b).1 x)
      ((Fintype.equivFin (BranchCoords E G C)).symm b).2
  have h1 : branchTuple E G C x b =
      branchTuple E G C x
        (branchPos E G C ((Fintype.equivFin (BranchCoords E G C)).symm b)) := by
    rw [hpos]
  rw [h1]
  -- branchPos (symm b) unfolds to equivFin (symm b); eta-normalize for the lemma
  show branchTuple E G C x
      (branchPos E G C ⟨((Fintype.equivFin (BranchCoords E G C)).symm b).1,
        ((Fintype.equivFin (BranchCoords E G C)).symm b).2⟩) = _
  rw [branchTuple_pos]

/-- Root values are continuous on the base set. -/
private theorem rootVals_continuousOn :
    ContinuousOn (fun x : Blueprint.Space (a + n + extra) => RpowElim.rootVals E G C x)
      { x | JetReduction.BaseM E G C x } := by
  rw [continuousOn_pi]
  intro k
  have hmid : ContinuousOn
      (fun x : Blueprint.Space (a + n + extra) =>
        (Fin.append x (branchTuple E G C x)) (RpowElim.rootBase E G C k))
      { x | JetReduction.BaseM E G C x } := by
    obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
        finSumFinEquiv t = RpowElim.rootBase E G C k :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    cases t with
    | inl i =>
        have hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i := by
          rw [← ht]
          exact finSumFinEquiv_apply_left _
        have hfun : (fun x : Blueprint.Space (a + n + extra) =>
            (Fin.append x (branchTuple E G C x)) (RpowElim.rootBase E G C k)) =
            (fun x : Blueprint.Space (a + n + extra) => x i) := by
          funext x
          rw [hk, Fin.append_left]
        rw [hfun]
        exact (continuous_apply i).continuousOn
    | inr b =>
        have hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b := by
          rw [← ht]
          exact finSumFinEquiv_apply_right _
        have hfun : (fun x : Blueprint.Space (a + n + extra) =>
            (Fin.append x (branchTuple E G C x)) (RpowElim.rootBase E G C k)) =
            (fun x : Blueprint.Space (a + n + extra) => branchTuple E G C x b) := by
          funext x
          rw [hk, Fin.append_right]
        rw [hfun]
        have hcoord : ContinuousOn
            ((fun y : Blueprint.Space (branchAdded E G C) => y b) ∘
             (fun x : Blueprint.Space (a + n + extra) => branchTuple E G C x))
            { x | JetReduction.BaseM E G C x } :=
          (continuous_apply b).continuousOn.comp (branchTuple_continuousOn E G C)
            (fun x _ => Set.mem_univ _)
        exact hcoord
  have hrpow : Continuous (fun t : ℝ => Real.rpow t ((1 : ℝ) / RpowElim.rootB E G C k)) := by
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / (RpowElim.rootB E G C k) := by
      positivity
    exact Real.continuous_rpow_const hnn
  have hcomp := hrpow.continuousOn.comp hmid (fun x _ => Set.mem_univ _)
  exact hcomp

/-- Finite appends preserve continuity on a set. -/
private theorem continuousOn_append {m₁ m₂ : ℕ} {f₁ : Blueprint.Space (a + n + extra) → Blueprint.Space m₁}
    {f₂ : Blueprint.Space (a + n + extra) → Blueprint.Space m₂}
    (h₁ : ContinuousOn f₁ { x | JetReduction.BaseM E G C x })
    (h₂ : ContinuousOn f₂ { x | JetReduction.BaseM E G C x }) :
    ContinuousOn (fun x => Fin.append (f₁ x) (f₂ x))
      { x | JetReduction.BaseM E G C x } := by
  rw [continuousOn_pi]
  intro i
  obtain ⟨t, ht⟩ : ∃ t : Fin m₁ ⊕ Fin m₂, finSumFinEquiv t = i :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl j =>
      have hi : i = Fin.castAdd m₂ j := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      have hfun : (fun x : Blueprint.Space (a + n + extra) =>
          Fin.append (f₁ x) (f₂ x) (Fin.castAdd m₂ j)) =
          (fun x : Blueprint.Space (a + n + extra) => f₁ x j) := by
        funext x
        exact (Fin.append_left _ _) j
      have hcoord : ContinuousOn
          (fun x : Blueprint.Space (a + n + extra) => f₁ x j)
          { x | JetReduction.BaseM E G C x } := by
        have hcomp2 : ContinuousOn
            ((fun y : Blueprint.Space m₁ => y j) ∘ f₁)
            { x | JetReduction.BaseM E G C x } :=
          (continuous_apply j).continuousOn.comp h₁ (fun x _ => Set.mem_univ _)
        exact hcomp2
      rw [hi]
      simpa [hfun] using hcoord
  | inr j =>
      have hi : i = Fin.natAdd m₁ j := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      have hfun : (fun x : Blueprint.Space (a + n + extra) =>
          Fin.append (f₁ x) (f₂ x) (Fin.natAdd m₁ j)) =
          (fun x : Blueprint.Space (a + n + extra) => f₂ x j) := by
        funext x
        exact (Fin.append_right _ _) j
      have hcoord : ContinuousOn
          (fun x : Blueprint.Space (a + n + extra) => f₂ x j)
          { x | JetReduction.BaseM E G C x } := by
        have hcomp2 : ContinuousOn
            ((fun y : Blueprint.Space m₂ => y j) ∘ f₂)
            { x | JetReduction.BaseM E G C x } :=
          (continuous_apply j).continuousOn.comp h₂ (fun x _ => Set.mem_univ _)
        exact hcomp2
      rw [hi]
      simpa [hfun] using hcoord

/-- Rpow-stage lifts are continuous on the base set. -/
private theorem liftM_rpow_continuousOn :
    ContinuousOn (fun x : Blueprint.Space (a + n + extra) =>
      RpowElim.liftM_rpow E G C x)
      { x | JetReduction.BaseM E G C x } := by
  have hx : ContinuousOn (fun x : Blueprint.Space (a + n + extra) => x)
      { x | JetReduction.BaseM E G C x } :=
    continuous_id.continuousOn
  have hbr := branchTuple_continuousOn E G C
  have hrt := rootVals_continuousOn E G C
  -- liftM_rpow x = append x (append branch roots); reassociate via append lemmas
  have hinner := continuousOn_append E G C hbr hrt
  have hall := continuousOn_append E G C hx hinner
  -- hall is about append-nested functions; convert to liftM_rpow via defeq
  exact hall

/-- Value arguments are regular at rpow lifts over the base. -/
private theorem valArgV_regular (v : ValIdx E G C) (l : Fin (arityV E G C v))
    (x : Blueprint.Space (a + n + extra)) (hM : JetReduction.BaseM E G C x) :
    (valArgV E G C v l).RegularAt (RpowElim.liftM_rpow E G C x) := by
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have hlt : (Fin.cast har l).val < ar := by
        have := l.isLt
        simpa [har] using this
      have hpre : subtermAt
          (RpowElim.jetExprEqRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (p ++ [(Fin.cast har l).val]) =
          some (args (Fin.cast har l)) :=
        subtermAt_child_ana _ _ _ _ _ ⟨(Fin.cast har l).val, hlt⟩ hsubA
      have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
        (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
      have harg : (args (Fin.cast har l)).RegularAt
          (RpowElim.liftM_rpow E G C x) :=
        LimitStage.regularAt_subterm _ _ _ _ hRtop hpre
      have hval : valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) l =
          args (Fin.cast har l) := by
        have e1 : valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) l =
            (match h : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
                E G C j w p with
              | some ⟨ar', op', args'⟩ => args' (Fin.cast (by
                  simp [arityV, h,
                    _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.Option_map_getD_some]) l)
              | none => .constant 0) := rfl
        rw [e1]
        split
        next a b c d =>
          have hEq : (some ⟨a, b, c⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := d.symm.trans hsome
          cases hEq
          rfl
        next a =>
          simp [hsome] at a
      rw [hval]
      exact harg
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have hlt : (Fin.cast har l).val < ar := by
        have := l.isLt
        simpa [har] using this
      have hpre : subtermAt
          (RpowElim.jetExprMgRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (p ++ [(Fin.cast har l).val]) =
          some (args (Fin.cast har l)) :=
        subtermAt_child_ana _ _ _ _ _ ⟨(Fin.cast har l).val, hlt⟩ hsubA
      have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
        (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
      have harg : (args (Fin.cast har l)).RegularAt
          (RpowElim.liftM_rpow E G C x) :=
        LimitStage.regularAt_subterm _ _ _ _ hRtop hpre
      have hval : valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) l =
          args (Fin.cast har l) := by
        have e1 : valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) l =
            (match h : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
                E G C j w p with
              | some ⟨ar', op', args'⟩ => args' (Fin.cast (by
                  simp [arityV, h,
                    _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.Option_map_getD_some]) l)
              | none => .constant 0) := rfl
        rw [e1]
        split
        next a b c d =>
          have hEq : (some ⟨a, b, c⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := d.symm.trans hsome
          cases hEq
          rfl
        next a =>
          simp [hsome] at a
      rw [hval]
      exact harg

/-- Analytic block values are continuous on the base set. -/
private theorem analyticValsV_continuousOn :
    ContinuousOn (fun x : Blueprint.Space (a + n + extra) => analyticValsV E G C x)
      { x | JetReduction.BaseM E G C x } := by
  rw [continuousOn_pi]
  intro b
  obtain ⟨⟨v, l⟩, hb⟩ :=
    (Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have hocc : occBlockV E G C v l =
      (Fintype.equivFin _) ⟨v, l⟩ := occBlockV_apply E G C v l
  have hfun : (fun x : Blueprint.Space (a + n + extra) =>
      analyticValsV E G C x b) =
      (fun x : Blueprint.Space (a + n + extra) =>
        (valArgV E G C v l).eval (RpowElim.liftM_rpow E G C x)) := by
    funext x
    have hb2 : b = (Fintype.equivFin _) ⟨v, l⟩ := hb.symm
    rw [hb2, ← hocc]
    exact analyticValsV_block E G C x v l
  rw [hfun]
  -- eval is analytic (hence continuous) at each rpow lift over the base
  have hevalOn : ContinuousOn
      ((valArgV E G C v l).eval)
      (RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x }) := by
    intro y hy
    obtain ⟨x, hxM, rfl⟩ := hy
    have hR := valArgV_regular E G C v l x hxM
    have hA := Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
      (valArgV E G C v l) hR
    exact hA.continuousAt.continuousWithinAt
  have hlift := liftM_rpow_continuousOn E G C
  have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
      JetReduction.BaseM E G C x },
      RpowElim.liftM_rpow E G C x ∈
      RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x } := by
    intro x hx
    exact Set.mem_image_of_mem _ hx
  exact hevalOn.comp hlift hmaps

/-- Analytic values are continuous on the base set. -/
private theorem valVals_continuousOn :
    ContinuousOn (fun x : Blueprint.Space (a + n + extra) => valVals E G C x)
      { x | JetReduction.BaseM E G C x } := by
  rw [continuousOn_pi]
  intro b
  obtain ⟨v, hb⟩ := (Fintype.equivFin (ValIdx E G C)).surjective b
  have heq : valSlot E G C v = b := hb
  have hfun : (fun x : Blueprint.Space (a + n + extra) => valVals E G C x b) =
      (fun x : Blueprint.Space (a + n + extra) =>
        valVals E G C x (valSlot E G C v)) := by
    rw [heq]
  rw [hfun]
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have hval : ∀ x : Blueprint.Space (a + n + extra),
          valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        intro x
        have hvs := valVals_slot_eq E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have htuple : ContinuousOn
          (fun x : Blueprint.Space (a + n + extra) => fun l : Fin ar =>
            (args l).eval (RpowElim.liftM_rpow E G C x))
          { x | JetReduction.BaseM E G C x } := by
        rw [continuousOn_pi]
        intro l
        have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)
        -- regularity of this argument via descent from the analytic node
        have hnode : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            (Blueprint.TerminalExpression.analytic ar op args).RegularAt
              (RpowElim.liftM_rpow E G C x) := by
          intro x hM
          exact LimitStage.regularAt_subterm _ _ p _
            (hRtop x hM) hsubA
        have hreg : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            (args l).RegularAt (RpowElim.liftM_rpow E G C x) := by
          intro x hM
          have hn := hnode x hM
          simp only [Blueprint.TerminalExpression.RegularAt] at hn
          exact hn.1 l
        have hevalOn : ContinuousOn ((args l).eval)
            (RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x }) := by
          intro y hy
          obtain ⟨x, hxM, rfl⟩ := hy
          have hR := hreg x hxM
          have hA := Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
            (args l) hR
          exact hA.continuousAt.continuousWithinAt
        have hlift := liftM_rpow_continuousOn E G C
        have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            RpowElim.liftM_rpow E G C x ∈
            RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x } := by
          intro x hx
          exact Set.mem_image_of_mem _ hx
        exact hevalOn.comp hlift hmaps
      have hop : ContinuousOn op.value
          (Metric.ball op.center op.radius) := by
        have hsub : Metric.ball op.center op.radius ⊆
            Metric.ball op.center (2 * op.radius) :=
          Metric.ball_subset_ball (by linarith [op.radius_positive])
        exact op.analytic.continuousOn.mono hsub
      have hball : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
          JetReduction.BaseM E G C x },
          (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) ∈
          Metric.ball op.center op.radius := by
        intro x hM
        have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
        have hnode := LimitStage.regularAt_subterm
          (RpowElim.jetExprEqRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (Blueprint.TerminalExpression.analytic ar op args) p
          (RpowElim.liftM_rpow E G C x) hRtop hsubA
        simp only [Blueprint.TerminalExpression.RegularAt] at hnode
        exact hnode.2
      have hcomp := hop.comp htuple hball
      have hfun2 : (fun x : Blueprint.Space (a + n + extra) =>
          valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) =
          (fun x : Blueprint.Space (a + n + extra) =>
            op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x))) :=
        funext hval
      rw [hfun2]
      exact hcomp
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have hval : ∀ x : Blueprint.Space (a + n + extra),
          valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        intro x
        have hvs := valVals_slot_eq_mg E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have htuple : ContinuousOn
          (fun x : Blueprint.Space (a + n + extra) => fun l : Fin ar =>
            (args l).eval (RpowElim.liftM_rpow E G C x))
          { x | JetReduction.BaseM E G C x } := by
        rw [continuousOn_pi]
        intro l
        have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)
        have hnode : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            (Blueprint.TerminalExpression.analytic ar op args).RegularAt
              (RpowElim.liftM_rpow E G C x) := by
          intro x hM
          exact LimitStage.regularAt_subterm _ _ p _
            (hRtop x hM) hsubA
        have hreg : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            (args l).RegularAt (RpowElim.liftM_rpow E G C x) := by
          intro x hM
          have hn := hnode x hM
          simp only [Blueprint.TerminalExpression.RegularAt] at hn
          exact hn.1 l
        have hevalOn : ContinuousOn ((args l).eval)
            (RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x }) := by
          intro y hy
          obtain ⟨x, hxM, rfl⟩ := hy
          have hR := hreg x hxM
          have hA := Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
            (args l) hR
          exact hA.continuousAt.continuousWithinAt
        have hlift := liftM_rpow_continuousOn E G C
        have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            RpowElim.liftM_rpow E G C x ∈
            RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x } := by
          intro x hx
          exact Set.mem_image_of_mem _ hx
        exact hevalOn.comp hlift hmaps
      have hop : ContinuousOn op.value
          (Metric.ball op.center op.radius) := by
        have hsub : Metric.ball op.center op.radius ⊆
            Metric.ball op.center (2 * op.radius) :=
          Metric.ball_subset_ball (by linarith [op.radius_positive])
        exact op.analytic.continuousOn.mono hsub
      have hball : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
          JetReduction.BaseM E G C x },
          (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) ∈
          Metric.ball op.center op.radius := by
        intro x hM
        have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
        have hnode := LimitStage.regularAt_subterm
          (RpowElim.jetExprMgRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (Blueprint.TerminalExpression.analytic ar op args) p
          (RpowElim.liftM_rpow E G C x) hRtop hsubA
        simp only [Blueprint.TerminalExpression.RegularAt] at hnode
        exact hnode.2
      have hcomp := hop.comp htuple hball
      have hfun2 : (fun x : Blueprint.Space (a + n + extra) =>
          valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) =
          (fun x : Blueprint.Space (a + n + extra) =>
            op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x))) :=
        funext hval
      rw [hfun2]
      exact hcomp

/-- Stage-2 lifts are continuous on the base set. -/
private theorem liftM_full2_continuousOn :
    ContinuousOn (fun x : Blueprint.Space (a + n + extra) => liftM_full2 E G C x)
      { x | JetReduction.BaseM E G C x } := by
  have hx : ContinuousOn (fun x : Blueprint.Space (a + n + extra) => x)
      { x | JetReduction.BaseM E G C x } :=
    continuous_id.continuousOn
  have hbr := branchTuple_continuousOn E G C
  have hrt := rootVals_continuousOn E G C
  have hbl := analyticValsV_continuousOn E G C
  have hvl := valVals_continuousOn E G C
  have h34 := continuousOn_append E G C hbl hvl
  have h234 := continuousOn_append E G C hrt h34
  have h1234 := continuousOn_append E G C hbr h234
  have hall := continuousOn_append E G C hx h1234
  exact hall

/-- Old arguments are analytic on any set. -/
private theorem oldArgs_analyticOnNhd (j : UsedOld E)
    (s : Set (Blueprint.Space (a + n + extra))) :
    AnalyticOnNhd ℝ (fun x : Blueprint.Space (a + n + extra) => oldArgs E j x) s := by
  apply AnalyticOnNhd.pi
  intro i
  have hfun : (fun x : Blueprint.Space (a + n + extra) => oldArgs E j x i) =
      (fun x => x (Fin.castAdd extra (((E.call j.1).slot) i))) := by
    funext x
    simp only [oldArgs, Blueprint.PrimitiveCall.arguments,
      Blueprint.OpenSystem.original]
  rw [hfun]
  exact (ContinuousLinearMap.proj (Fin.castAdd extra (((E.call j.1).slot) i)) :
    Blueprint.Space (a + n + extra) →L[ℝ] ℝ).analyticOnNhd s

/-- Branch tuples are analytic on the base set. -/
private theorem branchTuple_analyticOnNhd :
    AnalyticOnNhd ℝ (fun x : Blueprint.Space (a + n + extra) => branchTuple E G C x)
      { x | JetReduction.BaseM E G C x } := by
  apply AnalyticOnNhd.pi
  intro b
  have hpos : branchPos E G C ((Fintype.equivFin (BranchCoords E G C)).symm b) = b := by
    simp only [branchPos, Equiv.toEmbedding_apply]
    exact Equiv.apply_symm_apply _ _
  have hcomp : AnalyticOnNhd ℝ
      (fun x : Blueprint.Space (a + n + extra) =>
        (cornerRewriting E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch
          (oldArgs E ((Fintype.equivFin (BranchCoords E G C)).symm b).1 x)
          ((Fintype.equivFin (BranchCoords E G C)).symm b).2)
      { x | JetReduction.BaseM E G C x } := by
    have hana := (cornerRewriting E G C
        ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch_analytic
    have hbr' : AnalyticOnNhd ℝ
        ((ContinuousLinearMap.proj
          ((Fintype.equivFin (BranchCoords E G C)).symm b).2 :
          Blueprint.Space (cornerRewriting E G C
            ((Fintype.equivFin (BranchCoords E G C)).symm b).1).extra →L[ℝ] ℝ) ∘
          (cornerRewriting E G C
            ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch)
        (cornerRewriting E G C
          ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.base :=
      (ContinuousLinearMap.proj
        ((Fintype.equivFin (BranchCoords E G C)).symm b).2).comp_analyticOnNhd hana
    have hbr : AnalyticOnNhd ℝ
        (fun y : Blueprint.Space
            (E.call ((Fintype.equivFin (BranchCoords E G C)).symm b).1.1).argumentCount =>
          (cornerRewriting E G C
            ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch y
            ((Fintype.equivFin (BranchCoords E G C)).symm b).2)
        (cornerRewriting E G C
          ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.base := by
      simpa [Function.comp_def] using hbr'
    have hold : AnalyticOnNhd ℝ
        (fun x : Blueprint.Space (a + n + extra) =>
          oldArgs E ((Fintype.equivFin (BranchCoords E G C)).symm b).1 x)
        { x | JetReduction.BaseM E G C x } :=
      oldArgs_analyticOnNhd E
        ((Fintype.equivFin (BranchCoords E G C)).symm b).1 _
    have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
        JetReduction.BaseM E G C x },
        oldArgs E ((Fintype.equivFin (BranchCoords E G C)).symm b).1 x ∈
        (cornerRewriting E G C
          ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.base := by
      intro x hx
      exact hx.1 ((Fintype.equivFin (BranchCoords E G C)).symm b).1
    exact hbr.comp hold hmaps
  apply AnalyticOnNhd.congr (baseM_open E G C) hcomp
  intro x hx
  show ((cornerRewriting E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1).graph.branch
      (oldArgs E ((Fintype.equivFin (BranchCoords E G C)).symm b).1 x)
      ((Fintype.equivFin (BranchCoords E G C)).symm b).2) =
    branchTuple E G C x b
  have h1 : branchTuple E G C x b =
      branchTuple E G C x
        (branchPos E G C ((Fintype.equivFin (BranchCoords E G C)).symm b)) := by
    rw [hpos]
  rw [h1]
  exact (branchTuple_pos E G C _ _ x).symm

/-- Scalar rpow is analytic on the positive half-line. -/
private theorem rpow_analyticOnNhd_pos (c : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => Real.rpow t c) { t | 0 < t } := by
  intro t ht
  have hpos : (0 : ℝ) < t := ht
  have hlog : AnalyticAt ℝ Real.log t := analyticAt_log hpos
  have hmul : AnalyticAt ℝ (fun s : ℝ => Real.log s * c) t :=
    hlog.mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun s : ℝ => Real.exp (Real.log s * c)) t :=
    analyticAt_rexp.comp hmul
  have hpos_nhds : ∀ᶠ s in 𝓝 t, (0 : ℝ) < s := isOpen_Ioi.mem_nhds hpos
  have heq : (fun s : ℝ => Real.exp (Real.log s * c)) =ᶠ[𝓝 t]
      (fun s => Real.rpow s c) := by
    filter_upwards [hpos_nhds] with s hs
    exact (Real.rpow_def_of_pos hs _).symm
  have hrpow : AnalyticAt ℝ (fun s : ℝ => Real.rpow s c) t :=
    hexp.congr heq
  exact hrpow

/-- Mid tuples are analytic on the base set. -/
private theorem midPoint_analyticOnNhd :
    AnalyticOnNhd ℝ
      (fun x : Blueprint.Space (a + n + extra) =>
        Fin.append x (branchTuple E G C x))
      { x | JetReduction.BaseM E G C x } := by
  have hid : AnalyticOnNhd ℝ (fun x : Blueprint.Space (a + n + extra) => x)
      { x | JetReduction.BaseM E G C x } :=
    analyticOnNhd_id
  exact analyticOnNhd_append hid (branchTuple_analyticOnNhd E G C)

/-- Root values are analytic on the base set. -/
private theorem rootVals_analyticOnNhd :
    AnalyticOnNhd ℝ (fun x : Blueprint.Space (a + n + extra) =>
      RpowElim.rootVals E G C x)
      { x | JetReduction.BaseM E G C x } := by
  apply AnalyticOnNhd.pi
  intro k
  have hmid : AnalyticOnNhd ℝ
      (fun x : Blueprint.Space (a + n + extra) =>
        Fin.append x (branchTuple E G C x) (RpowElim.rootBase E G C k))
      { x | JetReduction.BaseM E G C x } :=
    (ContinuousLinearMap.proj (RpowElim.rootBase E G C k) :
      Blueprint.Space (midDim E G C) →L[ℝ] ℝ).comp_analyticOnNhd
      (midPoint_analyticOnNhd E G C)
  have hrpow : AnalyticOnNhd ℝ
      (fun t : ℝ => Real.rpow t ((1 : ℝ) / RpowElim.rootB E G C k))
      { t | 0 < t } :=
    rpow_analyticOnNhd_pos _
  have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
      JetReduction.BaseM E G C x },
      Fin.append x (branchTuple E G C x) (RpowElim.rootBase E G C k) ∈
        { t : ℝ | 0 < t } := by
    intro x hx
    exact RpowElim.rootPositive_rpow E G C x hx k
  have hcomp := hrpow.comp hmid hmaps
  simpa [RpowElim.rootVals, Function.comp_def] using hcomp

/-- Rpow-stage lifts are analytic on the base set. -/
private theorem liftM_rpow_analyticOnNhd :
    AnalyticOnNhd ℝ (fun x : Blueprint.Space (a + n + extra) =>
      RpowElim.liftM_rpow E G C x)
      { x | JetReduction.BaseM E G C x } := by
  have hid : AnalyticOnNhd ℝ (fun x : Blueprint.Space (a + n + extra) => x)
      { x | JetReduction.BaseM E G C x } :=
    analyticOnNhd_id
  have hbr := branchTuple_analyticOnNhd E G C
  have hrt := rootVals_analyticOnNhd E G C
  have hinner := analyticOnNhd_append hbr hrt
  have hall := analyticOnNhd_append hid hinner
  exact hall

/-- Analytic block values are analytic on the base set. -/
private theorem analyticValsV_analyticOnNhd :
    AnalyticOnNhd ℝ (fun x : Blueprint.Space (a + n + extra) => analyticValsV E G C x)
      { x | JetReduction.BaseM E G C x } := by
  apply AnalyticOnNhd.pi
  intro b
  obtain ⟨⟨v, l⟩, hb⟩ :=
    (Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have hocc : occBlockV E G C v l =
      (Fintype.equivFin _) ⟨v, l⟩ := occBlockV_apply E G C v l
  have hfun : (fun x : Blueprint.Space (a + n + extra) =>
      analyticValsV E G C x b) =
      (fun x : Blueprint.Space (a + n + extra) =>
        (valArgV E G C v l).eval (RpowElim.liftM_rpow E G C x)) := by
    funext x
    have hb2 : b = (Fintype.equivFin _) ⟨v, l⟩ := hb.symm
    rw [hb2, ← hocc]
    exact analyticValsV_block E G C x v l
  rw [hfun]
  have hevalOn : AnalyticOnNhd ℝ ((valArgV E G C v l).eval)
      (RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x }) := by
    intro y hy
    obtain ⟨x, hxM, rfl⟩ := hy
    have hR := valArgV_regular E G C v l x hxM
    exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
      (valArgV E G C v l) hR
  have hlift := liftM_rpow_analyticOnNhd E G C
  have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
      JetReduction.BaseM E G C x },
      RpowElim.liftM_rpow E G C x ∈
      RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x } := by
    intro x hx
    exact Set.mem_image_of_mem _ hx
  exact hevalOn.comp hlift hmaps

/-- Analytic values are analytic on the base set. -/
private theorem valVals_analyticOnNhd :
    AnalyticOnNhd ℝ (fun x : Blueprint.Space (a + n + extra) => valVals E G C x)
      { x | JetReduction.BaseM E G C x } := by
  apply AnalyticOnNhd.pi
  intro b
  obtain ⟨v, hb⟩ := (Fintype.equivFin (ValIdx E G C)).surjective b
  have heq : valSlot E G C v = b := hb
  have hfun : (fun x : Blueprint.Space (a + n + extra) => valVals E G C x b) =
      (fun x : Blueprint.Space (a + n + extra) =>
        valVals E G C x (valSlot E G C v)) := by
    rw [heq]
  rw [hfun]
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have hval : ∀ x : Blueprint.Space (a + n + extra),
          valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        intro x
        have hvs := valVals_slot_eq E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have htuple : AnalyticOnNhd ℝ
          (fun x : Blueprint.Space (a + n + extra) => fun l : Fin ar =>
            (args l).eval (RpowElim.liftM_rpow E G C x))
          { x | JetReduction.BaseM E G C x } := by
        apply AnalyticOnNhd.pi
        intro l
        have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)
        have hnode : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            (Blueprint.TerminalExpression.analytic ar op args).RegularAt
              (RpowElim.liftM_rpow E G C x) := by
          intro x hM
          exact LimitStage.regularAt_subterm _ _ p _
            (hRtop x hM) hsubA
        have hreg : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            (args l).RegularAt (RpowElim.liftM_rpow E G C x) := by
          intro x hM
          have hn := hnode x hM
          simp only [Blueprint.TerminalExpression.RegularAt] at hn
          exact hn.1 l
        have hevalOn : AnalyticOnNhd ℝ ((args l).eval)
            (RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x }) := by
          intro y hy
          obtain ⟨x, hxM, rfl⟩ := hy
          have hR := hreg x hxM
          exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
            (args l) hR
        have hlift := liftM_rpow_analyticOnNhd E G C
        have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            RpowElim.liftM_rpow E G C x ∈
            RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x } := by
          intro x hx
          exact Set.mem_image_of_mem _ hx
        exact hevalOn.comp hlift hmaps
      have hop : AnalyticOnNhd ℝ op.value
          (Metric.ball op.center op.radius) := by
        have hsub : Metric.ball op.center op.radius ⊆
            Metric.ball op.center (2 * op.radius) :=
          Metric.ball_subset_ball (by linarith [op.radius_positive])
        exact op.analytic.mono hsub
      have hball : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
          JetReduction.BaseM E G C x },
          (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) ∈
          Metric.ball op.center op.radius := by
        intro x hM
        have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
        have hnode := LimitStage.regularAt_subterm
          (RpowElim.jetExprEqRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (Blueprint.TerminalExpression.analytic ar op args) p
          (RpowElim.liftM_rpow E G C x) hRtop hsubA
        simp only [Blueprint.TerminalExpression.RegularAt] at hnode
        exact hnode.2
      have hcomp := hop.comp htuple hball
      have hfun2 : (fun x : Blueprint.Space (a + n + extra) =>
          valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) =
          (fun x : Blueprint.Space (a + n + extra) =>
            op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x))) :=
        funext hval
      rw [hfun2]
      exact hcomp
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have hval : ∀ x : Blueprint.Space (a + n + extra),
          valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        intro x
        have hvs := valVals_slot_eq_mg E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have htuple : AnalyticOnNhd ℝ
          (fun x : Blueprint.Space (a + n + extra) => fun l : Fin ar =>
            (args l).eval (RpowElim.liftM_rpow E G C x))
          { x | JetReduction.BaseM E G C x } := by
        apply AnalyticOnNhd.pi
        intro l
        have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)
        have hnode : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            (Blueprint.TerminalExpression.analytic ar op args).RegularAt
              (RpowElim.liftM_rpow E G C x) := by
          intro x hM
          exact LimitStage.regularAt_subterm _ _ p _
            (hRtop x hM) hsubA
        have hreg : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            (args l).RegularAt (RpowElim.liftM_rpow E G C x) := by
          intro x hM
          have hn := hnode x hM
          simp only [Blueprint.TerminalExpression.RegularAt] at hn
          exact hn.1 l
        have hevalOn : AnalyticOnNhd ℝ ((args l).eval)
            (RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x }) := by
          intro y hy
          obtain ⟨x, hxM, rfl⟩ := hy
          have hR := hreg x hxM
          exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
            (args l) hR
        have hlift := liftM_rpow_analyticOnNhd E G C
        have hmaps : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
            JetReduction.BaseM E G C x },
            RpowElim.liftM_rpow E G C x ∈
            RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x } := by
          intro x hx
          exact Set.mem_image_of_mem _ hx
        exact hevalOn.comp hlift hmaps
      have hop : AnalyticOnNhd ℝ op.value
          (Metric.ball op.center op.radius) := by
        have hsub : Metric.ball op.center op.radius ⊆
            Metric.ball op.center (2 * op.radius) :=
          Metric.ball_subset_ball (by linarith [op.radius_positive])
        exact op.analytic.mono hsub
      have hball : ∀ x ∈ { x : Blueprint.Space (a + n + extra) |
          JetReduction.BaseM E G C x },
          (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) ∈
          Metric.ball op.center op.radius := by
        intro x hM
        have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
        have hnode := LimitStage.regularAt_subterm
          (RpowElim.jetExprMgRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (Blueprint.TerminalExpression.analytic ar op args) p
          (RpowElim.liftM_rpow E G C x) hRtop hsubA
        simp only [Blueprint.TerminalExpression.RegularAt] at hnode
        exact hnode.2
      have hcomp := hop.comp htuple hball
      have hfun2 : (fun x : Blueprint.Space (a + n + extra) =>
          valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) =
          (fun x : Blueprint.Space (a + n + extra) =>
            op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x))) :=
        funext hval
      rw [hfun2]
      exact hcomp

/-- Branch tails are analytic on the base set. -/
private theorem branchTail_analyticOnNhd :
    AnalyticOnNhd ℝ
      (fun x : Blueprint.Space (a + n + extra) =>
        Fin.append (branchTuple E G C x)
          (Fin.append (RpowElim.rootVals E G C x)
            (Fin.append (analyticValsV E G C x) (valVals E G C x))))
      { x | JetReduction.BaseM E G C x } := by
  have hbr := branchTuple_analyticOnNhd E G C
  have hrt := rootVals_analyticOnNhd E G C
  have hbl := analyticValsV_analyticOnNhd E G C
  have hvl := valVals_analyticOnNhd E G C
  have h34 := analyticOnNhd_append hbl hvl
  have h234 := analyticOnNhd_append hrt h34
  exact analyticOnNhd_append hbr h234

/-- Regularity sets of terminal expressions are open. -/
private theorem regularAt_set_open {D calls : ℕ}
    {P : Fin calls → Blueprint.PrimitiveCall D}
    (e : Blueprint.TerminalExpression P) :
    IsOpen { y : Blueprint.Space D | e.RegularAt y } := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact Hilbert16.MatchingSystems.TerminalExpression.eventually_regularAt e hy

/-- Branch ambient: corner ambients pulled back along old/branch projections. -/
noncomputable def ambientBranch : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  ⋂ c : BranchCoords E G C,
    (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      Fin.append
        (fun i : Fin (E.call c.1.1).argumentCount =>
          z (Fin.castAdd (addC_full2 E G C)
            (Fin.castAdd extra (((E.call c.1.1).slot) i))))
        (fun m : Fin (cornerRewriting E G C c.1).extra =>
          z (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))) ⁻¹'
      (cornerRewriting E G C c.1).graph.ambient

/-- Old-part projection into the base predicate. -/
noncomputable def oldPartBase : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
    fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i)) ⁻¹'
    { x | JetReduction.BaseM E G C x }

/-- Block-regularity ambient: value-argument regularity at rpow lifts
(intersected with the old-part base so the preimage is open; the trailing
base conjunct keeps the ambient below the old-part base even when there are
no block slots). -/
noncomputable def ambientBlockReg : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  (⋂ s : BlockIdx E G C,
    ((fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      RpowElim.liftM_rpow E G C
        (fun i : Fin (a + n + extra) =>
          z (Fin.castAdd (addC_full2 E G C) i))) ⁻¹'
      { y | (valArgV E G C s.1 s.2).RegularAt y } ∩ oldPartBase E G C)) ∩
    oldPartBase E G C

/-- Value-ball ambient: block coordinates lie in operation balls
(stated by inline lookup so no global choice is needed). -/
noncomputable def ambientValBall : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  ⋂ v : ValIdx E G C, { z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) |
    match v with
    | Sum.inl ⟨j, w, ⟨p, hmem⟩⟩ =>
        match h : valDataEq E G C j w p with
        | some ⟨ar, op, args⟩ =>
            (fun l : Fin ar => z (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args h).symm l⟩)) ∈
              Metric.ball op.center op.radius
        | none => True
    | Sum.inr ⟨j, w, ⟨p, hmem⟩⟩ =>
        match h : valDataMg E G C j w p with
        | some ⟨ar, op, args⟩ =>
            (fun l : Fin ar => z (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args h).symm l⟩)) ∈
              Metric.ball op.center op.radius
        | none => True }

/-- Root-positivity ambient: roots and their mid bases stay positive
(needed for uniqueness of positive B-th roots). -/
noncomputable def ambientRootPos : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  (⋂ k : Fin (RpowElim.rd E G C),
    { z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) |
      0 < z (posRoot E G C k) }) ∩
  (⋂ k : Fin (RpowElim.rd E G C),
    { z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) |
      0 < (Fin.append
        (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
        (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)))
        (RpowElim.rootBase E G C k) })

/-- Root-positivity ambient is open. -/
private theorem ambientRootPos_open : IsOpen (ambientRootPos E G C) := by
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro k
    exact isOpen_Ioi.preimage (continuous_apply _)
  · apply isOpen_iInter_of_finite
    intro k
    obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
        finSumFinEquiv t = RpowElim.rootBase E G C k :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    cases t with
    | inl i =>
        have hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i := by
          rw [← ht]
          exact finSumFinEquiv_apply_left _
        have hcont : Continuous (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            (Fin.append
              (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
              (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)))
              (RpowElim.rootBase E G C k)) := by
          have hfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              (Fin.append
                (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
                (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)))
                (RpowElim.rootBase E G C k)) =
              (fun z => z (Fin.castAdd (addC_full2 E G C) i)) := by
            funext z
            rw [hk, Fin.append_left]
          rw [hfun]
          exact continuous_apply _
        exact isOpen_Ioi.preimage hcont
    | inr b =>
        have hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b := by
          rw [← ht]
          exact finSumFinEquiv_apply_right _
        have hcont : Continuous (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            (Fin.append
              (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
              (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)))
              (RpowElim.rootBase E G C k)) := by
          have hfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              (Fin.append
                (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
                (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)))
                (RpowElim.rootBase E G C k)) =
              (fun z => z (posBranch E G C b)) := by
            funext z
            rw [hk, Fin.append_right]
          rw [hfun]
          exact continuous_apply _
        exact isOpen_Ioi.preimage hcont

/-- Graph ambient: all four restrictions. -/
noncomputable def graphAmbient : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  ambientBranch E G C ∩
    (ambientBlockReg E G C ∩ (ambientValBall E G C ∩ ambientRootPos E G C))

/-- Old-part projection is continuous. -/
private theorem oldPart_continuous :
    Continuous (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i)) :=
  (Hilbert16.Graphs.firstBlockCLM (a + n + extra) (addC_full2 E G C)).continuous

/-- Old-part base is open. -/
private theorem oldPartBase_open : IsOpen (oldPartBase E G C) :=
  (baseM_open E G C).preimage (oldPart_continuous E G C)

/-- Branch projection tuples are continuous. -/
private theorem branchProj_continuous (c : BranchCoords E G C) :
    Continuous (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      Fin.append
        (fun i : Fin (E.call c.1.1).argumentCount =>
          z (Fin.castAdd (addC_full2 E G C)
            (Fin.castAdd extra (((E.call c.1.1).slot) i))))
        (fun m : Fin (cornerRewriting E G C c.1).extra =>
          z (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))) := by
  apply continuous_pi
  intro s
  obtain ⟨t, ht⟩ : ∃ t : Fin (E.call c.1.1).argumentCount ⊕
      Fin (cornerRewriting E G C c.1).extra,
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (cornerRewriting E G C c.1).extra i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      simp only [hs, Fin.append_left]
      exact continuous_apply _
  | inr m =>
      have hs : s = Fin.natAdd (E.call c.1.1).argumentCount m := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      simp only [hs, Fin.append_right]
      exact continuous_apply _

/-- Branch ambient is open. -/
private theorem ambientBranch_open : IsOpen (ambientBranch E G C) := by
  apply isOpen_iInter_of_finite
  intro c
  exact ((cornerRewriting E G C c.1).graph.ambient_open).preimage
    (branchProj_continuous E G C c)

/-- Rpow-lift-of-old-part is continuous on the old-part base. -/
private theorem rpowOld_continuousOn :
    ContinuousOn
      (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        RpowElim.liftM_rpow E G C
          (fun i : Fin (a + n + extra) =>
            z (Fin.castAdd (addC_full2 E G C) i)))
      (oldPartBase E G C) := by
  have hlift := liftM_rpow_analyticOnNhd E G C
  have hold : ContinuousOn
      (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
      (oldPartBase E G C) :=
    (oldPart_continuous E G C).continuousOn
  have hmaps : ∀ z ∈ oldPartBase E G C,
      (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i)) ∈
        { x | JetReduction.BaseM E G C x } := by
    intro z hz
    exact hz
  have hcomp := (hlift.continuousOn).comp hold hmaps
  -- liftM_rpow_analyticOnNhd is AnalyticOnNhd; .continuousOn gives ContinuousOn
  exact hcomp

/-- Block-regularity ambient is open. -/
private theorem ambientBlockReg_open : IsOpen (ambientBlockReg E G C) := by
  simp only [ambientBlockReg]
  apply IsOpen.inter _ (oldPartBase_open E G C)
  apply isOpen_iInter_of_finite
  intro s
  exact preimage_inter_open _ _ _ (oldPartBase_open E G C)
    (rpowOld_continuousOn E G C) (regularAt_set_open _)

/-- Value-ball ambient is open. -/
private theorem ambientValBall_open : IsOpen (ambientValBall E G C) := by
  apply isOpen_iInter_of_finite
  intro v
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ :=
        LimitStage.valData_some_inl E G C j w p hmem
      show IsOpen { z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) |
        match h : valDataEq E G C j w p with
        | some ⟨ar', op', args'⟩ =>
            (fun l : Fin ar' => z (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩)) ∈
              Metric.ball op'.center op'.radius
        | none => True }
      have hset : { z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) |
          match h : valDataEq E G C j w p with
          | some ⟨ar', op', args'⟩ =>
              (fun l : Fin ar' => z (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩)) ∈
                Metric.ball op'.center op'.radius
          | none => True } =
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome).symm l⟩)) ⁻¹'
          (Metric.ball op.center op.radius) := by
        ext z
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hset]
      exact Metric.isOpen_ball.preimage (by continuity)
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ :=
        LimitStage.valData_some_inr E G C j w p hmem
      show IsOpen { z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) |
        match h : valDataMg E G C j w p with
        | some ⟨ar', op', args'⟩ =>
            (fun l : Fin ar' => z (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩)) ∈
              Metric.ball op'.center op'.radius
        | none => True }
      have hset : { z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) |
          match h : valDataMg E G C j w p with
          | some ⟨ar', op', args'⟩ =>
              (fun l : Fin ar' => z (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩)) ∈
                Metric.ball op'.center op'.radius
          | none => True } =
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome).symm l⟩)) ⁻¹'
          (Metric.ball op.center op.radius) := by
        ext z
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hset]
      exact Metric.isOpen_ball.preimage (by continuity)

/-- Stage-2 lifts lie in the graph ambient over the base. -/
private theorem liftM_mem_graphAmbient (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    liftM_full2 E G C x ∈ graphAmbient E G C := by
  simp only [graphAmbient, ambientBranch, ambientBlockReg, ambientValBall,
    ambientRootPos, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    have hxj : (fun i : Fin (E.call c.1.1).argumentCount =>
        (liftM_full2 E G C x) (Fin.castAdd (addC_full2 E G C)
          (Fin.castAdd extra (((E.call c.1.1).slot) i)))) =
        oldArgs E c.1 x := by
      funext i
      show (liftM_full2 E G C x) _ = (oldArgs E c.1 x) i
      rw [liftM_full2_first]
      simp only [oldArgs, Blueprint.PrimitiveCall.arguments,
        Blueprint.OpenSystem.original]
    have hyj : (fun m : Fin (cornerRewriting E G C c.1).extra =>
        (liftM_full2 E G C x)
          (posBranch E G C (branchPos E G C ⟨c.1, m⟩))) =
        (cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x) := by
      funext m
      rw [liftM_posBranch]
      exact branchTuple_pos E G C c.1 m x
    have happ : Fin.append
        (fun i : Fin (E.call c.1.1).argumentCount =>
          (liftM_full2 E G C x) (Fin.castAdd (addC_full2 E G C)
            (Fin.castAdd extra (((E.call c.1.1).slot) i))))
        (fun m : Fin (cornerRewriting E G C c.1).extra =>
          (liftM_full2 E G C x)
            (posBranch E G C (branchPos E G C ⟨c.1, m⟩))) =
        Fin.append (oldArgs E c.1 x)
          ((cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x)) := by
      rw [hxj, hyj]
    rw [happ]
    exact ((cornerRewriting E G C c.1).graph.tied
      (oldArgs E c.1 x) (hM.1 c.1)).1
  · have hold : (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
        (Fin.castAdd (addC_full2 E G C) i)) = x :=
      funext (liftM_full2_first E G C x)
    refine ⟨?_, ?_⟩
    · intro s
      refine ⟨?_, ?_⟩
      · show (valArgV E G C s.1 s.2).RegularAt
          (RpowElim.liftM_rpow E G C
            (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
              (Fin.castAdd (addC_full2 E G C) i)))
        rw [hold]
        exact valArgV_regular E G C s.1 s.2 x hM
      · show (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
          (Fin.castAdd (addC_full2 E G C) i)) ∈ { x | JetReduction.BaseM E G C x }
        rw [hold]
        exact hM
    · show (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
        (Fin.castAdd (addC_full2 E G C) i)) ∈ { x | JetReduction.BaseM E G C x }
      rw [hold]
      exact hM
  · intro v
    cases v with
    | inl wj =>
        obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
        obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
          (RpowElim.jetExprEqRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
        have hsome : valDataEq E G C j w p = some ⟨ar, op, args⟩ :=
          valDataEq_correct E G C j w p ar op args hsubA
        have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
          LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
        show (match h : valDataEq E G C j w p with
          | some ⟨ar', op', args'⟩ =>
              (fun l : Fin ar' => (liftM_full2 E G C x) (posBlock E G C
                ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                  Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩)) ∈
                Metric.ball op'.center op'.radius
          | none => True)
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          have hcancel : ∀ l : Fin ar, (Fin.cast
              (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) = l := by
            intro l
            apply Fin.ext
            rfl
          have hblocks : ∀ l : Fin ar, (liftM_full2 E G C x)
              (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
              (args l).eval (RpowElim.liftM_rpow E G C x) := by
            intro l
            have h1 : (liftM_full2 E G C x) (posBlock E G C
                ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
                analyticValsV E G C x (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l)) := by
              simp only [posBlock, liftM_full2, Fin.append_right, Fin.append_left]
            have h2 := analyticValsV_block E G C x (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l)
            have h3 := LimitStage.valArgV_eval_inl E G C j w p hmem ar op args hsome x
              (Fin.cast har.symm l)
            have hcc : (fun l' : Fin ar => (args l').eval
                (RpowElim.liftM_rpow E G C x))
                (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                  (Fin.cast har.symm l)) =
                (args l).eval (RpowElim.liftM_rpow E G C x) := by
              have hbeta : (fun l' : Fin ar => (args l').eval
                  (RpowElim.liftM_rpow E G C x))
                  (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                    (Fin.cast har.symm l)) =
                  (args (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                    (Fin.cast har.symm l))).eval
                  (RpowElim.liftM_rpow E G C x) := rfl
              rw [hbeta, hcancel l]
            have h3c : ((valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
                ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
              rw [h3]
              exact hcc
            exact h1.trans h2 |>.trans h3c
          have htup : (fun l : Fin ar => (liftM_full2 E G C x) (posBlock E G C
              ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) =
              (fun l : Fin ar => (args l).eval
                (RpowElim.liftM_rpow E G C x)) :=
            funext hblocks
          rw [htup]
          have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
          have hnode := LimitStage.regularAt_subterm
            (RpowElim.jetExprEqRpow E G C j w.1
              (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
            (Blueprint.TerminalExpression.analytic ar op args) p
            (RpowElim.liftM_rpow E G C x) hRtop hsubA
          simp only [Blueprint.TerminalExpression.RegularAt] at hnode
          exact hnode.2
        next h =>
          simp [hsome] at h
    | inr wj =>
        obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
        obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
          (RpowElim.jetExprMgRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
        have hsome : valDataMg E G C j w p = some ⟨ar, op, args⟩ :=
          valDataMg_correct E G C j w p ar op args hsubA
        have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
          LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
        show (match h : valDataMg E G C j w p with
          | some ⟨ar', op', args'⟩ =>
              (fun l : Fin ar' => (liftM_full2 E G C x) (posBlock E G C
                ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                  Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩)) ∈
                Metric.ball op'.center op'.radius
          | none => True)
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          have hcancel : ∀ l : Fin ar, (Fin.cast
              (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) = l := by
            intro l
            apply Fin.ext
            rfl
          have hblocks : ∀ l : Fin ar, (liftM_full2 E G C x)
              (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
              (args l).eval (RpowElim.liftM_rpow E G C x) := by
            intro l
            have h1 : (liftM_full2 E G C x) (posBlock E G C
                ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
                analyticValsV E G C x (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l)) := by
              simp only [posBlock, liftM_full2, Fin.append_right, Fin.append_left]
            have h2 := analyticValsV_block E G C x (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l)
            have h3 := LimitStage.valArgV_eval_inr E G C j w p hmem ar op args hsome x
              (Fin.cast har.symm l)
            have hcc : (fun l' : Fin ar => (args l').eval
                (RpowElim.liftM_rpow E G C x))
                (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                  (Fin.cast har.symm l)) =
                (args l).eval (RpowElim.liftM_rpow E G C x) := by
              have hbeta : (fun l' : Fin ar => (args l').eval
                  (RpowElim.liftM_rpow E G C x))
                  (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                    (Fin.cast har.symm l)) =
                  (args (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                    (Fin.cast har.symm l))).eval
                  (RpowElim.liftM_rpow E G C x) := rfl
              rw [hbeta, hcancel l]
            have h3c : ((valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
                ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
              rw [h3]
              exact hcc
            exact h1.trans h2 |>.trans h3c
          have htup : (fun l : Fin ar => (liftM_full2 E G C x) (posBlock E G C
              ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) =
              (fun l : Fin ar => (args l).eval
                (RpowElim.liftM_rpow E G C x)) :=
            funext hblocks
          rw [htup]
          have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
          have hnode := LimitStage.regularAt_subterm
            (RpowElim.jetExprMgRpow E G C j w.1
              (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
            (Blueprint.TerminalExpression.analytic ar op args) p
            (RpowElim.liftM_rpow E G C x) hRtop hsubA
          simp only [Blueprint.TerminalExpression.RegularAt] at hnode
          exact hnode.2
        next h =>
          simp [hsome] at h
  · refine ⟨?_, ?_⟩
    · intro k
      show 0 < (liftM_full2 E G C x) (posRoot E G C k)
      have hu : (liftM_full2 E G C x) (posRoot E G C k) =
          RpowElim.rootVals E G C x k := by
        simp only [posRoot, rootPosFull2_apply, liftM_full2, Fin.append_right,
          Fin.append_left]
      rw [hu]
      simp only [RpowElim.rootVals]
      exact Real.rpow_pos_of_pos
        (RpowElim.rootPositive_rpow E G C x hM k) _
    · intro k
      show 0 < (Fin.append
        (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
          (Fin.castAdd (addC_full2 E G C) i))
        (fun b : Fin (branchAdded E G C) => (liftM_full2 E G C x)
          (posBranch E G C b)))
        (RpowElim.rootBase E G C k)
      have ht : (Fin.append
          (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
            (Fin.castAdd (addC_full2 E G C) i))
          (fun b : Fin (branchAdded E G C) => (liftM_full2 E G C x)
            (posBranch E G C b)))
          (RpowElim.rootBase E G C k) =
          Fin.append x (branchTuple E G C x) (RpowElim.rootBase E G C k) := by
        obtain ⟨t, htk⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
            finSumFinEquiv t = RpowElim.rootBase E G C k :=
          ⟨_, Equiv.apply_symm_apply _ _⟩
        cases t with
        | inl i =>
            have hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i := by
              rw [← htk]
              exact finSumFinEquiv_apply_left _
            rw [hk, Fin.append_left, Fin.append_left]
            simp only [liftM_full2_first]
        | inr b =>
            have hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b := by
              rw [← htk]
              exact finSumFinEquiv_apply_right _
            rw [hk, Fin.append_right, Fin.append_right]
            simp only [liftM_posBranch]
      rw [ht]
      exact RpowElim.rootPositive_rpow E G C x hM k

/-- Graph branch tail. -/
noncomputable def graphBranch (x : Blueprint.Space (a + n + extra)) :
    Blueprint.Space (addC_full2 E G C) :=
  Fin.append (branchTuple E G C x)
    (Fin.append (RpowElim.rootVals E G C x)
      (Fin.append (analyticValsV E G C x) (valVals E G C x)))

/-- Graph branches are analytic on the base. -/
private theorem graphBranch_analyticOnNhd :
    AnalyticOnNhd ℝ (graphBranch E G C) { x | JetReduction.BaseM E G C x } :=
  branchTail_analyticOnNhd E G C

/-- Combined graph equation. -/
noncomputable def graphEquation
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (addC_full2 E G C) :=
  Fin.append (eqBranch E G C z)
    (Fin.append (eqRoot E G C z)
      (Fin.append (eqBlock E G C z) (eqVal E G C z)))

/-- Branch projection tuples are analytic everywhere. -/
private theorem branchProj_analyticOnNhd (c : BranchCoords E G C) :
    AnalyticOnNhd ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      Fin.append
        (fun i : Fin (E.call c.1.1).argumentCount =>
          z (Fin.castAdd (addC_full2 E G C)
            (Fin.castAdd extra (((E.call c.1.1).slot) i))))
        (fun m : Fin (cornerRewriting E G C c.1).extra =>
          z (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))) Set.univ :=
  analyticOnNhd_append
    (by apply AnalyticOnNhd.pi
        intro i
        exact (ContinuousLinearMap.proj (Fin.castAdd (addC_full2 E G C)
          (Fin.castAdd extra (((E.call c.1.1).slot) i))) :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _)
    (by apply AnalyticOnNhd.pi
        intro m
        exact (ContinuousLinearMap.proj (posBranch E G C
          (branchPos E G C ⟨c.1, m⟩)) :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _)

/-- Branch equations are analytic on the branch ambient. -/
private theorem eqBranch_analyticOnNhd :
    AnalyticOnNhd ℝ (eqBranch E G C) (ambientBranch E G C) := by
  apply AnalyticOnNhd.pi
  intro b
  set c : BranchCoords E G C :=
    (Fintype.equivFin (BranchCoords E G C)).symm b with hc
  have e1 : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      eqBranch E G C z b) =
      ((ContinuousLinearMap.proj c.2 :
        Blueprint.Space (cornerRewriting E G C c.1).extra →L[ℝ] ℝ) ∘
        (cornerRewriting E G C c.1).graph.equation ∘
        (fun z => Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            z (Fin.castAdd (addC_full2 E G C)
              (Fin.castAdd extra (((E.call c.1.1).slot) i))))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            z (posBranch E G C (branchPos E G C ⟨c.1, m⟩))))) := rfl
  rw [e1]
  have hcomp : AnalyticOnNhd ℝ
      ((cornerRewriting E G C c.1).graph.equation ∘
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          Fin.append
            (fun i : Fin (E.call c.1.1).argumentCount =>
              z (Fin.castAdd (addC_full2 E G C)
                (Fin.castAdd extra (((E.call c.1.1).slot) i))))
            (fun m : Fin (cornerRewriting E G C c.1).extra =>
              z (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))))
      (ambientBranch E G C) := by
    have hproj : AnalyticOnNhd ℝ
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          Fin.append
            (fun i : Fin (E.call c.1.1).argumentCount =>
              z (Fin.castAdd (addC_full2 E G C)
                (Fin.castAdd extra (((E.call c.1.1).slot) i))))
            (fun m : Fin (cornerRewriting E G C c.1).extra =>
              z (posBranch E G C (branchPos E G C ⟨c.1, m⟩))))
        (ambientBranch E G C) :=
      (branchProj_analyticOnNhd E G C c).mono (Set.subset_univ _)
    apply AnalyticOnNhd.comp
      (cornerRewriting E G C c.1).graph.equation_analytic hproj
    intro z hz
    simp only [ambientBranch, Set.mem_iInter, Set.mem_preimage] at hz
    exact hz c
  exact (ContinuousLinearMap.proj c.2).comp_analyticOnNhd hcomp

/-- Root equations are analytic everywhere. -/
private theorem eqRoot_analyticOnNhd :
    AnalyticOnNhd ℝ (eqRoot E G C) Set.univ := by
  apply AnalyticOnNhd.pi
  intro k
  have hu : AnalyticOnNhd ℝ
      (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        ((z (posRoot E G C k)) ^ (RpowElim.rootB E G C k))) Set.univ :=
    (((ContinuousLinearMap.proj (posRoot E G C k) :
      Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _).pow
      (RpowElim.rootB E G C k))
  have ht : AnalyticOnNhd ℝ
      (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        (Fin.append
          (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
          (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)))
          (RpowElim.rootBase E G C k)) Set.univ := by
    have hmid : AnalyticOnNhd ℝ
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          Fin.append
            (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
            (fun b : Fin (branchAdded E G C) => z (posBranch E G C b))) Set.univ :=
      analyticOnNhd_append
        (by apply AnalyticOnNhd.pi
            intro i
            exact (ContinuousLinearMap.proj (Fin.castAdd (addC_full2 E G C) i) :
              Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _)
        (by apply AnalyticOnNhd.pi
            intro b
            exact (ContinuousLinearMap.proj (posBranch E G C b) :
              Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _)
    exact (ContinuousLinearMap.proj (RpowElim.rootBase E G C k) :
      Blueprint.Space (midDim E G C) →L[ℝ] ℝ).comp_analyticOnNhd hmid
  have e1 : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      eqRoot E G C z k) =
      (fun z => ((z (posRoot E G C k)) ^ (RpowElim.rootB E G C k)) -
        (Fin.append
          (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
          (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)))
          (RpowElim.rootBase E G C k)) := rfl
  rw [e1]
  exact hu.sub ht

/-- Block evaluations are analytic on the block-regularity ambient. -/
private theorem blockEval_analyticOnNhd (s : BlockIdx E G C) :
    AnalyticOnNhd ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      blockEval E G C s z)
      (ambientBlockReg E G C) := by
  have hmember : ∀ z ∈ ambientBlockReg E G C,
      z ∈ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        RpowElim.liftM_rpow E G C
          (fun i : Fin (a + n + extra) =>
            z (Fin.castAdd (addC_full2 E G C) i))) ⁻¹'
        { y | (valArgV E G C s.1 s.2).RegularAt y } ∩ oldPartBase E G C := by
    intro z hz
    simp only [ambientBlockReg, Set.mem_inter_iff, Set.mem_iInter] at hz
    exact hz.1 s
  have hinner : AnalyticOnNhd ℝ
      (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        RpowElim.liftM_rpow E G C
          (fun i : Fin (a + n + extra) =>
            z (Fin.castAdd (addC_full2 E G C) i)))
      (ambientBlockReg E G C) := by
    have hbase : AnalyticOnNhd ℝ
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          RpowElim.liftM_rpow E G C
            (fun i : Fin (a + n + extra) =>
              z (Fin.castAdd (addC_full2 E G C) i)))
        (oldPartBase E G C) := by
      have hlift := liftM_rpow_analyticOnNhd E G C
      have hold : AnalyticOnNhd ℝ
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun i : Fin (a + n + extra) =>
              z (Fin.castAdd (addC_full2 E G C) i))
          (oldPartBase E G C) :=
        ((Hilbert16.Graphs.firstBlockCLM (a + n + extra)
          (addC_full2 E G C)).analyticOnNhd _).mono (Set.subset_univ _)
      exact hlift.comp hold (fun z hz => hz)
    exact hbase.mono Set.inter_subset_right
  have heval : AnalyticOnNhd ℝ ((valArgV E G C s.1 s.2).eval)
      (RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x }) := by
    intro y hy
    obtain ⟨x, hxM, rfl⟩ := hy
    have hR := valArgV_regular E G C s.1 s.2 x hxM
    exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
      (valArgV E G C s.1 s.2) hR
  have hmaps : ∀ z ∈ ambientBlockReg E G C,
      RpowElim.liftM_rpow E G C
        (fun i : Fin (a + n + extra) =>
          z (Fin.castAdd (addC_full2 E G C) i)) ∈
        RpowElim.liftM_rpow E G C '' { x | JetReduction.BaseM E G C x } := by
    intro z hz
    obtain ⟨hreg, hbase⟩ := hmember z hz
    exact Set.mem_image_of_mem _ hbase
  have hcomp := heval.comp hinner hmaps
  have hfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      blockEval E G C s z) =
      ((valArgV E G C s.1 s.2).eval ∘
        (fun z => RpowElim.liftM_rpow E G C
          (fun i : Fin (a + n + extra) =>
            z (Fin.castAdd (addC_full2 E G C) i)))) := rfl
  rw [hfun]
  exact hcomp

/-- Block equations are analytic on the block-regularity ambient. -/
private theorem eqBlock_analyticOnNhd :
    AnalyticOnNhd ℝ (eqBlock E G C) (ambientBlockReg E G C) := by
  apply AnalyticOnNhd.pi
  intro b
  obtain ⟨s, hb⟩ := (Fintype.equivFin
    (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have heq : (Fintype.equivFin
      (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b = s := by
    rw [← hb, Equiv.symm_apply_apply]
  have hval : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      eqBlock E G C z b) =
      (fun z => z (posBlock E G C s) - blockEval E G C s z) := by
    funext z
    simp only [eqBlock, heq]
  rw [hval]
  exact ((ContinuousLinearMap.proj (posBlock E G C s) :
    Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _).sub
    (blockEval_analyticOnNhd E G C s)

/-- Value equations are analytic on the value-ball ambient. -/
private theorem eqVal_analyticOnNhd :
    AnalyticOnNhd ℝ (eqVal E G C) (ambientValBall E G C) := by
  apply AnalyticOnNhd.pi
  intro b
  obtain ⟨v, hb⟩ := (Fintype.equivFin (ValIdx E G C)).surjective b
  have heq : (Fintype.equivFin (ValIdx E G C)).symm b = v := by
    rw [← hb, Equiv.symm_apply_apply]
  have hvalfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      eqVal E G C z b) =
      (fun z => eqValAt E G C v z) := by
    funext z
    simp only [eqVal, heq]
  rw [hvalfun]
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ :=
        LimitStage.valData_some_inl E G C j w p hmem
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have hredfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) z) =
          (fun z => (z (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) -
            op.value (fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))) := by
        funext z
        have e1 : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) z =
            ((z (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) -
              match h : valDataEq E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => z (posBlock E G C
                    ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hredfun]
      have htup : AnalyticOnNhd ℝ
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))
          (ambientValBall E G C) := by
        apply AnalyticOnNhd.pi
        intro l
        exact (ContinuousLinearMap.proj (posBlock E G C
          ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _
      have hmaps : ∀ z ∈ ambientValBall E G C,
          (fun l : Fin ar => z (posBlock E G C
            ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) ∈
            Metric.ball op.center op.radius := by
        intro z hz
        simp only [ambientValBall, Set.mem_iInter, Set.mem_setOf_eq] at hz
        have h0 := hz (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
        change (match h : valDataEq E G C j w p with
          | some ⟨ar', op', args'⟩ =>
              (fun l : Fin ar' => z (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩)) ∈
                Metric.ball op'.center op'.radius
          | none => True) at h0
        split at h0
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          exact h0
        next h =>
          simp [hsome] at h
      have hop : AnalyticOnNhd ℝ op.value
          (Metric.ball op.center op.radius) := by
        have hsub : Metric.ball op.center op.radius ⊆
            Metric.ball op.center (2 * op.radius) :=
          Metric.ball_subset_ball (by linarith [op.radius_positive])
        exact op.analytic.mono hsub
      have hcomp := hop.comp htup hmaps
      exact ((ContinuousLinearMap.proj (posVal E G C
        (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) :
        Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _).sub
        (by simpa [Function.comp_def] using hcomp)
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ :=
        LimitStage.valData_some_inr E G C j w p hmem
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have hredfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) z) =
          (fun z => (z (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) -
            op.value (fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))) := by
        funext z
        have e1 : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) z =
            ((z (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) -
              match h : valDataMg E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => z (posBlock E G C
                    ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hredfun]
      have htup : AnalyticOnNhd ℝ
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))
          (ambientValBall E G C) := by
        apply AnalyticOnNhd.pi
        intro l
        exact (ContinuousLinearMap.proj (posBlock E G C
          ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _
      have hmaps : ∀ z ∈ ambientValBall E G C,
          (fun l : Fin ar => z (posBlock E G C
            ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) ∈
            Metric.ball op.center op.radius := by
        intro z hz
        simp only [ambientValBall, Set.mem_iInter, Set.mem_setOf_eq] at hz
        have h0 := hz (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
        change (match h : valDataMg E G C j w p with
          | some ⟨ar', op', args'⟩ =>
              (fun l : Fin ar' => z (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩)) ∈
                Metric.ball op'.center op'.radius
          | none => True) at h0
        split at h0
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          exact h0
        next h =>
          simp [hsome] at h
      have hop : AnalyticOnNhd ℝ op.value
          (Metric.ball op.center op.radius) := by
        have hsub : Metric.ball op.center op.radius ⊆
            Metric.ball op.center (2 * op.radius) :=
          Metric.ball_subset_ball (by linarith [op.radius_positive])
        exact op.analytic.mono hsub
      have hcomp := hop.comp htup hmaps
      exact ((ContinuousLinearMap.proj (posVal E G C
        (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) :
        Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _).sub
        (by simpa [Function.comp_def] using hcomp)

/-- Appending zero tuples gives zero. -/
private theorem append_zero_eq {m₁ m₂ : ℕ} :
    Fin.append (0 : Blueprint.Space m₁) (0 : Blueprint.Space m₂) = 0 := by
  funext i
  obtain ⟨t, ht⟩ : ∃ t : Fin m₁ ⊕ Fin m₂, finSumFinEquiv t = i :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl j =>
      have hi : i = Fin.castAdd m₂ j := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      simp [hi]
  | inr j =>
      have hi : i = Fin.natAdd m₁ j := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      simp [hi]

/-- Combined equations are analytic on the graph ambient. -/
private theorem graphEquation_analyticOnNhd :
    AnalyticOnNhd ℝ (graphEquation E G C) (graphAmbient E G C) := by
  have sBr : graphAmbient E G C ⊆ ambientBranch E G C := by
    intro z hz
    simp only [graphAmbient, Set.mem_inter_iff] at hz
    exact hz.1
  have sBl : graphAmbient E G C ⊆ ambientBlockReg E G C := by
    intro z hz
    simp only [graphAmbient, Set.mem_inter_iff] at hz
    exact hz.2.1
  have sVl : graphAmbient E G C ⊆ ambientValBall E G C := by
    intro z hz
    simp only [graphAmbient, Set.mem_inter_iff] at hz
    exact hz.2.2.1
  have h1 : AnalyticOnNhd ℝ (eqBranch E G C) (graphAmbient E G C) :=
    (eqBranch_analyticOnNhd E G C).mono sBr
  have h2 : AnalyticOnNhd ℝ (eqRoot E G C) (graphAmbient E G C) :=
    (eqRoot_analyticOnNhd E G C).mono (Set.subset_univ _)
  have h3 : AnalyticOnNhd ℝ (eqBlock E G C) (graphAmbient E G C) :=
    (eqBlock_analyticOnNhd E G C).mono sBl
  have h4 : AnalyticOnNhd ℝ (eqVal E G C) (graphAmbient E G C) :=
    (eqVal_analyticOnNhd E G C).mono sVl
  have hall := analyticOnNhd_append h1
    (analyticOnNhd_append h2 (analyticOnNhd_append h3 h4))
  exact hall

/-- Branch equations as a function of old and branch parts only. -/
noncomputable def branchEqOf (xo : Blueprint.Space (a + n + extra))
    (yB : Blueprint.Space (branchAdded E G C)) :
    Blueprint.Space (branchAdded E G C) :=
  fun b =>
    let c := (Fintype.equivFin (BranchCoords E G C)).symm b
    (cornerRewriting E G C c.1).graph.equation
      (Fin.append
        (fun i : Fin (E.call c.1.1).argumentCount =>
          (S.original extra xo) (((E.call c.1.1).slot) i))
        (fun m : Fin (cornerRewriting E G C c.1).extra =>
          yB (branchPos E G C ⟨c.1, m⟩)))
      ((Fintype.equivFin (BranchCoords E G C)).symm b).2

/-- Full branch equations agree with the two-part version. -/
private theorem eqBranch_two_part (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    eqBranch E G C z =
      branchEqOf E G C
        (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
        (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)) := by
  funext b
  set c : BranchCoords E G C :=
    (Fintype.equivFin (BranchCoords E G C)).symm b with hc
  have happ : Fin.append
      (fun i : Fin (E.call c.1.1).argumentCount =>
        z (Fin.castAdd (addC_full2 E G C)
          (Fin.castAdd extra (((E.call c.1.1).slot) i))))
      (fun m : Fin (cornerRewriting E G C c.1).extra =>
        z (posBranch E G C (branchPos E G C ⟨c.1, m⟩))) =
      Fin.append
        (fun i : Fin (E.call c.1.1).argumentCount =>
          ((S.original extra
            (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i)))
            (((E.call c.1.1).slot) i)))
        (fun m : Fin (cornerRewriting E G C c.1).extra =>
          (fun b : Fin (branchAdded E G C) => z (posBranch E G C b))
            (branchPos E G C ⟨c.1, m⟩)) := by
    funext s
    obtain ⟨t, ht⟩ : ∃ t : Fin (E.call c.1.1).argumentCount ⊕
        Fin (cornerRewriting E G C c.1).extra,
        finSumFinEquiv t = s :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    cases t with
    | inl i =>
        have hs : s = Fin.castAdd (cornerRewriting E G C c.1).extra i := by
          rw [← ht]
          exact finSumFinEquiv_apply_left _
        simp only [hs, Fin.append_left, Blueprint.OpenSystem.original,
          Fin.append_left]
    | inr m =>
        have hs : s = Fin.natAdd (E.call c.1.1).argumentCount m := by
          rw [← ht]
          exact finSumFinEquiv_apply_right _
        simp only [hs, Fin.append_right]
  have hred1 : eqBranch E G C z b =
      (cornerRewriting E G C c.1).graph.equation
        (Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            z (Fin.castAdd (addC_full2 E G C)
              (Fin.castAdd extra (((E.call c.1.1).slot) i))))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            z (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))) c.2 := rfl
  have hred2 : branchEqOf E G C
        (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i))
        (fun b : Fin (branchAdded E G C) => z (posBranch E G C b)) b =
      (cornerRewriting E G C c.1).graph.equation
        (Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            ((S.original extra
              (fun i : Fin (a + n + extra) => z (Fin.castAdd (addC_full2 E G C) i)))
              (((E.call c.1.1).slot) i)))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            (fun b : Fin (branchAdded E G C) => z (posBranch E G C b))
              (branchPos E G C ⟨c.1, m⟩))) c.2 := rfl
  rw [hred1, hred2, happ]

/-- Corner derivative at fixed old arguments (bijective by corner regularity). -/
noncomputable def cornerDeriv (j : UsedOld E) (xo : Blueprint.Space (a + n + extra)) :
    (Blueprint.Space (cornerRewriting E G C j).extra →L[ℝ]
      Blueprint.Space (cornerRewriting E G C j).extra) :=
  fderiv ℝ (fun yj => (cornerRewriting E G C j).graph.equation
    (Fin.append (oldArgs E j xo) yj))
    ((cornerRewriting E G C j).graph.branch (oldArgs E j xo))

/-- Corner derivatives are bijective on the base. -/
private theorem cornerDeriv_bijective (j : UsedOld E) (xo : Blueprint.Space (a + n + extra))
    (h : oldArgs E j xo ∈ (cornerRewriting E G C j).graph.base) :
    Function.Bijective (cornerDeriv E G C j xo) :=
  (cornerRewriting E G C j).graph.regular _ h

/-- Restriction to one corner's branch block. -/
noncomputable def restrictBlock (j : UsedOld E) :
    (Blueprint.Space (branchAdded E G C) →L[ℝ]
      Blueprint.Space (cornerRewriting E G C j).extra) :=
  ContinuousLinearMap.pi fun m' =>
    ContinuousLinearMap.proj (branchPos E G C ⟨j, m'⟩)

/-- Assembled branch derivative (block-diagonal over corners). -/
noncomputable def branchDerivCLM (xo : Blueprint.Space (a + n + extra)) :
    (Blueprint.Space (branchAdded E G C) →L[ℝ]
      Blueprint.Space (branchAdded E G C)) :=
  ContinuousLinearMap.pi fun b =>
    ((ContinuousLinearMap.proj ((Fintype.equivFin (BranchCoords E G C)).symm b).2 :
      Blueprint.Space (cornerRewriting E G C
        ((Fintype.equivFin (BranchCoords E G C)).symm b).1).extra →L[ℝ] ℝ) ∘L
      (cornerDeriv E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1 xo) ∘L
      (restrictBlock E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1))

/-- Application rule for the assembled branch derivative. -/
private theorem branchDeriv_apply (xo : Blueprint.Space (a + n + extra))
    (u : Blueprint.Space (branchAdded E G C)) (b : Fin (branchAdded E G C)) :
    ((branchDerivCLM E G C xo) u) b =
      (cornerDeriv E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1 xo)
        ((restrictBlock E G C
          ((Fintype.equivFin (BranchCoords E G C)).symm b).1) u)
        ((Fintype.equivFin (BranchCoords E G C)).symm b).2 := by
  simp only [branchDerivCLM, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- Branch positions invert through the coordinate equivalence. -/
private theorem branchPos_symm (b : Fin (branchAdded E G C)) :
    branchPos E G C ((Fintype.equivFin (BranchCoords E G C)).symm b) = b := by
  simp only [branchPos, Equiv.toEmbedding_apply]
  exact Equiv.apply_symm_apply _ _

/-- Assembled branch derivatives are bijective. -/
private theorem branchDeriv_bijective (xo : Blueprint.Space (a + n + extra))
    (hM : ∀ j : UsedOld E, oldArgs E j xo ∈ (cornerRewriting E G C j).graph.base) :
    Function.Bijective (branchDerivCLM E G C xo) := by
  constructor
  · intro u v huv
    have hper : ∀ j : UsedOld E, (restrictBlock E G C j) u =
        (restrictBlock E G C j) v := by
      intro j
      have hDj := (cornerDeriv_bijective E G C j xo (hM j)).1
      apply hDj
      funext m
      have h1 := congrFun huv
        ((Fintype.equivFin (BranchCoords E G C)) ⟨j, m⟩)
      simp only [branchDeriv_apply] at h1
      have hsymm : (Fintype.equivFin (BranchCoords E G C)).symm
          ((Fintype.equivFin (BranchCoords E G C)) ⟨j, m⟩) = ⟨j, m⟩ :=
        Equiv.symm_apply_apply _ _
      rw [hsymm] at h1
      exact h1
    funext b
    have hpos := branchPos_symm E G C b
    have hbj : u b = ((restrictBlock E G C
        ((Fintype.equivFin (BranchCoords E G C)).symm b).1) u)
        ((Fintype.equivFin (BranchCoords E G C)).symm b).2 := by
      simp only [restrictBlock, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, hpos]
    have hbj' : v b = ((restrictBlock E G C
        ((Fintype.equivFin (BranchCoords E G C)).symm b).1) v)
        ((Fintype.equivFin (BranchCoords E G C)).symm b).2 := by
      simp only [restrictBlock, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, hpos]
    rw [hbj, hbj']
    exact congrFun (hper _) _
  · intro w
    classical
    have hchoice : ∀ j : UsedOld E, ∃ vj : Blueprint.Space
        (cornerRewriting E G C j).extra,
        (cornerDeriv E G C j xo) vj =
          (fun m => w (branchPos E G C ⟨j, m⟩)) := by
      intro j
      exact (cornerDeriv_bijective E G C j xo (hM j)).2 _
    choose vj hvj using hchoice
    refine ⟨fun b => vj ((Fintype.equivFin (BranchCoords E G C)).symm b).1
      ((Fintype.equivFin (BranchCoords E G C)).symm b).2, ?_⟩
    funext b
    rw [branchDeriv_apply]
    have hrestr : (restrictBlock E G C
        ((Fintype.equivFin (BranchCoords E G C)).symm b).1)
        (fun b => vj ((Fintype.equivFin (BranchCoords E G C)).symm b).1
          ((Fintype.equivFin (BranchCoords E G C)).symm b).2) =
        vj ((Fintype.equivFin (BranchCoords E G C)).symm b).1 := by
      funext m
      simp only [restrictBlock, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply]
      have hsymm : (Fintype.equivFin (BranchCoords E G C)).symm
          (branchPos E G C ⟨((Fintype.equivFin
            (BranchCoords E G C)).symm b).1, m⟩) =
          ⟨((Fintype.equivFin (BranchCoords E G C)).symm b).1, m⟩ := by
        have hpos : branchPos E G C ⟨((Fintype.equivFin
            (BranchCoords E G C)).symm b).1, m⟩ =
            (Fintype.equivFin (BranchCoords E G C)) ⟨((Fintype.equivFin
              (BranchCoords E G C)).symm b).1, m⟩ := rfl
        rw [hpos, Equiv.symm_apply_apply]
      show vj _ _ = vj _ m
      rw [hsymm]
    rw [hrestr]
    have htarget := hvj ((Fintype.equivFin (BranchCoords E G C)).symm b).1
    have hpos := branchPos_symm E G C b
    calc (cornerDeriv E G C ((Fintype.equivFin (BranchCoords E G C)).symm b).1 xo)
          (vj ((Fintype.equivFin (BranchCoords E G C)).symm b).1)
          ((Fintype.equivFin (BranchCoords E G C)).symm b).2
        = (fun m => w (branchPos E G C
            ⟨((Fintype.equivFin (BranchCoords E G C)).symm b).1, m⟩))
          ((Fintype.equivFin (BranchCoords E G C)).symm b).2 := by
          rw [htarget]
      _ = w (branchPos E G C ((Fintype.equivFin (BranchCoords E G C)).symm b)) := rfl
      _ = w b := by rw [hpos]

/-- Graph ambient is open. -/
private theorem graphAmbient_open : IsOpen (graphAmbient E G C) :=
  (ambientBranch_open E G C).inter
    ((ambientBlockReg_open E G C).inter
      ((ambientValBall_open E G C).inter (ambientRootPos_open E G C)))

private theorem blockW_open (s : BlockIdx E G C) :
    IsOpen (blockQuot E G C s).2.2 :=
  (Classical.choose_spec (blockQuot_exists E G C s)).2.2.1

/-- Block W membership of the full limit. -/
private theorem blockW_mem (s : BlockIdx E G C) :
    LimitStage.limFull E G C ∈ (blockQuot E G C s).2.2 :=
  (Classical.choose_spec (blockQuot_exists E G C s)).2.2.2.1

/-- The graph base is the base predicate (direct equations need no W-restriction;
tied holds globally on the base by definitional eval agreements). -/
def graphBase : Set (Blueprint.Space (a + n + extra)) :=
  { x | JetReduction.BaseM E G C x }

/-- The graph base is open. -/
private theorem graphBase_open : IsOpen (graphBase E G C) :=
  baseM_open E G C

/-- Base points satisfy the base predicate. -/
private theorem graphBase_mem (x : Blueprint.Space (a + n + extra))
    (hx : x ∈ graphBase E G C) :
    JetReduction.BaseM E G C x :=
  hx

/-- Stage-2 lifts expose roots at root positions. -/
private theorem liftM_posRoot (x : Blueprint.Space (a + n + extra))
    (k : Fin (RpowElim.rd E G C)) :
    liftM_full2 E G C x (posRoot E G C k) =
      (RpowElim.rootVals E G C x) k := by
  simp only [posRoot, rootPosFull2_apply, liftM_full2, Fin.append_right,
    Fin.append_left]
/-- Stage-2 lifts expose blocks at block positions. -/
private theorem liftM_posBlock (x : Blueprint.Space (a + n + extra))
    (s : BlockIdx E G C) :
    liftM_full2 E G C x (posBlock E G C s) =
      analyticValsV E G C x (occBlockV E G C s.1 s.2) := by
  simp only [posBlock, liftM_full2, Fin.append_right, Fin.append_left]
/-- Stage-2 lifts expose values at value positions. -/
private theorem liftM_posVal (x : Blueprint.Space (a + n + extra))
    (v : ValIdx E G C) :
    liftM_full2 E G C x (posVal E G C v) =
      valVals E G C x (valSlot E G C v) := by
  simp only [posVal, liftM_full2, Fin.append_right, Fin.append_left]

/-- Value equations vanish at lifts on the base. -/
private theorem eqVal_tied (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    eqVal E G C (liftM_full2 E G C x) = 0 := by
  funext b
  obtain ⟨v, hb⟩ := (Fintype.equivFin (ValIdx E G C)).surjective b
  have heq : (Fintype.equivFin (ValIdx E G C)).symm b = v := by
    rw [← hb, Equiv.symm_apply_apply]
  have hval : eqVal E G C (liftM_full2 E G C x) b =
      eqValAt E G C v (liftM_full2 E G C x) := by
    simp only [eqVal, heq]
  rw [hval]
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have e1 : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (liftM_full2 E G C x) =
          ((liftM_full2 E G C x) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
            match h : valDataEq E G C j w p with
            | some ⟨ar', op', args'⟩ =>
                op'.value (fun l => (liftM_full2 E G C x) (posBlock E G C
                  ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                    Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩))
            | none => 0) := rfl
      have hred : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (liftM_full2 E G C x) =
          (liftM_full2 E G C x) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
          op.value (fun l => (liftM_full2 E G C x)
            (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast har.symm l⟩)) := by
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hred]
      have hVV : (liftM_full2 E G C x)
          (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) :=
        liftM_posVal E G C x _
      have hslot : valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hvs := valVals_slot_eq E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      -- cast cancellation: double casts collapse (Fin.ext + val rfl)
      have hcancel : ∀ l : Fin ar, (Fin.cast
          (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
          (Fin.cast har.symm l)) = l := by
        intro l
        apply Fin.ext
        rfl
      have hblocks : ∀ l : Fin ar, (liftM_full2 E G C x)
          (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
          (args l).eval (RpowElim.liftM_rpow E G C x) := by
        intro l
        have h1 := liftM_posBlock E G C x
          ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩
        have h2 := analyticValsV_block E G C x (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
          (Fin.cast har.symm l)
        have h3 := LimitStage.valArgV_eval_inl E G C j w p hmem ar op args hsome x
          (Fin.cast har.symm l)
        -- h3 : valArgV-eval = tuple (Fin.cast _ (Fin.cast har.symm l)); cancel inner
        -- instead: rewrite h3's double cast via hcancel, then trans chain
        have h3c : ((valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
            (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
            ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
          have hcc : (fun l' : Fin ar => (args l').eval
              (RpowElim.liftM_rpow E G C x))
              (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l)) =
              (args l).eval (RpowElim.liftM_rpow E G C x) := by
            have hbeta : (fun l' : Fin ar => (args l').eval
                (RpowElim.liftM_rpow E G C x))
                (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                  (Fin.cast har.symm l)) =
                (args (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                  (Fin.cast har.symm l))).eval
                (RpowElim.liftM_rpow E G C x) := rfl
            rw [hbeta, hcancel l]
          -- h3 RHS matches hcc LHS? h3 : valArgV-eval = tuple-double-cast.
          -- tuple-double-cast is defeq to hcc LHS? Both are function applications;
          -- rewrite h3 then hcc.
          rw [h3]
          exact hcc
        exact h1.trans h2 |>.trans h3c
      have hfin : op.value (fun l => (liftM_full2 E G C x)
          (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        congr 1
        funext l
        exact hblocks l
      rw [hVV, hslot, hfin, sub_self]
      rfl
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have e1 : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (liftM_full2 E G C x) =
          ((liftM_full2 E G C x) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
            match h : valDataMg E G C j w p with
            | some ⟨ar', op', args'⟩ =>
                op'.value (fun l => (liftM_full2 E G C x) (posBlock E G C
                  ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                    Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩))
            | none => 0) := rfl
      have hred : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (liftM_full2 E G C x) =
          (liftM_full2 E G C x) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
          op.value (fun l => (liftM_full2 E G C x)
            (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) := by
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hred]
      have hVV : (liftM_full2 E G C x)
          (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) :=
        liftM_posVal E G C x _
      have hslot : valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hvs := valVals_slot_eq_mg E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have hcancel : ∀ l : Fin ar, (Fin.cast
          (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
          (Fin.cast har.symm l)) = l := by
        intro l
        apply Fin.ext
        rfl
      have hblocks : ∀ l : Fin ar, (liftM_full2 E G C x)
          (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
          (args l).eval (RpowElim.liftM_rpow E G C x) := by
        intro l
        have h1 := liftM_posBlock E G C x
          ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩
        have h2 := analyticValsV_block E G C x (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
          (Fin.cast har.symm l)
        have h3 := LimitStage.valArgV_eval_inr E G C j w p hmem ar op args hsome x
          (Fin.cast har.symm l)
        have hcc : (fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C x))
            (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) =
            (args l).eval (RpowElim.liftM_rpow E G C x) := by
          have hbeta : (fun l' : Fin ar => (args l').eval
              (RpowElim.liftM_rpow E G C x))
              (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l)) =
              (args (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l))).eval
              (RpowElim.liftM_rpow E G C x) := rfl
          rw [hbeta, hcancel l]
        have h3c : ((valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
            (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
            ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
          rw [h3]
          exact hcc
        exact h1.trans h2 |>.trans h3c
      have hfin : op.value (fun l => (liftM_full2 E G C x)
          (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        congr 1
        funext l
        exact hblocks l
      rw [hVV, hslot, hfin, sub_self]
      rfl

/-- Branch equations vanish at lifts on the base. -/
private theorem eqBranch_tied (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    eqBranch E G C (liftM_full2 E G C x) = 0 := by
  funext b
  set c : BranchCoords E G C :=
    (Fintype.equivFin (BranchCoords E G C)).symm b with hc
  have hxj : (fun i : Fin (E.call c.1.1).argumentCount =>
      (liftM_full2 E G C x) (Fin.castAdd (addC_full2 E G C)
        (Fin.castAdd extra (((E.call c.1.1).slot) i)))) =
      oldArgs E c.1 x := by
    funext i
    show (liftM_full2 E G C x) _ = (oldArgs E c.1 x) i
    rw [liftM_full2_first]
    simp only [oldArgs, Blueprint.PrimitiveCall.arguments,
      Blueprint.OpenSystem.original]
  have hyj : (fun m : Fin (cornerRewriting E G C c.1).extra =>
      (liftM_full2 E G C x)
        (posBranch E G C (branchPos E G C ⟨c.1, m⟩))) =
      (cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x) := by
    funext m
    rw [liftM_posBranch]
    exact branchTuple_pos E G C c.1 m x
  have happ : Fin.append
      (fun i : Fin (E.call c.1.1).argumentCount =>
        (liftM_full2 E G C x) (Fin.castAdd (addC_full2 E G C)
          (Fin.castAdd extra (((E.call c.1.1).slot) i))))
      (fun m : Fin (cornerRewriting E G C c.1).extra =>
        (liftM_full2 E G C x)
          (posBranch E G C (branchPos E G C ⟨c.1, m⟩))) =
      Fin.append (oldArgs E c.1 x)
        ((cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x)) := by
    rw [hxj, hyj]
  have htied := (cornerRewriting E G C c.1).graph.tied
    (oldArgs E c.1 x) (hM.1 c.1)
  have hzero : (cornerRewriting E G C c.1).graph.equation
      (Fin.append (oldArgs E c.1 x)
        ((cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x))) = 0 :=
    htied.2
  have hred : eqBranch E G C (liftM_full2 E G C x) b =
      (cornerRewriting E G C c.1).graph.equation
        (Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            (liftM_full2 E G C x) (Fin.castAdd (addC_full2 E G C)
              (Fin.castAdd extra (((E.call c.1.1).slot) i))))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            (liftM_full2 E G C x)
              (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))) c.2 := rfl
  rw [hred, happ]
  have hcoord : (cornerRewriting E G C c.1).graph.equation
      (Fin.append (oldArgs E c.1 x)
        ((cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x))) c.2 = 0 := by
    rw [hzero]
    rfl
  exact hcoord

/-- Root equations vanish at lifts on the base. -/
private theorem eqRoot_tied (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    eqRoot E G C (liftM_full2 E G C x) = 0 := by
  funext k
  have hu : (liftM_full2 E G C x) (posRoot E G C k) =
      RpowElim.rootVals E G C x k :=
    liftM_posRoot E G C x k
  have ht : (Fin.append
      (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
        (Fin.castAdd (addC_full2 E G C) i))
      (fun b : Fin (branchAdded E G C) => (liftM_full2 E G C x)
        (posBranch E G C b)))
      (RpowElim.rootBase E G C k) =
      Fin.append x (branchTuple E G C x) (RpowElim.rootBase E G C k) := by
    obtain ⟨t, htk⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
        finSumFinEquiv t = RpowElim.rootBase E G C k :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    cases t with
    | inl i =>
        have hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i := by
          rw [← htk]
          exact finSumFinEquiv_apply_left _
        rw [hk, Fin.append_left, Fin.append_left]
        simp only [liftM_full2_first]
    | inr b =>
        have hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b := by
          rw [← htk]
          exact finSumFinEquiv_apply_right _
        rw [hk, Fin.append_right, Fin.append_right]
        simp only [liftM_posBranch]
  have hpos : 0 < Fin.append x (branchTuple E G C x)
      (RpowElim.rootBase E G C k) :=
    RpowElim.rootPositive_rpow E G C x hM k
  have hB : 1 ≤ RpowElim.rootB E G C k := RpowElim.rootB_pos E G C k
  have hpow : (RpowElim.rootVals E G C x k) ^ (RpowElim.rootB E G C k) =
      Fin.append x (branchTuple E G C x) (RpowElim.rootBase E G C k) := by
    simp only [RpowElim.rootVals]
    have hBne : (RpowElim.rootB E G C k : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : RpowElim.rootB E G C k ≠ 0)
    have h1 : ((1 : ℝ) / RpowElim.rootB E G C k) *
        (RpowElim.rootB E G C k : ℝ) = 1 :=
      div_mul_cancel₀ 1 hBne
    calc (Real.rpow _ ((1 : ℝ) / RpowElim.rootB E G C k)) ^
          RpowElim.rootB E G C k
        = Real.rpow (Real.rpow _ ((1 : ℝ) / _))
          (RpowElim.rootB E G C k : ℝ) := (Real.rpow_natCast _ _).symm
      _ = Real.rpow _ (((1 : ℝ) / _) * _) :=
        (Real.rpow_mul (le_of_lt hpos) _ _).symm
      _ = Real.rpow _ 1 := by rw [h1]
      _ = _ := Real.rpow_one _
  have hred : eqRoot E G C (liftM_full2 E G C x) k =
      (liftM_full2 E G C x) (posRoot E G C k) ^
        RpowElim.rootB E G C k -
      (Fin.append
        (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
          (Fin.castAdd (addC_full2 E G C) i))
        (fun b : Fin (branchAdded E G C) => (liftM_full2 E G C x)
          (posBranch E G C b)))
        (RpowElim.rootBase E G C k) := rfl
  rw [hred, hu, ht, hpow, sub_self]
  rfl

/-- Block equations vanish at lifts on the base. -/
private theorem eqBlock_tied (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    eqBlock E G C (liftM_full2 E G C x) = 0 := by
  funext b
  obtain ⟨s, hb⟩ := (Fintype.equivFin
    (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have heq : (Fintype.equivFin
      (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b = s := by
    rw [← hb, Equiv.symm_apply_apply]
  have hval : eqBlock E G C (liftM_full2 E G C x) b =
      (liftM_full2 E G C x) (posBlock E G C s) - blockEval E G C s
        (liftM_full2 E G C x) := by
    simp only [eqBlock, heq]
  rw [hval]
  have hold : (fun i : Fin (a + n + extra) => (liftM_full2 E G C x)
      (Fin.castAdd (addC_full2 E G C) i)) = x :=
    funext (liftM_full2_first E G C x)
  have hBE : blockEval E G C s (liftM_full2 E G C x) =
      ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x)) := by
    simp only [blockEval, hold]
  have hPB : (liftM_full2 E G C x) (posBlock E G C s) =
      ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x)) := by
    have h1 := liftM_posBlock E G C x s
    have h2 := analyticValsV_block E G C x s.1 s.2
    rw [h1]
    exact h2
  rw [hPB, hBE, sub_self]
  rfl

/-- Combined equations vanish at lifts on the base. -/
private theorem graphEquation_tied (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    graphEquation E G C (liftM_full2 E G C x) = 0 := by
  have h1 := eqBranch_tied E G C x hM
  have h2 := eqRoot_tied E G C x hM
  have h3 := eqBlock_tied E G C x hM
  have h4 := eqVal_tied E G C x hM
  simp only [graphEquation, h1, h2, h3, h4, append_zero_eq]

/-- Old-part coordinates of a split tuple. -/
private theorem split_old (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C)) (i : Fin (a + n + extra)) :
    (Fin.append x y) (Fin.castAdd (addC_full2 E G C) i) = x i :=
  Fin.append_left _ _ _

/-- Branch coordinates of a split tuple. -/
private theorem split_branch (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C)) (b : Fin (branchAdded E G C)) :
    (Fin.append x y) (posBranch E G C b) =
      y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) := by
  simp only [posBranch, Fin.append_right]

/-- Root coordinates of a split tuple. -/
private theorem split_root (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C)) (k : Fin (RpowElim.rd E G C)) :
    (Fin.append x y) (posRoot E G C k) = y (rootPosFull2 E G C k) := by
  simp only [posRoot, Fin.append_right]

/-- Equation zeros split into the four blocks. -/
private theorem zero_branch (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : graphEquation E G C (Fin.append x y) = 0) :
    eqBranch E G C (Fin.append x y) = 0 := by
  funext b
  have h := congrFun hzero
    (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)
  simp only [graphEquation, Fin.append_left, Pi.zero_apply] at h
  exact h

/-- Root equation zeros. -/
private theorem zero_root (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : graphEquation E G C (Fin.append x y) = 0) :
    eqRoot E G C (Fin.append x y) = 0 := by
  funext k
  have h := congrFun hzero (Fin.natAdd (branchAdded E G C)
    (Fin.castAdd (atotV E G C + vtot E G C) k))
  simp only [graphEquation, Pi.zero_apply] at h
  rw [Fin.append_right, Fin.append_left] at h
  exact h

/-- Block equation zeros. -/
private theorem zero_block (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : graphEquation E G C (Fin.append x y) = 0) :
    eqBlock E G C (Fin.append x y) = 0 := by
  funext b
  have h := congrFun hzero (Fin.natAdd (branchAdded E G C)
    (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))
  simp only [graphEquation, Pi.zero_apply] at h
  rw [Fin.append_right, Fin.append_right, Fin.append_left] at h
  exact h

/-- Value equation zeros. -/
private theorem zero_val (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : graphEquation E G C (Fin.append x y) = 0) :
    eqVal E G C (Fin.append x y) = 0 := by
  funext b
  have h := congrFun hzero (Fin.natAdd (branchAdded E G C)
    (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) b)))
  simp only [graphEquation, Pi.zero_apply] at h
  rw [Fin.append_right, Fin.append_right, Fin.append_right] at h
  exact h

/-- Old arguments read from a split tuple agree with `oldArgs`. -/
private theorem split_oldArgs (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C)) (j : UsedOld E) :
    (fun i : Fin (E.call j.1).argumentCount =>
      (Fin.append x y) (Fin.castAdd (addC_full2 E G C)
        (Fin.castAdd extra (((E.call j.1).slot) i)))) =
      oldArgs E j x := by
  funext i
  show (Fin.append x y) _ = (oldArgs E j x) i
  simp only [Fin.append_left, oldArgs, Blueprint.PrimitiveCall.arguments,
    Blueprint.OpenSystem.original]

/-- Branch blocks of a zero are the corner branches. -/
theorem uniq_branch (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) (y : Blueprint.Space (addC_full2 E G C))
    (hy : Fin.append x y ∈ graphAmbient E G C)
    (hB : eqBranch E G C (Fin.append x y) = 0) (j : UsedOld E) :
    (fun m : Fin (cornerRewriting E G C j).extra =>
      (Fin.append x y) (posBranch E G C (branchPos E G C ⟨j, m⟩))) =
      (cornerRewriting E G C j).graph.branch (oldArgs E j x) := by
  have hxj := split_oldArgs E G C x y j
  have hAmb : ∀ c : BranchCoords E G C,
      Fin.append
        (fun i : Fin (E.call c.1.1).argumentCount =>
          (Fin.append x y) (Fin.castAdd (addC_full2 E G C)
            (Fin.castAdd extra (((E.call c.1.1).slot) i))))
        (fun m : Fin (cornerRewriting E G C c.1).extra =>
          (Fin.append x y) (posBranch E G C (branchPos E G C ⟨c.1, m⟩))) ∈
        (cornerRewriting E G C c.1).graph.ambient := by
    intro c
    simp only [graphAmbient, ambientBranch, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage] at hy
    exact hy.1 c
  by_cases hempty : IsEmpty (Fin (cornerRewriting E G C j).extra)
  · funext m
    exact (hempty.false m).elim
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨m₀⟩ := hempty
    have hamb : Fin.append (oldArgs E j x)
        ((cornerRewriting E G C j).graph.branch (oldArgs E j x)) ∈
        (cornerRewriting E G C j).graph.ambient :=
      ((cornerRewriting E G C j).graph.tied _ (hM.1 j)).1
    have hmem : Fin.append
        (fun i : Fin (E.call j.1).argumentCount =>
          (Fin.append x y) (Fin.castAdd (addC_full2 E G C)
            (Fin.castAdd extra (((E.call j.1).slot) i))))
        (fun m : Fin (cornerRewriting E G C j).extra =>
          (Fin.append x y) (posBranch E G C (branchPos E G C ⟨j, m⟩))) ∈
        (cornerRewriting E G C j).graph.ambient := hAmb ⟨j, m₀⟩
    rw [hxj] at hmem
    have hzeroj : (cornerRewriting E G C j).graph.equation
        (Fin.append (oldArgs E j x)
          (fun m : Fin (cornerRewriting E G C j).extra =>
            (Fin.append x y) (posBranch E G C (branchPos E G C ⟨j, m⟩)))) = 0 := by
      funext mm
      have hb : eqBranch E G C (Fin.append x y)
          ((Fintype.equivFin (BranchCoords E G C)) ⟨j, mm⟩) = 0 :=
        congrFun hB _
      have e1 : eqBranch E G C (Fin.append x y)
          ((Fintype.equivFin (BranchCoords E G C)) ⟨j, mm⟩) =
          (cornerRewriting E G C j).graph.equation
            (Fin.append
              (fun i : Fin (E.call j.1).argumentCount =>
                (Fin.append x y) (Fin.castAdd (addC_full2 E G C)
                  (Fin.castAdd extra (((E.call j.1).slot) i))))
              (fun m : Fin (cornerRewriting E G C j).extra =>
                (Fin.append x y)
                  (posBranch E G C (branchPos E G C ⟨j, m⟩)))) mm := by
        have hc : (Fintype.equivFin (BranchCoords E G C)).symm
            ((Fintype.equivFin (BranchCoords E G C)) ⟨j, mm⟩) = ⟨j, mm⟩ :=
          Equiv.symm_apply_apply _ _
        unfold eqBranch
        rw [hc]
      rw [e1, hxj] at hb
      exact hb
    have huniq := (cornerRewriting E G C j).graph.unique
      (oldArgs E j x) (hM.1 j) _ hmem hzeroj
    exact huniq

/-- Branch tail of a zero equals the branch tuple. -/
theorem uniq_takeB (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) (y : Blueprint.Space (addC_full2 E G C))
    (hy : Fin.append x y ∈ graphAmbient E G C)
    (hB : eqBranch E G C (Fin.append x y) = 0) :
    (fun b : Fin (branchAdded E G C) => y (Fin.castAdd _ b)) =
      branchTuple E G C x := by
  funext b
  set c : BranchCoords E G C :=
    (Fintype.equivFin (BranchCoords E G C)).symm b with hc
  have hpos : branchPos E G C c = b := by
    simp only [branchPos, Equiv.toEmbedding_apply, hc, Equiv.apply_symm_apply]
  have hj := uniq_branch E G C x hM y hy hB c.1
  have hm : (Fin.append x y) (posBranch E G C (branchPos E G C ⟨c.1, c.2⟩)) =
      (cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x) c.2 :=
    congrFun hj c.2
  have hleft : y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) =
      (Fin.append x y) (posBranch E G C (branchPos E G C ⟨c.1, c.2⟩)) := by
    have harg : (⟨c.1, c.2⟩ : BranchCoords E G C) = c := rfl
    rw [harg]
    have hpb : posBranch E G C (branchPos E G C c) =
        Fin.natAdd (a + n + extra)
          (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) := by
      rw [hpos]
      rfl
    rw [hpb, Fin.append_right]
  rw [hleft, hm]
  have hbt : branchTuple E G C x b =
      (cornerRewriting E G C c.1).graph.branch (oldArgs E c.1 x) c.2 := by
    have harg : (⟨c.1, c.2⟩ : BranchCoords E G C) = c := rfl
    have := branchTuple_pos E G C c.1 c.2 x
    rw [← harg] at this
    have hbp : branchPos E G C ⟨c.1, c.2⟩ = b := by
      rw [harg]; exact hpos
    rw [hbp] at this
    exact this
  exact hbt.symm ▸ rfl

/-- Root tail of a zero equals the root values. -/
theorem uniq_takeR (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hy : Fin.append x y ∈ graphAmbient E G C)
    (hR : eqRoot E G C (Fin.append x y) = 0)
    (hB : (fun b : Fin (branchAdded E G C) =>
      y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
      branchTuple E G C x) :
    (fun k : Fin (RpowElim.rd E G C) =>
      y (Fin.natAdd (branchAdded E G C) (Fin.castAdd (atotV E G C + vtot E G C) k))) =
      RpowElim.rootVals E G C x := by
  simp only [graphAmbient, ambientRootPos, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_setOf_eq] at hy
  obtain ⟨hposU, hposT⟩ := hy.2.2.2
  funext k
  have hu_pos : 0 < y (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k)) := by
    have h1 := hposU k
    have h2 : (Fin.append x y) (posRoot E G C k) =
        y (Fin.natAdd (branchAdded E G C)
          (Fin.castAdd (atotV E G C + vtot E G C) k)) := by
      simp only [posRoot, rootPosFull2_apply, Fin.append_right]
    rw [← h2]
    exact h1
  have hBR : (fun b : Fin (branchAdded E G C) =>
      (Fin.append x y) (posBranch E G C b)) =
      branchTuple E G C x := by
    funext b
    rw [split_branch]
    exact congrFun hB b
  have ht_eq : (Fin.append
      (fun i : Fin (a + n + extra) => (Fin.append x y)
        (Fin.castAdd (addC_full2 E G C) i))
      (fun b : Fin (branchAdded E G C) => (Fin.append x y)
        (posBranch E G C b)))
      (RpowElim.rootBase E G C k) =
      Fin.append x (branchTuple E G C x) (RpowElim.rootBase E G C k) := by
    obtain ⟨t, htk⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
        finSumFinEquiv t = RpowElim.rootBase E G C k :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    cases t with
    | inl i =>
        have hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i := by
          rw [← htk]
          exact finSumFinEquiv_apply_left _
        have hL : (Fin.append
            (fun i : Fin (a + n + extra) => (Fin.append x y)
              (Fin.castAdd (addC_full2 E G C) i))
            (fun b : Fin (branchAdded E G C) => (Fin.append x y)
              (posBranch E G C b)))
            (Fin.castAdd (branchAdded E G C) i) =
            (Fin.append x y) (Fin.castAdd (addC_full2 E G C) i) :=
          Fin.append_left _ _ _
        have hRr : Fin.append x (branchTuple E G C x)
            (Fin.castAdd (branchAdded E G C) i) = x i :=
          Fin.append_left _ _ _
        rw [hk, hL, hRr]
        exact split_old E G C x y i
    | inr b =>
        have hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b := by
          rw [← htk]
          exact finSumFinEquiv_apply_right _
        rw [hk, Fin.append_right, Fin.append_right]
        exact congrFun hBR b
  have ht_pos : 0 < Fin.append x (branchTuple E G C x)
      (RpowElim.rootBase E G C k) := by
    rw [← ht_eq]
    exact hposT k
  have hpow : (y (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k))) ^
      (RpowElim.rootB E G C k) =
      Fin.append x (branchTuple E G C x) (RpowElim.rootBase E G C k) := by
    have hk0 := congrFun hR k
    have e1 : eqRoot E G C (Fin.append x y) k =
        ((Fin.append x y) (posRoot E G C k)) ^
          (RpowElim.rootB E G C k) -
        (Fin.append
          (fun i : Fin (a + n + extra) => (Fin.append x y)
            (Fin.castAdd (addC_full2 E G C) i))
          (fun b : Fin (branchAdded E G C) => (Fin.append x y)
            (posBranch E G C b)))
          (RpowElim.rootBase E G C k) := rfl
    rw [e1] at hk0
    have hkk : ((Fin.append x y) (posRoot E G C k)) =
        y (Fin.natAdd (branchAdded E G C)
          (Fin.castAdd (atotV E G C + vtot E G C) k)) := by
      simp only [posRoot, rootPosFull2_apply, Fin.append_right]
    rw [hkk, ht_eq] at hk0
    have := sub_eq_zero.mp hk0
    exact this
  have hBp : 1 ≤ RpowElim.rootB E G C k := RpowElim.rootB_pos E G C k
  have hBne : (RpowElim.rootB E G C k : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : RpowElim.rootB E G C k ≠ 0)
  have hu_nn : 0 ≤ y (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k)) := le_of_lt hu_pos
  have hv_pos : 0 < RpowElim.rootVals E G C x k := by
    have hrv : RpowElim.rootVals E G C x k =
        Real.rpow (Fin.append x (branchTuple E G C x)
          (RpowElim.rootBase E G C k))
          ((1 : ℝ) / RpowElim.rootB E G C k) := rfl
    rw [hrv]
    exact Real.rpow_pos_of_pos ht_pos _
  have hrv_pow : (RpowElim.rootVals E G C x k) ^
      (RpowElim.rootB E G C k) =
      Fin.append x (branchTuple E G C x)
        (RpowElim.rootBase E G C k) := by
    have hrv : RpowElim.rootVals E G C x k =
        Real.rpow (Fin.append x (branchTuple E G C x)
          (RpowElim.rootBase E G C k))
          ((1 : ℝ) / RpowElim.rootB E G C k) := rfl
    rw [hrv]
    have h1 : ((1 : ℝ) / RpowElim.rootB E G C k) *
        (RpowElim.rootB E G C k : ℝ) = 1 :=
      div_mul_cancel₀ 1 hBne
    calc (Real.rpow _ ((1 : ℝ) / _)) ^
          RpowElim.rootB E G C k
        = Real.rpow (Real.rpow _ ((1 : ℝ) / _))
          (RpowElim.rootB E G C k : ℝ) := (Real.rpow_natCast _ _).symm
      _ = Real.rpow _ (((1 : ℝ) / _) * _) :=
        (Real.rpow_mul (le_of_lt ht_pos) _ _).symm
      _ = Real.rpow _ 1 := by rw [h1]
      _ = _ := Real.rpow_one _
  have hBeq : (y (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k))) ^
      (RpowElim.rootB E G C k) =
      (RpowElim.rootVals E G C x k) ^ (RpowElim.rootB E G C k) :=
    hpow.trans hrv_pow.symm
  exact (pow_left_inj₀ hu_nn (le_of_lt hv_pos)
    (by omega : RpowElim.rootB E G C k ≠ 0)).mp hBeq

/-- Block tail of a zero equals the analytic-argument values. -/
private theorem uniq_takeBl (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : graphEquation E G C (Fin.append x y) = 0) :
    (fun b : Fin (atotV E G C) => y (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))) =
      analyticValsV E G C x := by
  have hBl0 := zero_block E G C x y hzero
  funext b
  obtain ⟨s, hb⟩ := (Fintype.equivFin
    (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have heq : (Fintype.equivFin
      (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b = s := by
    rw [← hb, Equiv.symm_apply_apply]
  have hz0 := congrFun hBl0 b
  have e1 : eqBlock E G C (Fin.append x y) b =
      (Fin.append x y) (posBlock E G C s) -
        blockEval E G C s (Fin.append x y) := by
    simp only [eqBlock, heq]
  rw [e1] at hz0
  have hocc : occBlockV E G C s.1 s.2 = b := by
    rw [occBlockV_apply]
    have heta : (⟨s.1, s.2⟩ :
        Σ v : ValIdx E G C, Fin (arityV E G C v)) = s := rfl
    rw [heta]
    exact hb
  have hPB : (Fin.append x y) (posBlock E G C s) =
      y (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))) := by
    have hpos : posBlock E G C s =
        Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C)
            (Fin.castAdd (vtot E G C) (occBlockV E G C s.1 s.2)))) := rfl
    rw [hpos, Fin.append_right, hocc]
  have hold : (fun i : Fin (a + n + extra) => (Fin.append x y)
      (Fin.castAdd (addC_full2 E G C) i)) = x :=
    funext (split_old E G C x y)
  have hBE : blockEval E G C s (Fin.append x y) =
      ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x)) := by
    simp only [blockEval, hold]
  have hAV : analyticValsV E G C x b =
      ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x)) := by
    rw [← hocc]
    exact analyticValsV_block E G C x s.1 s.2
  have hyb : y (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))) =
      blockEval E G C s (Fin.append x y) := by
    have hsub := sub_eq_zero.mp hz0
    rw [hPB] at hsub
    exact hsub
  rw [hyb, hBE, ← hAV]

/-- Value coordinate of a zero equals the lifted value, from block agreement
at its argument slots. Per-value core shared by the compiler uniqueness
and the limit-analytic variant. -/
theorem uniq_valAt (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C)) (v : ValIdx E G C)
    (hz0 : eqValAt E G C v (Fin.append x y) = 0)
    (hblocksAt : ∀ l : Fin (arityV E G C v),
      (Fin.append x y) (posBlock E G C ⟨v, l⟩) =
        analyticValsV E G C x (occBlockV E G C v l)) :
    (Fin.append x y) (posVal E G C v) =
      valVals E G C x (valSlot E G C v) := by
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have hred : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
          (Fin.append x y) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
          op.value (fun l => (Fin.append x y)
            (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) := by
        have e1 : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
            ((Fin.append x y) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
              match h : valDataEq E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => (Fin.append x y) (posBlock E G C
                    ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hred] at hz0
      have hslot : valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hvs := valVals_slot_eq E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have hcancel : ∀ l : Fin ar, (Fin.cast
          (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
          (Fin.cast har.symm l)) = l := by
        intro l
        apply Fin.ext
        rfl
      have hblocks : ∀ l : Fin ar, (Fin.append x y)
          (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
          (args l).eval (RpowElim.liftM_rpow E G C x) := by
        intro l
        have h1 : (Fin.append x y)
            (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast har.symm l⟩) =
            analyticValsV E G C x (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l)) :=
          hblocksAt (Fin.cast har.symm l)
        have h2 := analyticValsV_block E G C x (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
          (Fin.cast har.symm l)
        have h3 := LimitStage.valArgV_eval_inl E G C j w p hmem ar op args hsome x
          (Fin.cast har.symm l)
        have hcc : (fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C x))
            (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) =
            (args l).eval (RpowElim.liftM_rpow E G C x) := by
          have hbeta : (fun l' : Fin ar => (args l').eval
              (RpowElim.liftM_rpow E G C x))
              (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l)) =
              (args (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l))).eval
              (RpowElim.liftM_rpow E G C x) := rfl
          rw [hbeta, hcancel l]
        have h3c : ((valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
            (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
            ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
          rw [h3]
          exact hcc
        exact h1.trans h2 |>.trans h3c
      have hfin : op.value (fun l => (Fin.append x y)
          (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        congr 1
        funext l
        exact hblocks l
      have hposEq : (Fin.append x y)
          (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hsub := sub_eq_zero.mp hz0
        rw [hfin] at hsub
        exact hsub
      exact hposEq.trans hslot.symm
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have hred : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
          (Fin.append x y) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
          op.value (fun l => (Fin.append x y)
            (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) := by
        have e1 : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
            ((Fin.append x y) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
              match h : valDataMg E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => (Fin.append x y) (posBlock E G C
                    ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hred] at hz0
      have hslot : valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hvs := valVals_slot_eq_mg E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have hcancel : ∀ l : Fin ar, (Fin.cast
          (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
          (Fin.cast har.symm l)) = l := by
        intro l
        apply Fin.ext
        rfl
      have hblocks : ∀ l : Fin ar, (Fin.append x y)
          (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
          (args l).eval (RpowElim.liftM_rpow E G C x) := by
        intro l
        have h1 : (Fin.append x y)
            (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast har.symm l⟩) =
            analyticValsV E G C x (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l)) :=
          hblocksAt (Fin.cast har.symm l)
        have h2 := analyticValsV_block E G C x (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
          (Fin.cast har.symm l)
        have h3 := LimitStage.valArgV_eval_inr E G C j w p hmem ar op args hsome x
          (Fin.cast har.symm l)
        have hcc : (fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C x))
            (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) =
            (args l).eval (RpowElim.liftM_rpow E G C x) := by
          have hbeta : (fun l' : Fin ar => (args l').eval
              (RpowElim.liftM_rpow E G C x))
              (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l)) =
              (args (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l))).eval
              (RpowElim.liftM_rpow E G C x) := rfl
          rw [hbeta, hcancel l]
        have h3c : ((valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
            (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
            ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
          rw [h3]
          exact hcc
        exact h1.trans h2 |>.trans h3c
      have hfin : op.value (fun l => (Fin.append x y)
          (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        congr 1
        funext l
        exact hblocks l
      have hposEq : (Fin.append x y)
          (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hsub := sub_eq_zero.mp hz0
        rw [hfin] at hsub
        exact hsub
      exact hposEq.trans hslot.symm

/-- Value tail of a zero equals the analytic-operation values. -/
theorem uniq_takeV (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hV0 : eqVal E G C (Fin.append x y) = 0)
    (hBl : (fun b : Fin (atotV E G C) => y (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))) =
      analyticValsV E G C x) :
    (fun t : Fin (vtot E G C) => y (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))) =
      valVals E G C x := by
  funext t
  obtain ⟨v, rfl⟩ := (Fintype.equivFin (ValIdx E G C)).surjective t
  have hval : eqVal E G C (Fin.append x y)
      ((Fintype.equivFin (ValIdx E G C)) v) =
      eqValAt E G C v (Fin.append x y) := by
    have heq : (Fintype.equivFin (ValIdx E G C)).symm
        ((Fintype.equivFin (ValIdx E G C)) v) = v :=
      Equiv.symm_apply_apply _ _
    simp only [eqVal, heq]
  have hz0 : eqValAt E G C v (Fin.append x y) = 0 := by
    rw [← hval]
    exact congrFun hV0 _
  have hvt : valSlot E G C v = (Fintype.equivFin (ValIdx E G C)) v := rfl
  have hzpos : (Fin.append x y) (posVal E G C v) =
      y (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C)
          (Fin.natAdd (atotV E G C) (valSlot E G C v)))) := by
    have hpos : posVal E G C v =
        Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C)
            (Fin.natAdd (atotV E G C) (valSlot E G C v)))) := by
      simp only [posVal, valPosV_apply]
    rw [hpos, Fin.append_right]
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have hred : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
          (Fin.append x y) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
          op.value (fun l => (Fin.append x y)
            (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast har.symm l⟩)) := by
        have e1 : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
            ((Fin.append x y) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
              match h : valDataEq E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => (Fin.append x y) (posBlock E G C
                    ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hred] at hz0
      have hslot : valVals E G C x (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hvs := valVals_slot_eq E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have hcancel : ∀ l : Fin ar, (Fin.cast
          (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
          (Fin.cast har.symm l)) = l := by
        intro l
        apply Fin.ext
        rfl
      have hblocks : ∀ l : Fin ar, (Fin.append x y)
          (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
          (args l).eval (RpowElim.liftM_rpow E G C x) := by
        intro l
        have h1 : (Fin.append x y)
            (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast har.symm l⟩) =
            analyticValsV E G C x (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l)) := by
          have hpos : posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast har.symm l⟩ =
              Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                  (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                    (Fin.cast har.symm l))))) := rfl
          rw [hpos, Fin.append_right]
          exact congrFun hBl _
        have h2 := analyticValsV_block E G C x (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
          (Fin.cast har.symm l)
        have h3 := LimitStage.valArgV_eval_inl E G C j w p hmem ar op args hsome x
          (Fin.cast har.symm l)
        have hcc : (fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C x))
            (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) =
            (args l).eval (RpowElim.liftM_rpow E G C x) := by
          have hbeta : (fun l' : Fin ar => (args l').eval
              (RpowElim.liftM_rpow E G C x))
              (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l)) =
              (args (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l))).eval
              (RpowElim.liftM_rpow E G C x) := rfl
          rw [hbeta, hcancel l]
        have h3c : ((valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
            (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
            ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
          rw [h3]
          exact hcc
        exact h1.trans h2 |>.trans h3c
      have hfin : op.value (fun l => (Fin.append x y)
          (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        congr 1
        funext l
        exact hblocks l
      have hpos2 : (Fin.append x y)
          (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          y (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C)
                ((Fintype.equivFin (ValIdx E G C))
                  (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))))) := by
        have hpos : posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) =
            Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C)
                (Fin.natAdd (atotV E G C)
                  ((Fintype.equivFin (ValIdx E G C))
                    (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))))) := by
          simp only [posVal, valPosV_apply, hvt]
        rw [hpos, Fin.append_right]
      have hzpos2 : y (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C)
            (Fin.natAdd (atotV E G C)
              ((Fintype.equivFin (ValIdx E G C))
                (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))))) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hsub := sub_eq_zero.mp hz0
        rw [hfin] at hsub
        rw [hpos2] at hsub
        exact hsub
      rw [hvt] at hslot
      rw [hzpos2, hslot]
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have hred : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
          (Fin.append x y) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
          op.value (fun l => (Fin.append x y)
            (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) := by
        have e1 : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
            ((Fin.append x y) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
              match h : valDataMg E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => (Fin.append x y) (posBlock E G C
                    ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hred] at hz0
      have hslot : valVals E G C x (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hvs := valVals_slot_eq_mg E G C x j w p hmem
        rw [hsome] at hvs
        simpa [Option_map_getD_some] using hvs
      have hcancel : ∀ l : Fin ar, (Fin.cast
          (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
          (Fin.cast har.symm l)) = l := by
        intro l
        apply Fin.ext
        rfl
      have hblocks : ∀ l : Fin ar, (Fin.append x y)
          (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) =
          (args l).eval (RpowElim.liftM_rpow E G C x) := by
        intro l
        have h1 : (Fin.append x y)
            (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast har.symm l⟩) =
            analyticValsV E G C x (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l)) := by
          have hpos : posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
              Fin.cast har.symm l⟩ =
              Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                  (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                    (Fin.cast har.symm l))))) := rfl
          rw [hpos, Fin.append_right]
          exact congrFun hBl _
        have h2 := analyticValsV_block E G C x (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
          (Fin.cast har.symm l)
        have h3 := LimitStage.valArgV_eval_inr E G C j w p hmem ar op args hsome x
          (Fin.cast har.symm l)
        have hcc : (fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C x))
            (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) =
            (args l).eval (RpowElim.liftM_rpow E G C x) := by
          have hbeta : (fun l' : Fin ar => (args l').eval
              (RpowElim.liftM_rpow E G C x))
              (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l)) =
              (args (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l))).eval
              (RpowElim.liftM_rpow E G C x) := rfl
          rw [hbeta, hcancel l]
        have h3c : ((valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
            (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
            ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
          rw [h3]
          exact hcc
        exact h1.trans h2 |>.trans h3c
      have hfin : op.value (fun l => (Fin.append x y)
          (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        congr 1
        funext l
        exact hblocks l
      have hpos2 : (Fin.append x y)
          (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          y (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C)
                ((Fintype.equivFin (ValIdx E G C))
                  (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))))) := by
        have hpos : posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) =
            Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C)
                (Fin.natAdd (atotV E G C)
                  ((Fintype.equivFin (ValIdx E G C))
                    (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))))) := by
          simp only [posVal, valPosV_apply, hvt]
        rw [hpos, Fin.append_right]
      have hzpos2 : y (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C)
            (Fin.natAdd (atotV E G C)
              ((Fintype.equivFin (ValIdx E G C))
                (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))))) =
          op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        have hsub := sub_eq_zero.mp hz0
        rw [hfin] at hsub
        rw [hpos2] at hsub
        exact hsub
      rw [hvt] at hslot
      rw [hzpos2, hslot]

/-- First-level splitting of a stage-2 adjoined tuple. -/
theorem split1 (y : Blueprint.Space (addC_full2 E G C)) :
    y = Fin.append (fun b : Fin (branchAdded E G C) =>
        y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b))
      (fun r : Fin (RpowElim.rd E G C + (atotV E G C + vtot E G C)) =>
        y (Fin.natAdd (branchAdded E G C) r)) := by
  funext l
  by_cases hl : l.val < branchAdded E G C
  · have hcast : Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C))
        ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
    rw [← hcast, Fin.append_left]
  · push Not at hl
    have hadd : addC_full2 E G C =
        branchAdded E G C + (RpowElim.rd E G C + (atotV E G C + vtot E G C)) :=
      rfl
    have hj : l.val - branchAdded E G C <
        RpowElim.rd E G C + (atotV E G C + vtot E G C) := by
      have hlt := l.isLt
      omega
    have hnat : Fin.natAdd (branchAdded E G C)
        ⟨l.val - branchAdded E G C, hj⟩ = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [← hnat, Fin.append_right]

/-- Second-level splitting (roots versus blocks and values). -/
theorem split2
    (w : Blueprint.Space (RpowElim.rd E G C + (atotV E G C + vtot E G C))) :
    w = Fin.append (fun k : Fin (RpowElim.rd E G C) =>
        w (Fin.castAdd (atotV E G C + vtot E G C) k))
      (fun s : Fin (atotV E G C + vtot E G C) =>
        w (Fin.natAdd (RpowElim.rd E G C) s)) := by
  funext l
  by_cases hl : l.val < RpowElim.rd E G C
  · have hcast : Fin.castAdd (atotV E G C + vtot E G C) ⟨l.val, hl⟩ = l :=
      Fin.ext (by simp [Fin.val_castAdd])
    rw [← hcast, Fin.append_left]
  · push Not at hl
    have hj : l.val - RpowElim.rd E G C < atotV E G C + vtot E G C := by
      have hlt := l.isLt
      omega
    have hnat : Fin.natAdd (RpowElim.rd E G C)
        ⟨l.val - RpowElim.rd E G C, hj⟩ = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [← hnat, Fin.append_right]

/-- Third-level splitting (blocks versus values). -/
theorem split3 (v : Blueprint.Space (atotV E G C + vtot E G C)) :
    v = Fin.append (fun b : Fin (atotV E G C) =>
        v (Fin.castAdd (vtot E G C) b))
      (fun t : Fin (vtot E G C) => v (Fin.natAdd (atotV E G C) t)) := by
  funext l
  by_cases hl : l.val < atotV E G C
  · have hcast : Fin.castAdd (vtot E G C) ⟨l.val, hl⟩ = l :=
      Fin.ext (by simp [Fin.val_castAdd])
    rw [← hcast, Fin.append_left]
  · push Not at hl
    have hj : l.val - atotV E G C < vtot E G C := by
      have hlt := l.isLt
      omega
    have hnat : Fin.natAdd (atotV E G C) ⟨l.val - atotV E G C, hj⟩ = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [← hnat, Fin.append_right]

/-- Zeros in the ambient are the graph branches. -/
private theorem graph_unique (x : Blueprint.Space (a + n + extra))
    (hx : x ∈ graphBase E G C) (y : Blueprint.Space (addC_full2 E G C))
    (hy : Fin.append x y ∈ graphAmbient E G C)
    (hzero : graphEquation E G C (Fin.append x y) = 0) :
    y = graphBranch E G C x := by
  have hM : JetReduction.BaseM E G C x := graphBase_mem E G C x hx
  have hB := uniq_takeB E G C x hM y hy (zero_branch E G C x y hzero)
  have hR := uniq_takeR E G C x y hy (zero_root E G C x y hzero) hB
  have hBl := uniq_takeBl E G C x y hzero
  have hV := uniq_takeV E G C x y (zero_val E G C x y hzero) hBl
  have hRw : (fun r : Fin (RpowElim.rd E G C + (atotV E G C + vtot E G C)) =>
      y (Fin.natAdd (branchAdded E G C) r)) =
      Fin.append (RpowElim.rootVals E G C x)
        (Fin.append (analyticValsV E G C x) (valVals E G C x)) := by
    have h2 := split2 E G C (fun r => y (Fin.natAdd (branchAdded E G C) r))
    have hR' : (fun k : Fin (RpowElim.rd E G C) =>
        y (Fin.natAdd (branchAdded E G C)
          (Fin.castAdd (atotV E G C + vtot E G C) k))) =
        RpowElim.rootVals E G C x := hR
    have hBlV : (fun s : Fin (atotV E G C + vtot E G C) =>
        y (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C) s))) =
        Fin.append (analyticValsV E G C x) (valVals E G C x) := by
      have h3 := split3 E G C (fun s => y (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) s)))
      have hBl' : (fun b : Fin (atotV E G C) =>
          y (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))) =
          analyticValsV E G C x := hBl
      have hV' : (fun t : Fin (vtot E G C) =>
          y (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))) =
          valVals E G C x := hV
      rw [hBl', hV'] at h3
      exact h3
    rw [hR', hBlV] at h2
    exact h2
  have h1 := split1 E G C y
  rw [hB, hRw] at h1
  have hG : graphBranch E G C x =
      Fin.append (branchTuple E G C x)
        (Fin.append (RpowElim.rootVals E G C x)
          (Fin.append (analyticValsV E G C x) (valVals E G C x))) := rfl
  rw [hG]
  exact h1

/-- Projection to the branch block. -/
noncomputable def takeBCLM : Blueprint.Space (addC_full2 E G C) →L[ℝ]
    Blueprint.Space (branchAdded E G C) :=
  ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj
    (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)

/-- Projection to the root block. -/
noncomputable def takeRCLM : Blueprint.Space (addC_full2 E G C) →L[ℝ]
    Blueprint.Space (RpowElim.rd E G C) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj
    (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k))

/-- Projection to the analytic-argument block. -/
noncomputable def takeBlCLM : Blueprint.Space (addC_full2 E G C) →L[ℝ]
    Blueprint.Space (atotV E G C) :=
  ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj
    (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))

/-- Projection to the value block. -/
noncomputable def takeVCLM : Blueprint.Space (addC_full2 E G C) →L[ℝ]
    Blueprint.Space (vtot E G C) :=
  ContinuousLinearMap.pi fun t => ContinuousLinearMap.proj
    (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))

/-- Block-coordinate reindexing as a continuous linear map (pinned types). -/
noncomputable def blocksPi (ar : ℕ) (occ : Fin ar → Fin (addC_full2 E G C)) :
    Blueprint.Space (addC_full2 E G C) →L[ℝ] (Fin ar → ℝ) :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (occ l)

/-- Value-coordinate projection (pinned types). -/
noncomputable def valProj (v : ValIdx E G C) :
    Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fin.natAdd (branchAdded E G C)
    (Fin.natAdd (RpowElim.rd E G C)
      (Fin.natAdd (atotV E G C) (valSlot E G C v))))

private theorem takeBCLM_apply (y : Blueprint.Space (addC_full2 E G C))
    (b : Fin (branchAdded E G C)) :
    takeBCLM E G C y b =
      y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) :=
  rfl

private theorem takeRCLM_apply (y : Blueprint.Space (addC_full2 E G C))
    (k : Fin (RpowElim.rd E G C)) :
    takeRCLM E G C y k =
      y (Fin.natAdd (branchAdded E G C)
        (Fin.castAdd (atotV E G C + vtot E G C) k)) :=
  rfl

private theorem takeBlCLM_apply (y : Blueprint.Space (addC_full2 E G C))
    (b : Fin (atotV E G C)) :
    takeBlCLM E G C y b =
      y (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))) :=
  rfl

private theorem takeVCLM_apply (y : Blueprint.Space (addC_full2 E G C))
    (t : Fin (vtot E G C)) :
    takeVCLM E G C y t =
      y (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t))) :=
  rfl

/-- Root scaling factors are positive on the base. -/
private theorem rootScale_pos (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) (k : Fin (RpowElim.rd E G C)) :
    0 < (RpowElim.rootB E G C k) •
      ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1)) := by
  have ht : 0 < Fin.append x (branchTuple E G C x)
      (RpowElim.rootBase E G C k) :=
    RpowElim.rootPositive_rpow E G C x hM k
  have hu : 0 < RpowElim.rootVals E G C x k := by
    have hrv : RpowElim.rootVals E G C x k =
        Real.rpow (Fin.append x (branchTuple E G C x)
          (RpowElim.rootBase E G C k))
          ((1 : ℝ) / RpowElim.rootB E G C k) := rfl
    rw [hrv]
    exact Real.rpow_pos_of_pos ht _
  have hB : 1 ≤ RpowElim.rootB E G C k := RpowElim.rootB_pos E G C k
  have hB0 : 0 < RpowElim.rootB E G C k := by omega
  rw [nsmul_eq_mul]
  apply mul_pos _ (pow_pos hu _)
  exact_mod_cast hB0

/-- Corner equations as analytic maps at the tied point. -/
private theorem cornerOuter_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) (j : UsedOld E) :
    HasFDerivAt
      ((cornerRewriting E G C j).graph.equation ∘
        (fun yj : Blueprint.Space (cornerRewriting E G C j).extra =>
          Fin.append (oldArgs E j x) yj))
      (cornerDeriv E G C j x)
      ((cornerRewriting E G C j).graph.branch (oldArgs E j x)) := by
  have hinner : AnalyticAt ℝ
      (fun yj : Blueprint.Space (cornerRewriting E G C j).extra =>
        Fin.append (oldArgs E j x) yj)
      ((cornerRewriting E G C j).graph.branch (oldArgs E j x)) :=
    Hilbert16.GeneratorJets.ProductGraph.analyticAt_append_left_const _ _
  have houter : AnalyticAt ℝ (cornerRewriting E G C j).graph.equation
      (Fin.append (oldArgs E j x)
        ((cornerRewriting E G C j).graph.branch (oldArgs E j x))) :=
    (cornerRewriting E G C j).graph.equation_analytic _
      ((cornerRewriting E G C j).graph.tied _ (hM.1 j)).1
  exact (houter.comp hinner).differentiableAt.hasFDerivAt

/-- Takes of the graph branch recover the branch tuple. -/
private theorem takeB_branch (x : Blueprint.Space (a + n + extra)) :
    takeBCLM E G C (graphBranch E G C x) = branchTuple E G C x := by
  funext b
  show (graphBranch E G C x)
    (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) =
    branchTuple E G C x b
  simp only [graphBranch, Fin.append_left]

/-- Restricted takes of the graph branch recover corner branches. -/
private theorem restrict_takeB_branch (x : Blueprint.Space (a + n + extra))
    (j : UsedOld E) :
    (restrictBlock E G C j) (takeBCLM E G C (graphBranch E G C x)) =
      (cornerRewriting E G C j).graph.branch (oldArgs E j x) := by
  funext m
  show takeBCLM E G C (graphBranch E G C x)
    (branchPos E G C ⟨j, m⟩) = _
  rw [takeB_branch]
  exact branchTuple_pos E G C j m x

/-- Branch-row derivatives through one corner. -/
private theorem branchRow_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) (b : Fin (branchAdded E G C)) :
    let c := (Fintype.equivFin (BranchCoords E G C)).symm b
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
        graphEquation E G C (Fin.append x y)
          (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b))
      (((ContinuousLinearMap.proj c.2 :
        Blueprint.Space (cornerRewriting E G C c.1).extra →L[ℝ] ℝ) ∘L
        (cornerDeriv E G C c.1 x) ∘L (restrictBlock E G C c.1) ∘L
        takeBCLM E G C))
      (graphBranch E G C x) := by
  intro c
  have hfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
      graphEquation E G C (Fin.append x y)
        (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
      (fun y => eqBranch E G C (Fin.append x y) b) :=
    funext fun y => Fin.append_left _ _ _
  rw [hfun]
  have h2 : (fun y : Blueprint.Space (addC_full2 E G C) =>
      eqBranch E G C (Fin.append x y) b) =
      (fun y => branchEqOf E G C x (takeBCLM E G C y) b) := by
    funext y
    have hcon := congrFun (eqBranch_two_part E G C (Fin.append x y)) b
    have e1 : (fun i : Fin (a + n + extra) => (Fin.append x y)
        (Fin.castAdd (addC_full2 E G C) i)) = x :=
      funext (split_old E G C x y)
    have e2 : (fun b' : Fin (branchAdded E G C) => (Fin.append x y)
        (posBranch E G C b')) = takeBCLM E G C y := by
      funext b'
      rw [split_branch]
      rfl
    rw [e1, e2] at hcon
    exact hcon
  rw [h2]
  have h3 : (fun y : Blueprint.Space (addC_full2 E G C) =>
      branchEqOf E G C x (takeBCLM E G C y) b) =
      ((fun vj : Blueprint.Space (cornerRewriting E G C c.1).extra => vj c.2) ∘
        (((cornerRewriting E G C c.1).graph.equation ∘
          (fun yj : Blueprint.Space (cornerRewriting E G C c.1).extra =>
            Fin.append (oldArgs E c.1 x) yj)) ∘
          ((restrictBlock E G C c.1) ∘ (takeBCLM E G C)))) := by
    funext y
    have e1 : branchEqOf E G C x (takeBCLM E G C y) b =
        (cornerRewriting E G C c.1).graph.equation
          (Fin.append
            (fun i : Fin (E.call c.1.1).argumentCount =>
              (S.original extra x) (((E.call c.1.1).slot) i))
            (fun m : Fin (cornerRewriting E G C c.1).extra =>
              (takeBCLM E G C y) (branchPos E G C ⟨c.1, m⟩))) c.2 := rfl
    rw [e1]
    rfl
  rw [h3]
  have hTail : HasFDerivAt ((restrictBlock E G C c.1) ∘ (takeBCLM E G C))
      ((restrictBlock E G C c.1).comp (takeBCLM E G C))
      (graphBranch E G C x) :=
    ((restrictBlock E G C c.1).comp (takeBCLM E G C)).hasFDerivAt
  have hOuter := cornerOuter_hasFDerivAt E G C x hM c.1
  rw [← restrict_takeB_branch E G C x c.1] at hOuter
  have hMid := hOuter.comp (graphBranch E G C x) hTail
  have hProj : HasFDerivAt (fun vj : Blueprint.Space
      (cornerRewriting E G C c.1).extra => vj c.2)
    (ContinuousLinearMap.proj (φ := fun _ : Fin (cornerRewriting E G C c.1).extra => ℝ) c.2 :
      Blueprint.Space (cornerRewriting E G C c.1).extra →L[ℝ] ℝ)
    ((((cornerRewriting E G C c.1).graph.equation ∘
      (fun yj : Blueprint.Space (cornerRewriting E G C c.1).extra =>
        Fin.append (oldArgs E c.1 x) yj)) ∘
      ((restrictBlock E G C c.1) ∘ (takeBCLM E G C)))
      (graphBranch E G C x)) :=
    hasFDerivAt_apply c.2 ((((cornerRewriting E G C c.1).graph.equation ∘
      (fun yj : Blueprint.Space (cornerRewriting E G C c.1).extra =>
        Fin.append (oldArgs E c.1 x) yj)) ∘
      ((restrictBlock E G C c.1) ∘ (takeBCLM E G C)))
      (graphBranch E G C x))
  have hfull := HasFDerivAt.comp (graphBranch E G C x) hProj hMid
  exact hfull

/-- Graph branches expose analytic-argument values at block positions. -/
private theorem graphBranch_block (x : Blueprint.Space (a + n + extra))
    (b : Fin (atotV E G C)) :
    (graphBranch E G C x) (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))) =
      analyticValsV E G C x b := by
  simp only [graphBranch, Fin.append_right, Fin.append_right, Fin.append_left]

/-- Value rows: unit diagonal minus analytic-operation differentials. -/
noncomputable def valRow (x : Blueprint.Space (a + n + extra))
    (v : ValIdx E G C) : Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ :=
  match v with
  | Sum.inl ⟨j, w, ⟨p, hmem⟩⟩ =>
      match h : valDataEq E G C j w p with
      | some ⟨ar, op, args⟩ =>
          (valProj E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
          ((fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x))).comp
            (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                  (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                    (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args h).symm l))))))))
      | none =>
          ContinuousLinearMap.proj (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C) (valSlot E G C
                (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)))))
  | Sum.inr ⟨j, w, ⟨p, hmem⟩⟩ =>
      match h : valDataMg E G C j w p with
      | some ⟨ar, op, args⟩ =>
          (valProj E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
          ((fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x))).comp
            (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                  (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                    (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args h).symm l))))))))
      | none =>
          ContinuousLinearMap.proj (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C) (valSlot E G C
                (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)))))

/-- Value-row derivatives. -/
private theorem valRow_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) (v : ValIdx E G C) :
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
        graphEquation E G C (Fin.append x y)
          (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C) (valSlot E G C v)))))
      (valRow E G C x v) (graphBranch E G C x) := by
  have hfun : ∀ t : Fin (vtot E G C),
      (fun y : Blueprint.Space (addC_full2 E G C) =>
        graphEquation E G C (Fin.append x y)
          (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))) =
      (fun y => eqVal E G C (Fin.append x y) t) := by
    intro t
    funext y
    simp only [graphEquation]
    rw [Fin.append_right, Fin.append_right, Fin.append_right]
  rw [hfun]
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have hrow_red : valRow E G C x (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) =
          (valProj E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
          ((fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x))).comp
            (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                  (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                    (Fin.cast har.symm l)))))))) := by
        simp only [valRow]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hrow_red]
      have hvt : valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) =
          (Fintype.equivFin (ValIdx E G C)) (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) := rfl
      have hval : ∀ y : Blueprint.Space (addC_full2 E G C),
          eqVal E G C (Fin.append x y)
            (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) := by
        intro y
        rw [hvt]
        have heq : (Fintype.equivFin (ValIdx E G C)).symm
            ((Fintype.equivFin (ValIdx E G C)) (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
            (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) :=
          Equiv.symm_apply_apply _ _
        simp only [eqVal, heq]
      have hFy : (fun y : Blueprint.Space (addC_full2 E G C) => eqVal E G C
          (Fin.append x y) (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) =
          (fun y => (Fin.append x y)
            (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
            op.value (fun l => (Fin.append x y)
              (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                Fin.cast har.symm l⟩))) := by
        funext y
        rw [hval]
        have e1 : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
            ((Fin.append x y) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
              match h : valDataEq E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => (Fin.append x y) (posBlock E G C
                    ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hFy]
      -- block identification at the graph branch
      have hcancel : ∀ l : Fin ar, (Fin.cast
          (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
          (Fin.cast har.symm l)) = l := by
        intro l
        apply Fin.ext
        rfl
      have hchain : ∀ l : Fin ar,
          (graphBranch E G C x) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))) =
          (args l).eval (RpowElim.liftM_rpow E G C x) := by
        intro l
        have h1 : (graphBranch E G C x) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))) =
            analyticValsV E G C x (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l)) :=
          graphBranch_block E G C x _
        have h2 := analyticValsV_block E G C x (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
          (Fin.cast har.symm l)
        have h3 := LimitStage.valArgV_eval_inl E G C j w p hmem ar op args hsome x
          (Fin.cast har.symm l)
        have hcc : (fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C x))
            (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) =
            (args l).eval (RpowElim.liftM_rpow E G C x) := by
          have hbeta : (fun l' : Fin ar => (args l').eval
              (RpowElim.liftM_rpow E G C x))
              (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l)) =
              (args (Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l))).eval
              (RpowElim.liftM_rpow E G C x) := rfl
          rw [hbeta, hcancel l]
        have h3c : ((valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
            (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
            ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
          rw [h3]
          exact hcc
        exact h1.trans h2 |>.trans h3c
      -- operation analyticity at the argument tuple (via regularity)
      have hmemBall : (fun l : Fin ar => (args l).eval
          (RpowElim.liftM_rpow E G C x)) ∈ Metric.ball op.center op.radius := by
        have hRtop := RpowElim.jetExprEqRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
        have hnode := LimitStage.regularAt_subterm
          (RpowElim.jetExprEqRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (Blueprint.TerminalExpression.analytic ar op args) p
          (RpowElim.liftM_rpow E G C x) hRtop hsubA
        simp only [Blueprint.TerminalExpression.RegularAt] at hnode
        exact hnode.2
      have hball : AnalyticOnNhd ℝ op.value (Metric.ball op.center op.radius) := by
        have hsub : Metric.ball op.center op.radius ⊆
            Metric.ball op.center (2 * op.radius) :=
          Metric.ball_subset_ball (by linarith [op.radius_positive])
        exact op.analytic.mono hsub
      have hana : AnalyticAt ℝ op.value (fun l : Fin ar => (args l).eval
          (RpowElim.liftM_rpow E G C x)) :=
        hball _ hmemBall
      have Hop : HasFDerivAt op.value
          (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) :=
        hana.differentiableAt.hasFDerivAt
      have hBlocks : HasFDerivAt ⇑(blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l)))))))
          (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l)))))))
          (graphBranch E G C x) :=
        (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))))).hasFDerivAt
      have hchainPt : (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))))) (graphBranch E G C x) =
          (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        funext l
        simp only [blocksPi, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply]
        exact hchain l
      have hProj : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
          (Fin.append x y) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)))
          (valProj E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))
          (graphBranch E G C x) := by
        have hpos : posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) =
            Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C)
                (Fin.natAdd (atotV E G C) (valSlot E G C
                  (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))))) := by
          simp only [posVal, valPosV_apply]
        have heqfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
            (Fin.append x y) (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) =
            ⇑(valProj E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) := by
          funext y
          rw [hpos, Fin.append_right]
          rfl
        rw [heqfun]
        exact (valProj E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)).hasFDerivAt
      -- (op composed with blocks via the aligned point below)
      -- align Hop's point via hchainPt for the comp above: rewrite first
      have hcomp : HasFDerivAt
          (op.value ∘ ⇑(blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l))))))))
          ((fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x))).comp
            (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                  (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                    (Fin.cast har.symm l))))))))
          (graphBranch E G C x) := by
        -- transport op point to blocks value
        have Hop' : HasFDerivAt op.value
            (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x)))
            ((blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))))) (graphBranch E G C x)) := by
          rw [hchainPt]
          exact Hop
        exact HasFDerivAt.comp (graphBranch E G C x) Hop' hBlocks
      -- bridge op-lambda form to comp form for the final assembly
      have hbridge : (fun y : Blueprint.Space (addC_full2 E G C) => op.value (fun l => (Fin.append x y)
          (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
            Fin.cast har.symm l⟩))) =
          (op.value ∘ ⇑(blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l)))))))) := by
        funext y
        rw [Function.comp_apply]
        congr 1
        funext l
        simp only [blocksPi, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply, posBlock, Fin.append_right]
      refine HasFDerivAt.sub hProj ?_
      rw [hbridge]
      exact hcomp
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have hrow_red : valRow E G C x (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) =
          (valProj E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
          ((fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x))).comp
            (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                  (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                    (Fin.cast har.symm l)))))))) := by
        simp only [valRow]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hrow_red]
      have hvt : valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) =
          (Fintype.equivFin (ValIdx E G C)) (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) := rfl
      have hval : ∀ y : Blueprint.Space (addC_full2 E G C),
          eqVal E G C (Fin.append x y)
            (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) := by
        intro y
        rw [hvt]
        have heq : (Fintype.equivFin (ValIdx E G C)).symm
            ((Fintype.equivFin (ValIdx E G C)) (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
            (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) :=
          Equiv.symm_apply_apply _ _
        simp only [eqVal, heq]
      have hFy : (fun y : Blueprint.Space (addC_full2 E G C) => eqVal E G C
          (Fin.append x y) (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) =
          (fun y => (Fin.append x y)
            (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
            op.value (fun l => (Fin.append x y)
              (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                Fin.cast har.symm l⟩))) := by
        funext y
        rw [hval]
        have e1 : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (Fin.append x y) =
            ((Fin.append x y) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
              match h : valDataMg E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => (Fin.append x y) (posBlock E G C
                    ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hFy]
      have hcancel : ∀ l : Fin ar, (Fin.cast
          (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
          (Fin.cast har.symm l)) = l := by
        intro l
        apply Fin.ext
        rfl
      have hchain : ∀ l : Fin ar,
          (graphBranch E G C x) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))) =
          (args l).eval (RpowElim.liftM_rpow E G C x) := by
        intro l
        have h1 : (graphBranch E G C x) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))) =
            analyticValsV E G C x (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l)) :=
          graphBranch_block E G C x _
        have h2 := analyticValsV_block E G C x (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
          (Fin.cast har.symm l)
        have h3 := LimitStage.valArgV_eval_inr E G C j w p hmem ar op args hsome x
          (Fin.cast har.symm l)
        have hcc : (fun l' : Fin ar => (args l').eval
            (RpowElim.liftM_rpow E G C x))
            (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
              (Fin.cast har.symm l)) =
            (args l).eval (RpowElim.liftM_rpow E G C x) := by
          have hbeta : (fun l' : Fin ar => (args l').eval
              (RpowElim.liftM_rpow E G C x))
              (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l)) =
              (args (Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome)
                (Fin.cast har.symm l))).eval
              (RpowElim.liftM_rpow E G C x) := rfl
          rw [hbeta, hcancel l]
        have h3c : ((valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
            (Fin.cast har.symm l)).eval (RpowElim.liftM_rpow E G C x)) =
            ((args l).eval (RpowElim.liftM_rpow E G C x)) := by
          rw [h3]
          exact hcc
        exact h1.trans h2 |>.trans h3c
      have hmemBall : (fun l : Fin ar => (args l).eval
          (RpowElim.liftM_rpow E G C x)) ∈ Metric.ball op.center op.radius := by
        have hRtop := RpowElim.jetExprMgRpow_regular E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2) x hM
        have hnode := LimitStage.regularAt_subterm
          (RpowElim.jetExprMgRpow E G C j w.1
            (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2))
          (Blueprint.TerminalExpression.analytic ar op args) p
          (RpowElim.liftM_rpow E G C x) hRtop hsubA
        simp only [Blueprint.TerminalExpression.RegularAt] at hnode
        exact hnode.2
      have hball : AnalyticOnNhd ℝ op.value (Metric.ball op.center op.radius) := by
        have hsub : Metric.ball op.center op.radius ⊆
            Metric.ball op.center (2 * op.radius) :=
          Metric.ball_subset_ball (by linarith [op.radius_positive])
        exact op.analytic.mono hsub
      have hana : AnalyticAt ℝ op.value (fun l : Fin ar => (args l).eval
          (RpowElim.liftM_rpow E G C x)) :=
        hball _ hmemBall
      have Hop : HasFDerivAt op.value
          (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) :=
        hana.differentiableAt.hasFDerivAt
      have hBlocks : HasFDerivAt ⇑(blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l)))))))
          (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l)))))))
          (graphBranch E G C x) :=
        (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))))).hasFDerivAt
      have hchainPt : (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))))) (graphBranch E G C x) =
          (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)) := by
        funext l
        simp only [blocksPi, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply]
        exact hchain l
      have hProj : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
          (Fin.append x y) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)))
          (valProj E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))
          (graphBranch E G C x) := by
        have hpos : posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) =
            Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C)
                (Fin.natAdd (atotV E G C) (valSlot E G C
                  (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))))) := by
          simp only [posVal, valPosV_apply]
        have heqfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
            (Fin.append x y) (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) =
            ⇑(valProj E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) := by
          funext y
          rw [hpos, Fin.append_right]
          rfl
        rw [heqfun]
        exact (valProj E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)).hasFDerivAt
      -- (op composed with blocks via the aligned point below)
      have hcomp : HasFDerivAt
          (op.value ∘ ⇑(blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l))))))))
          ((fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x))).comp
            (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                  (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                    (Fin.cast har.symm l))))))))
          (graphBranch E G C x) := by
        -- transport op point to blocks value
        have Hop' : HasFDerivAt op.value
            (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x)))
            ((blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l))))))) (graphBranch E G C x)) := by
          rw [hchainPt]
          exact Hop
        exact HasFDerivAt.comp (graphBranch E G C x) Hop' hBlocks
      -- bridge op-lambda form to comp form for the final assembly
      have hbridge : (fun y : Blueprint.Space (addC_full2 E G C) => op.value (fun l => (Fin.append x y)
          (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
            Fin.cast har.symm l⟩))) =
          (op.value ∘ ⇑(blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l)))))))) := by
        funext y
        rw [Function.comp_apply]
        congr 1
        funext l
        simp only [blocksPi, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply, posBlock, Fin.append_right]
      refine HasFDerivAt.sub hProj ?_
      rw [hbridge]
      exact hcomp

/-- Block rows project the analytic-argument block. -/
noncomputable def blockRow (b : Fin (atotV E G C)) :
    Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj
    (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))

/-- Block-row derivatives. -/
private theorem blockRow_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (b : Fin (atotV E G C)) :
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
        graphEquation E G C (Fin.append x y)
          (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))))
      (blockRow E G C b) (graphBranch E G C x) := by
  have hfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
      graphEquation E G C (Fin.append x y)
        (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))) =
      (fun y => eqBlock E G C (Fin.append x y) b) := by
    funext y
    simp only [graphEquation]
    rw [Fin.append_right, Fin.append_right, Fin.append_left]
  rw [hfun]
  obtain ⟨s, hb⟩ := (Fintype.equivFin
    (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have heq : (Fintype.equivFin
      (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b = s := by
    rw [← hb, Equiv.symm_apply_apply]
  have e1 : ∀ y : Blueprint.Space (addC_full2 E G C),
      eqBlock E G C (Fin.append x y) b =
        (Fin.append x y) (posBlock E G C s) -
          blockEval E G C s (Fin.append x y) := by
    intro y
    simp only [eqBlock, heq]
  have hocc : occBlockV E G C s.1 s.2 = b := by
    rw [occBlockV_apply]
    have heta : (⟨s.1, s.2⟩ :
        Σ v : ValIdx E G C, Fin (arityV E G C v)) = s := rfl
    rw [heta]
    exact hb
  have hPB : (fun y : Blueprint.Space (addC_full2 E G C) =>
      (Fin.append x y) (posBlock E G C s)) =
      ⇑(blockRow E G C b) := by
    funext y
    have hpos : posBlock E G C s =
        Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C)
            (Fin.castAdd (vtot E G C) (occBlockV E G C s.1 s.2)))) := rfl
    simp only [blockRow]
    rw [hpos, Fin.append_right, hocc]
    rfl
  have hold : (fun y : Blueprint.Space (addC_full2 E G C) =>
      (RpowElim.liftM_rpow E G C
        (fun i : Fin (a + n + extra) => (Fin.append x y)
          (Fin.castAdd (addC_full2 E G C) i)))) =
      fun _ => RpowElim.liftM_rpow E G C x := by
    funext y
    congr 1
    funext i
    exact split_old E G C x y i
  have hBE : (fun y : Blueprint.Space (addC_full2 E G C) =>
      blockEval E G C s (Fin.append x y)) =
      fun _ => ((valArgV E G C s.1 s.2).eval
        (RpowElim.liftM_rpow E G C x)) := by
    funext y
    simp only [blockEval]
    rw [show (fun i : Fin (a + n + extra) => (Fin.append x y)
        (Fin.castAdd (addC_full2 E G C) i)) = x from
      funext (split_old E G C x y)]
  have hfun2 : (fun y : Blueprint.Space (addC_full2 E G C) =>
      eqBlock E G C (Fin.append x y) b) =
      (fun y => (Fin.append x y) (posBlock E G C s)) -
      (fun y => blockEval E G C s (Fin.append x y)) := by
    funext y
    simp only [e1 y, Pi.sub_apply]
  rw [hfun2, hPB]
  have hconst : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
      blockEval E G C s (Fin.append x y))
      (0 : Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ)
      (graphBranch E G C x) := by
    rw [hBE]
    exact hasFDerivAt_const _ _
  have hsub := HasFDerivAt.sub (blockRow E G C b).hasFDerivAt hconst
  have hder : ((blockRow E G C b) -
      (0 : Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ)) =
      blockRow E G C b := sub_zero _
  rw [hder] at hsub
  exact hsub


/-- Branch-only part of a root base coordinate (linear in the tail). -/
noncomputable def rootDt (k : Fin (RpowElim.rd E G C)) :
    Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ :=
  ∑ _b : Fin (branchAdded E G C),
    if RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) _b then
      ContinuousLinearMap.proj
        (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) _b)
    else 0

/-- Old and branch regions of mid indices are disjoint. -/
private theorem natAdd_castAdd_ne (b : Fin (branchAdded E G C))
    (i : Fin (a + n + extra)) :
    Fin.natAdd (a + n + extra) b ≠ Fin.castAdd (branchAdded E G C) i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  have hi := i.isLt
  omega

/-- Branch-region base indices inject. -/
private theorem natAdd_branch_inj (b₁ b₂ : Fin (branchAdded E G C))
    (h : Fin.natAdd (a + n + extra) b₁ = Fin.natAdd (a + n + extra) b₂) :
    b₁ = b₂ := by
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd] at hv
  exact Fin.ext (by omega)

/-- Root derivatives vanish on old-region base coordinates. -/
private theorem rootDt_old (k : Fin (RpowElim.rd E G C))
    (i : Fin (a + n + extra))
    (hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i) :
    rootDt E G C k = 0 := by
  simp only [rootDt]
  apply Finset.sum_eq_zero
  intro b _
  exact if_neg (fun h => natAdd_castAdd_ne E G C b i (by rw [hk] at h; exact h.symm))

/-- Root derivatives project on branch-region base coordinates. -/
private theorem rootDt_branch (k : Fin (RpowElim.rd E G C))
    (b₀ : Fin (branchAdded E G C))
    (hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b₀) :
    rootDt E G C k = ContinuousLinearMap.proj
      (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b₀) := by
  simp only [rootDt]
  have hcond : ∀ b : Fin (branchAdded E G C),
      (RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b) ↔ b₀ = b := by
    intro b
    rw [hk]
    constructor
    · intro h
      exact natAdd_branch_inj E G C b₀ b h
    · intro h
      rw [h]
  simp only [hcond]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]

/-- Root base coordinates read from a split tuple. -/
private theorem split_rootBase (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C)) (k : Fin (RpowElim.rd E G C)) :
    (Fin.append
      (fun i : Fin (a + n + extra) => (Fin.append x y)
        (Fin.castAdd (addC_full2 E G C) i))
      (fun b : Fin (branchAdded E G C) => (Fin.append x y)
        (posBranch E G C b)))
      (RpowElim.rootBase E G C k) =
      (Fin.append x (fun b : Fin (branchAdded E G C) =>
        y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)))
      (RpowElim.rootBase E G C k) := by
  obtain ⟨t, htk⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
      finSumFinEquiv t = RpowElim.rootBase E G C k :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i := by
        rw [← htk]
        exact finSumFinEquiv_apply_left _
      have hL : (Fin.append
          (fun i : Fin (a + n + extra) => (Fin.append x y)
            (Fin.castAdd (addC_full2 E G C) i))
          (fun b : Fin (branchAdded E G C) => (Fin.append x y)
            (posBranch E G C b)))
          (Fin.castAdd (branchAdded E G C) i) =
          (Fin.append x y) (Fin.castAdd (addC_full2 E G C) i) :=
        Fin.append_left _ _ _
      have hRr : (Fin.append x (fun b : Fin (branchAdded E G C) =>
          y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)))
          (Fin.castAdd (branchAdded E G C) i) = x i :=
        Fin.append_left _ _ _
      rw [hk, hL, hRr]
      exact split_old E G C x y i
  | inr b =>
      have hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b := by
        rw [← htk]
        exact finSumFinEquiv_apply_right _
      have hL : (Fin.append
          (fun i : Fin (a + n + extra) => (Fin.append x y)
            (Fin.castAdd (addC_full2 E G C) i))
          (fun b : Fin (branchAdded E G C) => (Fin.append x y)
            (posBranch E G C b)))
          (Fin.natAdd (a + n + extra) b) =
          (Fin.append x y) (posBranch E G C b) :=
        Fin.append_right _ _ _
      have hRr : (Fin.append x (fun b : Fin (branchAdded E G C) =>
          y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)))
          (Fin.natAdd (a + n + extra) b) =
          y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) :=
        Fin.append_right _ _ _
      rw [hk, hL, hRr, split_branch]

/-- Graph branches expose root values at root positions. -/
private theorem graphBranch_root (x : Blueprint.Space (a + n + extra))
    (k : Fin (RpowElim.rd E G C)) :
    (graphBranch E G C x) (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k)) =
      RpowElim.rootVals E G C x k := by
  simp only [graphBranch, Fin.append_right, Fin.append_left]

/-- Root rows: power derivative minus base-coordinate derivative. -/
noncomputable def rootRow (x : Blueprint.Space (a + n + extra))
    (k : Fin (RpowElim.rd E G C)) :
    Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ :=
  (((RpowElim.rootB E G C k) •
      ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1))) •
    ((ContinuousLinearMap.proj k).comp (takeRCLM E G C))) -
    rootDt E G C k

/-- Root-row derivatives. -/
private theorem rootRow_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (k : Fin (RpowElim.rd E G C)) :
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
        graphEquation E G C (Fin.append x y)
          (Fin.natAdd (branchAdded E G C)
            (Fin.castAdd (atotV E G C + vtot E G C) k)))
      (rootRow E G C x k) (graphBranch E G C x) := by
  have hfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
      graphEquation E G C (Fin.append x y)
        (Fin.natAdd (branchAdded E G C)
          (Fin.castAdd (atotV E G C + vtot E G C) k))) =
      (fun y => eqRoot E G C (Fin.append x y) k) := by
    funext y
    simp only [graphEquation, Fin.append_right, Fin.append_left]
  rw [hfun]
  have hu : (fun y : Blueprint.Space (addC_full2 E G C) =>
      (Fin.append x y) (posRoot E G C k)) =
      ⇑((ContinuousLinearMap.proj k).comp (takeRCLM E G C)) := by
    funext y
    simp only [posRoot, rootPosFull2_apply, Fin.append_right,
      ContinuousLinearMap.comp_apply, takeRCLM, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply]
  have hu0' : (Fin.append x (graphBranch E G C x)) (posRoot E G C k) =
      RpowElim.rootVals E G C x k := by
    have h1 : (Fin.append x (graphBranch E G C x)) (posRoot E G C k) =
        (graphBranch E G C x) (Fin.natAdd (branchAdded E G C)
          (Fin.castAdd (atotV E G C + vtot E G C) k)) := by
      simp only [posRoot, rootPosFull2_apply, Fin.append_right]
    rw [h1]
    exact graphBranch_root E G C x k
  have hpow : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
      ((Fin.append x y) (posRoot E G C k)) ^ (RpowElim.rootB E G C k))
      ((((RpowElim.rootB E G C k) •
        ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1))) •
        ((ContinuousLinearMap.proj k).comp (takeRCLM E G C))))
      (graphBranch E G C x) := by
    have hbase : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
        (Fin.append x y) (posRoot E G C k))
        (((ContinuousLinearMap.proj k).comp (takeRCLM E G C)))
        (graphBranch E G C x) := by
      rw [hu]
      exact ((ContinuousLinearMap.proj k).comp (takeRCLM E G C)).hasFDerivAt
    have hp := hbase.pow (RpowElim.rootB E G C k)
    rw [hu0'] at hp
    exact hp
  obtain ⟨t, htk⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (branchAdded E G C),
      finSumFinEquiv t = RpowElim.rootBase E G C k :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hk : RpowElim.rootBase E G C k = Fin.castAdd (branchAdded E G C) i := by
        rw [← htk]
        exact finSumFinEquiv_apply_left _
      have htconst : (fun y : Blueprint.Space (addC_full2 E G C) =>
          (Fin.append
            (fun i : Fin (a + n + extra) => (Fin.append x y)
              (Fin.castAdd (addC_full2 E G C) i))
            (fun b : Fin (branchAdded E G C) => (Fin.append x y)
              (posBranch E G C b)))
            (RpowElim.rootBase E G C k)) = fun _ => x i := by
        funext y
        rw [hk, Fin.append_left]
        exact split_old E G C x y i
      have hDt : rootDt E G C k = 0 := rootDt_old E G C k i hk
      have heq : (fun y : Blueprint.Space (addC_full2 E G C) =>
          eqRoot E G C (Fin.append x y) k) =
          (fun y => ((Fin.append x y) (posRoot E G C k)) ^
            (RpowElim.rootB E G C k)) -
          (fun y => (Fin.append
            (fun i : Fin (a + n + extra) => (Fin.append x y)
              (Fin.castAdd (addC_full2 E G C) i))
            (fun b : Fin (branchAdded E G C) => (Fin.append x y)
              (posBranch E G C b)))
            (RpowElim.rootBase E G C k)) := by
        funext y
        rfl
      rw [heq]
      have htH : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
          (Fin.append
            (fun i : Fin (a + n + extra) => (Fin.append x y)
              (Fin.castAdd (addC_full2 E G C) i))
            (fun b : Fin (branchAdded E G C) => (Fin.append x y)
              (posBranch E G C b)))
            (RpowElim.rootBase E G C k))
          (0 : Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ)
          (graphBranch E G C x) := by
        rw [htconst]
        exact hasFDerivAt_const (x i) (graphBranch E G C x)
      have hsub := hpow.sub htH
      simp only [rootRow, hDt] at ⊢
      exact hsub
  | inr b₀ =>
      have hk : RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b₀ := by
        rw [← htk]
        exact finSumFinEquiv_apply_right _
      have htlin : (fun y : Blueprint.Space (addC_full2 E G C) =>
          (Fin.append
            (fun i : Fin (a + n + extra) => (Fin.append x y)
              (Fin.castAdd (addC_full2 E G C) i))
            (fun b : Fin (branchAdded E G C) => (Fin.append x y)
              (posBranch E G C b)))
            (RpowElim.rootBase E G C k)) =
          ⇑(ContinuousLinearMap.proj
            (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b₀) :
            Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ) := by
        funext y
        rw [hk, Fin.append_right, split_branch, ContinuousLinearMap.proj_apply]
      have hDt : rootDt E G C k = ContinuousLinearMap.proj
          (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b₀) :=
        rootDt_branch E G C k b₀ hk
      have heq : (fun y : Blueprint.Space (addC_full2 E G C) =>
          eqRoot E G C (Fin.append x y) k) =
          (fun y => ((Fin.append x y) (posRoot E G C k)) ^
            (RpowElim.rootB E G C k)) -
          (fun y => (Fin.append
            (fun i : Fin (a + n + extra) => (Fin.append x y)
              (Fin.castAdd (addC_full2 E G C) i))
            (fun b : Fin (branchAdded E G C) => (Fin.append x y)
              (posBranch E G C b)))
            (RpowElim.rootBase E G C k)) := by
        funext y
        rfl
      rw [heq]
      have htH : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
          (Fin.append
            (fun i : Fin (a + n + extra) => (Fin.append x y)
              (Fin.castAdd (addC_full2 E G C) i))
            (fun b : Fin (branchAdded E G C) => (Fin.append x y)
              (posBranch E G C b)))
            (RpowElim.rootBase E G C k))
          (ContinuousLinearMap.proj
            (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b₀) :
            Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ)
          (graphBranch E G C x) := by
        rw [htlin]
        exact hasFDerivAt_apply
          (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b₀)
          (graphBranch E G C x)
      have hsub := hpow.sub htH
      simp only [rootRow, hDt] at ⊢
      exact hsub

/-- Branch rows through one corner (matching the corner derivative). -/
noncomputable def branchRowOf (x : Blueprint.Space (a + n + extra))
    (b : Fin (branchAdded E G C)) : Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ :=
  let c := (Fintype.equivFin (BranchCoords E G C)).symm b
  ((ContinuousLinearMap.proj c.2 :
    Blueprint.Space (cornerRewriting E G C c.1).extra →L[ℝ] ℝ) ∘L
    (cornerDeriv E G C c.1 x) ∘L (restrictBlock E G C c.1) ∘L
    takeBCLM E G C)

/-- Full derivative rows by appended block. -/
noncomputable def fullRow (x : Blueprint.Space (a + n + extra)) :
    Fin (addC_full2 E G C) → (Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ) :=
  Fin.addCases (fun b => branchRowOf E G C x b)
    (Fin.addCases (fun k => rootRow E G C x k)
      (Fin.addCases (fun b => blockRow E G C b)
        (fun t => valRow E G C x ((Fintype.equivFin (ValIdx E G C)).symm t))))

/-- Full stage-2 derivative. -/
noncomputable def fullDeriv (x : Blueprint.Space (a + n + extra)) :
    (Blueprint.Space (addC_full2 E G C) →L[ℝ]
      Blueprint.Space (addC_full2 E G C)) :=
  ContinuousLinearMap.pi (fullRow E G C x)

/-- Every full-row coordinate has the block derivative. -/
private theorem fullRow_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) (i : Fin (addC_full2 E G C)) :
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
        graphEquation E G C (Fin.append x y) i)
      ((ContinuousLinearMap.proj i).comp (fullDeriv E G C x))
      (graphBranch E G C x) := by
  refine Fin.addCases (fun b => ?_) (fun r => ?_) i
  · have hD : (ContinuousLinearMap.proj
        (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)).comp
        (fullDeriv E G C x) = branchRowOf E G C x b := by
      simp only [fullDeriv, ContinuousLinearMap.proj_pi, fullRow,
        Fin.addCases_left]
    rw [hD]
    exact branchRow_hasFDerivAt E G C x hM b
  · refine Fin.addCases (fun k => ?_) (fun s => ?_) r
    · have hD : (ContinuousLinearMap.proj
          (Fin.natAdd (branchAdded E G C)
            (Fin.castAdd (atotV E G C + vtot E G C) k))).comp
          (fullDeriv E G C x) = rootRow E G C x k := by
        simp only [fullDeriv, ContinuousLinearMap.proj_pi, fullRow,
          Fin.addCases_right, Fin.addCases_left]
      rw [hD]
      exact rootRow_hasFDerivAt E G C x k
    · refine Fin.addCases (fun b => ?_) (fun t => ?_) s
      · have hD : (ContinuousLinearMap.proj
            (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))).comp
            (fullDeriv E G C x) = blockRow E G C b := by
          simp only [fullDeriv, ContinuousLinearMap.proj_pi, fullRow,
            Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
        rw [hD]
        exact blockRow_hasFDerivAt E G C x b
      · have hvt : valSlot E G C
            ((Fintype.equivFin (ValIdx E G C)).symm t) = t := by
          show (Fintype.equivFin (ValIdx E G C))
            ((Fintype.equivFin (ValIdx E G C)).symm t) = t
          exact Equiv.apply_symm_apply _ _
        have hD : (ContinuousLinearMap.proj
            (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))).comp
            (fullDeriv E G C x) =
            valRow E G C x ((Fintype.equivFin (ValIdx E G C)).symm t) := by
          simp only [fullDeriv, ContinuousLinearMap.proj_pi, fullRow,
            Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
        rw [hD]
        have H := valRow_hasFDerivAt E G C x hM
          ((Fintype.equivFin (ValIdx E G C)).symm t)
        rw [hvt] at H
        exact H

/-- Takes commute with the derivative through corner derivatives. -/
private theorem takeB_fullDeriv (x : Blueprint.Space (a + n + extra))
    (w : Blueprint.Space (addC_full2 E G C)) :
    takeBCLM E G C (fullDeriv E G C x w) =
      branchDerivCLM E G C x (takeBCLM E G C w) := by
  funext b
  simp only [takeBCLM_apply, fullDeriv, ContinuousLinearMap.pi_apply, fullRow,
    Fin.addCases_left, branchRowOf, branchDeriv_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]


/-- Block takes are fixed by the derivative. -/
private theorem takeBl_fullDeriv (x : Blueprint.Space (a + n + extra))
    (w : Blueprint.Space (addC_full2 E G C)) :
    takeBlCLM E G C (fullDeriv E G C x w) = takeBlCLM E G C w := by
  funext b
  simp only [takeBlCLM_apply, fullDeriv, ContinuousLinearMap.pi_apply, fullRow,
    Fin.addCases_right, Fin.addCases_right, Fin.addCases_left, blockRow,
    ContinuousLinearMap.proj_apply]

/-- Value-slot surjectivity. -/
private theorem valSlot_surjective (t : Fin (vtot E G C)) :
    ∃ v : ValIdx E G C, valSlot E G C v = t := by
  refine ⟨(Fintype.equivFin (ValIdx E G C)).symm t, ?_⟩
  show (Fintype.equivFin (ValIdx E G C))
    ((Fintype.equivFin (ValIdx E G C)).symm t) = t
  exact Equiv.apply_symm_apply _ _

/-- Branch takes agree on derivative-agreeing points. -/
private theorem takeB_inj_part (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : fullDeriv E G C x u = fullDeriv E G C x v) :
    takeBCLM E G C u = takeBCLM E G C v := by
  have h1 := congrArg (takeBCLM E G C) huv
  rw [takeB_fullDeriv E G C x u, takeB_fullDeriv E G C x v] at h1
  exact (branchDeriv_bijective E G C x (fun j => (hM.1 j))).1 h1

/-- Block takes agree on derivative-agreeing points. -/
private theorem takeBl_inj_part (x : Blueprint.Space (a + n + extra))
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : fullDeriv E G C x u = fullDeriv E G C x v) :
    takeBlCLM E G C u = takeBlCLM E G C v := by
  have h1 := congrArg (takeBlCLM E G C) huv
  rw [takeBl_fullDeriv E G C x u, takeBl_fullDeriv E G C x v] at h1
  exact h1

/-- Root rows read the scaled root take minus the branch term. -/
private theorem D_root_app (x : Blueprint.Space (a + n + extra))
    (w : Blueprint.Space (addC_full2 E G C)) (k : Fin (RpowElim.rd E G C)) :
    (fullDeriv E G C x w) (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k)) =
      ((RpowElim.rootB E G C k) •
        ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1))) *
        ((takeRCLM E G C w) k) - (rootDt E G C k w) := by
  simp only [fullDeriv, ContinuousLinearMap.pi_apply, fullRow,
    Fin.addCases_right, Fin.addCases_left, rootRow, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    takeRCLM_apply, smul_eq_mul]

/-- Root takes agree on derivative-agreeing points. -/
private theorem takeR_inj_part (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : fullDeriv E G C x u = fullDeriv E G C x v)
    (hB : takeBCLM E G C u = takeBCLM E G C v) :
    takeRCLM E G C u = takeRCLM E G C v := by
  funext k
  have hk := congrFun huv (Fin.natAdd (branchAdded E G C)
    (Fin.castAdd (atotV E G C + vtot E G C) k))
  simp only [D_root_app] at hk
  have hDt : rootDt E G C k u = rootDt E G C k v := by
    simp only [rootDt, sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hc : (RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b)
    · rw [if_pos hc]
      simp only [ContinuousLinearMap.proj_apply]
      exact congrFun hB b
    · rw [if_neg hc]
      simp
  have hscale : (RpowElim.rootB E G C k) •
      ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1)) ≠ 0 :=
    ne_of_gt (rootScale_pos E G C x hM k)
  rw [hDt] at hk
  have hmul : ((RpowElim.rootB E G C k) •
      ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1))) *
      ((takeRCLM E G C u) k) =
      ((RpowElim.rootB E G C k) •
        ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1))) *
        ((takeRCLM E G C v) k) := by
    linarith [hk]
  exact mul_left_cancel₀ hscale hmul

/-- Value rows reduce through looked-up analytic data (equation branch). -/
private theorem valRow_red_inl (x : Blueprint.Space (a + n + extra))
    (j : Fin m) (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEq E G C j w)
    (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
    (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (hsome : valDataEq E G C j w p = some ⟨ar, op, args⟩)
    (har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar) :
    valRow E G C x (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) =
      (valProj E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
      ((fderiv ℝ op.value (fun l : Fin ar => (args l).eval
        (RpowElim.liftM_rpow E G C x))).comp
        (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l)))))))) := by
  simp only [valRow]
  split
  next ar' op' args' h =>
    have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
        Blueprint.BoundedAnalyticOperation ar ×
        (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
        some ⟨ar, op, args⟩ := h.symm.trans hsome
    cases hEq
    rfl
  next h =>
    simp [hsome] at h

/-- Value rows reduce through looked-up analytic data (margin branch). -/
private theorem valRow_red_inr (x : Blueprint.Space (a + n + extra))
    (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEqMg E G C j w)
    (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
    (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (hsome : valDataMg E G C j w p = some ⟨ar, op, args⟩)
    (har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar) :
    valRow E G C x (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) =
      (valProj E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
      ((fderiv ℝ op.value (fun l : Fin ar => (args l).eval
        (RpowElim.liftM_rpow E G C x))).comp
        (blocksPi E G C ar (fun l : Fin ar => (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                (Fin.cast har.symm l)))))))) := by
  simp only [valRow]
  split
  next ar' op' args' h =>
    have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
        Blueprint.BoundedAnalyticOperation ar ×
        (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
        some ⟨ar, op, args⟩ := h.symm.trans hsome
    cases hEq
    rfl
  next h =>
    simp [hsome] at h

/-- Full-derivative value rows land in value rows. -/
private theorem D_val_app_general (x : Blueprint.Space (a + n + extra))
    (w : Blueprint.Space (addC_full2 E G C)) (v' : ValIdx E G C) :
    (fullDeriv E G C x w) (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C)
        (Fin.natAdd (atotV E G C) (valSlot E G C v')))) =
      valRow E G C x v' w := by
  have hvs : (Fintype.equivFin (ValIdx E G C)).symm (valSlot E G C v') = v' := by
    show (Fintype.equivFin (ValIdx E G C)).symm
      ((Fintype.equivFin (ValIdx E G C)) v') = v'
    exact Equiv.symm_apply_apply _ _
  simp only [fullDeriv, ContinuousLinearMap.pi_apply, fullRow,
    Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, hvs]


/-- Value takes agree on derivative-agreeing points. -/
private theorem takeV_inj_part (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : fullDeriv E G C x u = fullDeriv E G C x v)
    (hBl : takeBlCLM E G C u = takeBlCLM E G C v) :
    takeVCLM E G C u = takeVCLM E G C v := by
  funext t
  obtain ⟨v', hv⟩ := valSlot_surjective E G C t
  rw [← hv]
  cases v' with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      -- D-row equation in takeV-minus-Dop form.
      have eD : ∀ d : Blueprint.Space (addC_full2 E G C),
          (fullDeriv E G C x d) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C)
                (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))))) =
          (takeVCLM E G C d) (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
            (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x)))
              (fun l : Fin ar => (takeBlCLM E G C d)
                (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l))) := by
        intro d
        have s1 := D_val_app_general E G C x d (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
        -- s1 : D-row = valRow-app. Rewrite goal LHS via s1, then unfold valRow.
        rw [s1]
        -- goal: valRow-app = takeV-minus-Dop. Unfold valRow via general reduction.
        have s2 := valRow_red_inl E G C x j w p hmem ar op args hsome har
        -- s2 : valRow CLM = PROJ - DOPCOMP. Rewrite (as CLM head) then distribute.
        rw [s2]
        rfl
      -- Instantiate at u and v, combine with huv.
      have eDu := eD u
      have eDv := eD v
      have hDrow := congrFun huv (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C)
          (Fin.natAdd (atotV E G C)
            (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)))))
      rw [eDu, eDv] at hDrow
      -- Dop parts agree via block takes.
      have hDop : (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
          (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (takeBlCLM E G C u)
            (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l))) =
          (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (takeBlCLM E G C v)
            (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l))) := by
        congr 1
        funext l
        exact congrFun hBl _
      -- Cancel to takeV equality.
      have htake : (takeVCLM E G C u) (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          (takeVCLM E G C v) (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) := by
        linarith [hDrow, hDop]
      exact htake
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have eD : ∀ d : Blueprint.Space (addC_full2 E G C),
          (fullDeriv E G C x d) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C)
                (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))))) =
          (takeVCLM E G C d) (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
            (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x)))
              (fun l : Fin ar => (takeBlCLM E G C d)
                (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l))) := by
        intro d
        have s1 := D_val_app_general E G C x d (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
        rw [s1]
        have s2 := valRow_red_inr E G C x j w p hmem ar op args hsome har
        rw [s2]
        rfl
      have eDu := eD u
      have eDv := eD v
      have hDrow := congrFun huv (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C)
          (Fin.natAdd (atotV E G C)
            (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)))))
      rw [eDu, eDv] at hDrow
      have hDop : (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
          (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (takeBlCLM E G C u)
            (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l))) =
          (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (takeBlCLM E G C v)
            (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l))) := by
        congr 1
        funext l
        exact congrFun hBl _
      have htake : (takeVCLM E G C u) (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          (takeVCLM E G C v) (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) := by
        linarith [hDrow, hDop]
      exact htake

/-- Takes determine the full stage-2 vector (four-block partition). -/
private theorem takes_eq (u v : Blueprint.Space (addC_full2 E G C))
    (hB : takeBCLM E G C u = takeBCLM E G C v)
    (hR : takeRCLM E G C u = takeRCLM E G C v)
    (hBl : takeBlCLM E G C u = takeBlCLM E G C v)
    (hV : takeVCLM E G C u = takeVCLM E G C v) :
    u = v := by
  funext i
  refine Fin.addCases (fun b => ?_) (fun r => ?_) i
  · have h := congrFun hB b
    simpa [takeBCLM_apply] using h
  · refine Fin.addCases (fun k => ?_) (fun s => ?_) r
    · have h := congrFun hR k
      simpa [takeRCLM_apply] using h
    · refine Fin.addCases (fun b => ?_) (fun t => ?_) s
      · have h := congrFun hBl b
        simpa [takeBlCLM_apply] using h
      · have h := congrFun hV t
        simpa [takeVCLM_apply] using h

/-- The full stage-2 derivative is injective on the base. -/
private theorem fullDeriv_injective (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    Function.Injective (fullDeriv E G C x) := by
  intro u v huv
  have hB := takeB_inj_part E G C x hM u v huv
  have hBl := takeBl_inj_part E G C x u v huv
  have hR := takeR_inj_part E G C x hM u v huv hB
  have hV := takeV_inj_part E G C x hM u v huv hBl
  exact takes_eq E G C u v hB hR hBl hV

/-- The full stage-2 derivative is bijective on the base (finite-dimensional). -/
private theorem fullDeriv_bijective (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    Function.Bijective (fullDeriv E G C x) := by
  have hinj : Function.Injective (fullDeriv E G C x) :=
    fullDeriv_injective E G C x hM
  have hlinj : Function.Injective ((fullDeriv E G C x).toLinearMap) := hinj
  have hsurj_lin : Function.Surjective ((fullDeriv E G C x).toLinearMap) :=
    LinearMap.surjective_of_injective hlinj
  have hsurj : Function.Surjective (fullDeriv E G C x) := by
    intro y
    obtain ⟨w, hw⟩ := hsurj_lin y
    exact ⟨w, hw⟩
  exact ⟨hinj, hsurj⟩

/-- The combined graph has the full derivative at the branch point. -/
private theorem graph_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
      graphEquation E G C (Fin.append x y))
      (fullDeriv E G C x) (graphBranch E G C x) :=
  hasFDerivAt_pi'.2 (fullRow_hasFDerivAt E G C x hM)

/-- The Fréchet derivative equals the full stage-2 derivative. -/
private theorem graph_fderiv_eq (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    fderiv ℝ (fun y : Blueprint.Space (addC_full2 E G C) =>
      graphEquation E G C (Fin.append x y)) (graphBranch E G C x) =
      (fullDeriv E G C x : Blueprint.Space (addC_full2 E G C) →L[ℝ]
        Blueprint.Space (addC_full2 E G C)) :=
  (graph_hasFDerivAt E G C x hM).fderiv

/-- The graph Jacobian is bijective on the base (regularity). -/
private theorem graph_regular (x : Blueprint.Space (a + n + extra))
    (hx : x ∈ graphBase E G C) :
    Function.Bijective (fderiv ℝ
      (fun y : Blueprint.Space (addC_full2 E G C) =>
        graphEquation E G C (Fin.append x y))
      (graphBranch E G C x)) := by
  have hM : JetReduction.BaseM E G C x := graphBase_mem E G C x hx
  rw [graph_fderiv_eq E G C x hM]
  exact fullDeriv_bijective E G C x hM

/-- The stage-2 triangular regular graph over the base. -/
noncomputable def graph : Blueprint.RegularGraph (a + n + extra) (addC_full2 E G C) where
  base := graphBase E G C
  base_open := graphBase_open E G C
  branch := graphBranch E G C
  branch_analytic := by
    simpa [graphBase] using graphBranch_analyticOnNhd E G C
  equation := graphEquation E G C
  ambient := graphAmbient E G C
  ambient_open := graphAmbient_open E G C
  equation_analytic := graphEquation_analyticOnNhd E G C
  tied := by
    intro x hx
    have hM : JetReduction.BaseM E G C x := graphBase_mem E G C x hx
    have hmem : liftM_full2 E G C x ∈ graphAmbient E G C :=
      liftM_mem_graphAmbient E G C x hM
    have htied : graphEquation E G C (liftM_full2 E G C x) = 0 :=
      graphEquation_tied E G C x hM
    have heq : Fin.append x (graphBranch E G C x) = liftM_full2 E G C x := rfl
    rw [heq]
    exact ⟨hmem, htied⟩
  regular := graph_regular E G C
  unique := graph_unique E G C

/-- Root equations are analytic at the stage-2 limit (polynomial, everywhere). -/
private theorem eqRoot_analyticAt_limFull :
    AnalyticAt ℝ (eqRoot E G C) (LimitStage.limFull E G C) :=
  (eqRoot_analyticOnNhd E G C) _ (Set.mem_univ _)

/-- Old arguments equal old coordinates through slots (definitional). -/
private theorem oldArgs_eq (j : UsedOld E) (x : Blueprint.Space (a + n + extra))
    (i : Fin (E.call j.1).argumentCount) :
    oldArgs E j x i = x (Fin.castAdd extra (((E.call j.1).slot) i)) := rfl

/-- Stage-2 limits preserve old coordinates. -/
private theorem limFull_old (i : Fin (a + n + extra)) :
    (LimitStage.limFull E G C) (Fin.castAdd (addC_full2 E G C) i) =
      C.originalLimit i := by
  simp only [LimitStage.limFull, Fin.append_left]

/-- Stage-2 limits expose branch coordinates. -/
private theorem limFull_branch (b : Fin (branchAdded E G C)) :
    (LimitStage.limFull E G C) (posBranch E G C b) =
      (LimitStage.limBranch E G C) b := by
  simp only [LimitStage.limFull, posBranch, Fin.append_right,
    Fin.append_left, LimitStage.limBranch]

/-- Branch projections at the stage-2 limit equal corner limits. -/
private theorem branchProj_limFull (c : BranchCoords E G C) :
    (Fin.append
      (fun i : Fin (E.call c.1.1).argumentCount =>
        (LimitStage.limFull E G C) (Fin.castAdd (addC_full2 E G C)
          (Fin.castAdd extra (((E.call c.1.1).slot) i))))
      (fun m : Fin (cornerRewriting E G C c.1).extra =>
        (LimitStage.limFull E G C) (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))) =
    (LimitStage.cornerBCC E G C c.1).limit := by
  funext s
  obtain ⟨t, ht⟩ : ∃ t : Fin (E.call c.1.1).argumentCount ⊕
      Fin (cornerRewriting E G C c.1).extra,
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = finSumFinEquiv (Sum.inl i) := ht.symm
      have hL : (Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            (LimitStage.limFull E G C) (Fin.castAdd (addC_full2 E G C)
              (Fin.castAdd extra (((E.call c.1.1).slot) i))))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            (LimitStage.limFull E G C)
              (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))) s =
          (LimitStage.limFull E G C) (Fin.castAdd (addC_full2 E G C)
            (Fin.castAdd extra (((E.call c.1.1).slot) i))) := by
        rw [hs, finSumFinEquiv_apply_left, Fin.append_left]
      have hR : (LimitStage.cornerBCC E G C c.1).limit s =
          (LimitStage.cornerBCC E G C c.1).limit
            (finSumFinEquiv (Sum.inl i)) := by
        rw [hs]
      rw [hL, hR]
      have hlim : (LimitStage.limFull E G C)
          (Fin.castAdd (addC_full2 E G C)
            (Fin.castAdd extra (((E.call c.1.1).slot) i))) =
          C.originalLimit (Fin.castAdd extra (((E.call c.1.1).slot) i)) :=
        limFull_old E G C _
      rw [hlim]
      have hold : C.originalLimit
          (Fin.castAdd extra (((E.call c.1.1).slot) i)) =
          oldArgs E c.1 C.originalLimit i := by
        simp [oldArgs, Blueprint.OpenSystem.original,
          Blueprint.PrimitiveCall.arguments]
      rw [hold]
      exact (LimitStage.bccOld_char E G C c.1 i).symm
  | inr mm =>
      have hs : s = finSumFinEquiv (Sum.inr mm) := ht.symm
      have hL : (Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            (LimitStage.limFull E G C) (Fin.castAdd (addC_full2 E G C)
              (Fin.castAdd extra (((E.call c.1.1).slot) i))))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            (LimitStage.limFull E G C)
              (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))) s =
          (LimitStage.limFull E G C)
            (posBranch E G C (branchPos E G C ⟨c.1, mm⟩)) := by
        rw [hs, finSumFinEquiv_apply_right, Fin.append_right]
      have hR : (LimitStage.cornerBCC E G C c.1).limit s =
          (LimitStage.cornerBCC E G C c.1).limit
            (finSumFinEquiv (Sum.inr mm)) := by
        rw [hs]
      rw [hL, hR]
      have hfin : finSumFinEquiv
          (Sum.inr mm : Fin (E.call c.1.1).argumentCount ⊕
            Fin (cornerRewriting E G C c.1).extra) =
          Fin.natAdd _ mm :=
        finSumFinEquiv_apply_right _
      rw [hfin]
      have hlb : (LimitStage.limFull E G C)
          (posBranch E G C (branchPos E G C ⟨c.1, mm⟩)) =
          (LimitStage.limBranch E G C) (branchPos E G C ⟨c.1, mm⟩) :=
        limFull_branch E G C _
      rw [hlb]
      simp only [LimitStage.limBranch, branchPos, Equiv.toEmbedding_apply]
      have hcoord : (Fintype.equivFin (BranchCoords E G C)).symm
          ((Fintype.equivFin (BranchCoords E G C)) ⟨c.1, mm⟩) =
          ⟨c.1, mm⟩ :=
        Equiv.symm_apply_apply _ _
      exact congrArg (fun b : BranchCoords E G C =>
        (LimitStage.cornerBCC E G C b.1).limit
          (Fin.natAdd _ b.2)) hcoord

/-- Branch equations are analytic at the stage-2 limit (via corner analyticity). -/
private theorem eqBranch_analyticAt_limFull :
    AnalyticAt ℝ (eqBranch E G C) (LimitStage.limFull E G C) := by
  apply AnalyticAt.pi
  intro b
  set c : BranchCoords E G C :=
    (Fintype.equivFin (BranchCoords E G C)).symm b with hc
  have e1 : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      eqBranch E G C z b) =
      ((ContinuousLinearMap.proj c.2 :
        Blueprint.Space (cornerRewriting E G C c.1).extra →L[ℝ] ℝ) ∘
        (cornerRewriting E G C c.1).graph.equation ∘
        (fun z => Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            z (Fin.castAdd (addC_full2 E G C)
              (Fin.castAdd extra (((E.call c.1.1).slot) i))))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            z (posBranch E G C (branchPos E G C ⟨c.1, m⟩))))) := rfl
  rw [e1]
  have hProjAt : AnalyticAt ℝ
      (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            z (Fin.castAdd (addC_full2 E G C)
              (Fin.castAdd extra (((E.call c.1.1).slot) i))))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            z (posBranch E G C (branchPos E G C ⟨c.1, m⟩))))
      (LimitStage.limFull E G C) :=
    (branchProj_analyticOnNhd E G C c) _ (Set.mem_univ _)
  have heq : ((fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        Fin.append
          (fun i : Fin (E.call c.1.1).argumentCount =>
            z (Fin.castAdd (addC_full2 E G C)
              (Fin.castAdd extra (((E.call c.1.1).slot) i))))
          (fun m : Fin (cornerRewriting E G C c.1).extra =>
            z (posBranch E G C (branchPos E G C ⟨c.1, m⟩))))
        (LimitStage.limFull E G C)) =
        (LimitStage.cornerBCC E G C c.1).limit :=
      branchProj_limFull E G C c
  have hCompAt : AnalyticAt ℝ
      ((cornerRewriting E G C c.1).graph.equation ∘
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          Fin.append
            (fun i : Fin (E.call c.1.1).argumentCount =>
              z (Fin.castAdd (addC_full2 E G C)
                (Fin.castAdd extra (((E.call c.1.1).slot) i))))
            (fun m : Fin (cornerRewriting E G C c.1).extra =>
              z (posBranch E G C (branchPos E G C ⟨c.1, m⟩)))))
      (LimitStage.limFull E G C) :=
    ((LimitStage.cornerBCC E G C c.1).graph_analytic).comp_of_eq hProjAt heq
  exact ((ContinuousLinearMap.proj c.2).analyticAt _).comp hCompAt

/-- Equation-side value blocks at the limit lie in the doubled ball
(closed-ball limit of base `args` tuples along the fixed refinement). -/
private theorem eqVal_blocksMem_inl (j : Fin m)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEq E G C j w)
    (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
    (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (hsome : valDataEq E G C j w p = some ⟨ar, op, args⟩)
    (har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar) :
    (fun l : Fin ar => (LimitStage.limFull E G C) (posBlock E G C
      ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) ∈
      Metric.ball op.center (2 * op.radius) := by
  have hball : ∀ q : ℕ, (fun l : Fin ar => (args l).eval
      (RpowElim.liftM_rpow E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))) ∈
      Metric.ball op.center op.radius := by
    intro q
    have hM : JetReduction.BaseM E G C
        (sequence (C.subsequence (LimitStage.limPhi E G C q))) :=
      seqBaseM_full E G C (LimitStage.limPhi E G C q)
    obtain ⟨ar', op', args', hsome', hball'⟩ :=
      LimitStage.args_ball_eq E G C j w p hmem _ hM
    have hT : (⟨ar', op', args'⟩ : Σ ar : ℕ,
        Blueprint.BoundedAnalyticOperation ar ×
        (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))) =
        ⟨ar, op, args⟩ :=
      Option.some_inj.mp (hsome'.symm.trans hsome)
    have hAr : ar' = ar := congrArg Sigma.fst hT
    subst hAr
    have hPair : (op', args') = (op, args) := by
      injection hT
    have hOp : op' = op := congrArg Prod.fst hPair
    have hArgs : args' = args := congrArg Prod.snd hPair
    rw [hOp, hArgs] at hball'
    exact hball'
  have hTup_eq : ∀ q : ℕ, (fun l : Fin ar => (args l).eval
      (RpowElim.liftM_rpow E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))) =
      (fun l : Fin ar => (liftM_full2 E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))
        (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) := by
    intro q
    funext l
    calc (args l).eval (RpowElim.liftM_rpow E G C
            (sequence (C.subsequence (LimitStage.limPhi E G C q))))
        = (fun l' : Fin ar => (args l').eval (RpowElim.liftM_rpow E G C
            (sequence (C.subsequence (LimitStage.limPhi E G C q)))))
          (Fin.cast har (Fin.cast har.symm l)) := by
          rw [Fin.rightInverse_cast har l]
      _ = ((valArgV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (Fin.cast har.symm l)).eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))) := by
          rw [LimitStage.valArgV_eval_inl E G C j w p hmem ar op args hsome _
            (Fin.cast har.symm l)]
      _ = analyticValsV E G C (sequence (C.subsequence (LimitStage.limPhi E G C q)))
          (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) (Fin.cast har.symm l)) := by
          rw [analyticValsV_block]
      _ = (liftM_full2 E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))
          (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) := by
          rw [liftM_posBlock]
  have hcont : Continuous (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      fun l : Fin ar => z (posBlock E G C
        ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) :=
    continuous_pi fun l => continuous_apply _
  have hTend : Tendsto (fun q : ℕ => (fun l : Fin ar =>
      (liftM_full2 E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))
        (posBlock E G C ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))) atTop
      (nhds (fun l : Fin ar => (LimitStage.limFull E G C) (posBlock E G C
        ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))) := by
    have h := (hcont.tendsto _).comp (LimitStage.liftM_full2_converges E G C)
    simpa [Function.comp_def] using h
  have hclosed : (fun l : Fin ar => (LimitStage.limFull E G C) (posBlock E G C
      ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) ∈
      Metric.closedBall op.center op.radius :=
    Metric.isClosed_closedBall.mem_of_tendsto hTend
      (Filter.Eventually.of_forall fun q =>
        Metric.ball_subset_closedBall (by rw [← hTup_eq q]; exact hball q))
  exact Metric.closedBall_subset_ball (by linarith [op.radius_positive]) hclosed

/-- Margin-side value blocks at the limit lie in the doubled ball. -/
private theorem eqVal_blocksMem_inr (j : Fin S.marginCount)
    (w : { w : List (Fin (a + n + extra)) // w ∈ RpowElim.allBigWords G })
    (p : List ℕ) (hmem : p ∈ pathsEqMg E G C j w)
    (ar : ℕ) (op : Blueprint.BoundedAnalyticOperation ar)
    (args : Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))
    (hsome : valDataMg E G C j w p = some ⟨ar, op, args⟩)
    (har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar) :
    (fun l : Fin ar => (LimitStage.limFull E G C) (posBlock E G C
      ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) ∈
      Metric.ball op.center (2 * op.radius) := by
  have hball : ∀ q : ℕ, (fun l : Fin ar => (args l).eval
      (RpowElim.liftM_rpow E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))) ∈
      Metric.ball op.center op.radius := by
    intro q
    have hM : JetReduction.BaseM E G C
        (sequence (C.subsequence (LimitStage.limPhi E G C q))) :=
      seqBaseM_full E G C (LimitStage.limPhi E G C q)
    obtain ⟨ar', op', args', hsome', hball'⟩ :=
      LimitStage.args_ball_mg E G C j w p hmem _ hM
    have hT : (⟨ar', op', args'⟩ : Σ ar : ℕ,
        Blueprint.BoundedAnalyticOperation ar ×
        (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C))) =
        ⟨ar, op, args⟩ :=
      Option.some_inj.mp (hsome'.symm.trans hsome)
    have hAr : ar' = ar := congrArg Sigma.fst hT
    subst hAr
    have hPair : (op', args') = (op, args) := by
      injection hT
    have hOp : op' = op := congrArg Prod.fst hPair
    have hArgs : args' = args := congrArg Prod.snd hPair
    rw [hOp, hArgs] at hball'
    exact hball'
  have hTup_eq : ∀ q : ℕ, (fun l : Fin ar => (args l).eval
      (RpowElim.liftM_rpow E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))) =
      (fun l : Fin ar => (liftM_full2 E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))
        (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) := by
    intro q
    funext l
    calc (args l).eval (RpowElim.liftM_rpow E G C
            (sequence (C.subsequence (LimitStage.limPhi E G C q))))
        = (fun l' : Fin ar => (args l').eval (RpowElim.liftM_rpow E G C
            (sequence (C.subsequence (LimitStage.limPhi E G C q)))))
          (Fin.cast har (Fin.cast har.symm l)) := by
          rw [Fin.rightInverse_cast har l]
      _ = ((valArgV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (Fin.cast har.symm l)).eval
          (RpowElim.liftM_rpow E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))) := by
          rw [LimitStage.valArgV_eval_inr E G C j w p hmem ar op args hsome _
            (Fin.cast har.symm l)]
      _ = analyticValsV E G C (sequence (C.subsequence (LimitStage.limPhi E G C q)))
          (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) (Fin.cast har.symm l)) := by
          rw [analyticValsV_block]
      _ = (liftM_full2 E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))
          (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) := by
          rw [liftM_posBlock]
  have hcont : Continuous (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      fun l : Fin ar => z (posBlock E G C
        ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) :=
    continuous_pi fun l => continuous_apply _
  have hTend : Tendsto (fun q : ℕ => (fun l : Fin ar =>
      (liftM_full2 E G C (sequence (C.subsequence (LimitStage.limPhi E G C q))))
        (posBlock E G C ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))) atTop
      (nhds (fun l : Fin ar => (LimitStage.limFull E G C) (posBlock E G C
        ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))) := by
    have h := (hcont.tendsto _).comp (LimitStage.liftM_full2_converges E G C)
    simpa [Function.comp_def] using h
  have hclosed : (fun l : Fin ar => (LimitStage.limFull E G C) (posBlock E G C
      ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) ∈
      Metric.closedBall op.center op.radius :=
    Metric.isClosed_closedBall.mem_of_tendsto hTend
      (Filter.Eventually.of_forall fun q =>
        Metric.ball_subset_closedBall (by rw [← hTup_eq q]; exact hball q))
  exact Metric.closedBall_subset_ball (by linarith [op.radius_positive]) hclosed

/-- Value equations are analytic at the stage-2 limit (larger-ball argument). -/
private theorem eqVal_analyticAt_limFull :
    AnalyticAt ℝ (eqVal E G C) (LimitStage.limFull E G C) := by
  apply AnalyticAt.pi
  intro b
  obtain ⟨v, hb⟩ := (Fintype.equivFin (ValIdx E G C)).surjective b
  have heq : (Fintype.equivFin (ValIdx E G C)).symm b = v := by
    rw [← hb, Equiv.symm_apply_apply]
  have hvalfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
      eqVal E G C z b) =
      (fun z => eqValAt E G C v z) := by
    funext z
    simp only [eqVal, heq]
  rw [hvalfun]
  cases v with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ :=
        LimitStage.valData_some_inl E G C j w p hmem
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have hredfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) z) =
          (fun z => (z (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) -
            op.value (fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))) := by
        funext z
        have e1 : eqValAt E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) z =
            ((z (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))) -
              match h : valDataEq E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => z (posBlock E G C
                    ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inl E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hredfun]
      have htup : AnalyticAt ℝ
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))
          (LimitStage.limFull E G C) := by
        apply AnalyticAt.pi
        intro l
        exact (ContinuousLinearMap.proj (posBlock E G C
          ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticAt _
      have hmemBall : (fun l : Fin ar => (LimitStage.limFull E G C) (posBlock E G C
          ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) ∈
          Metric.ball op.center (2 * op.radius) :=
        eqVal_blocksMem_inl E G C j w p hmem ar op args hsome har
      have hop : AnalyticAt ℝ op.value
          ((fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))
            (LimitStage.limFull E G C)) :=
        op.analytic _ hmemBall
      have hcomp : AnalyticAt ℝ (op.value ∘ (fun z : Blueprint.Space
          ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)))
          (LimitStage.limFull E G C) :=
        hop.comp_of_eq htup rfl
      have hproj : AnalyticAt ℝ
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            z (posVal E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)))
          (LimitStage.limFull E G C) :=
        (ContinuousLinearMap.proj (posVal E G C
          (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticAt _
      exact hproj.sub hcomp
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsome⟩ :=
        LimitStage.valData_some_inr E G C j w p hmem
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have hredfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) z) =
          (fun z => (z (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) -
            op.value (fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))) := by
        funext z
        have e1 : eqValAt E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) z =
            ((z (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))) -
              match h : valDataMg E G C j w p with
              | some ⟨ar', op', args'⟩ =>
                  op'.value (fun l => z (posBlock E G C
                    ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast (LimitStage.arityV_eq_inr E G C j w p hmem ar' op' args' h).symm l⟩))
              | none => 0) := rfl
        rw [e1]
        split
        next ar' op' args' h =>
          have hEq : (some ⟨ar', op', args'⟩ : Option (Σ ar : ℕ,
              Blueprint.BoundedAnalyticOperation ar ×
              (Fin ar → Blueprint.TerminalExpression (RpowElim.Q_rpow E G C)))) =
              some ⟨ar, op, args⟩ := h.symm.trans hsome
          cases hEq
          rfl
        next h =>
          simp [hsome] at h
      rw [hredfun]
      have htup : AnalyticAt ℝ
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))
          (LimitStage.limFull E G C) := by
        apply AnalyticAt.pi
        intro l
        exact (ContinuousLinearMap.proj (posBlock E G C
          ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩) :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticAt _
      have hmemBall : (fun l : Fin ar => (LimitStage.limFull E G C) (posBlock E G C
          ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)) ∈
          Metric.ball op.center (2 * op.radius) :=
        eqVal_blocksMem_inr E G C j w p hmem ar op args hsome har
      have hop : AnalyticAt ℝ op.value
          ((fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩))
            (LimitStage.limFull E G C)) :=
        op.analytic _ hmemBall
      have hcomp : AnalyticAt ℝ (op.value ∘ (fun z : Blueprint.Space
          ((a + n + extra) + addC_full2 E G C) =>
            fun l : Fin ar => z (posBlock E G C
              ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩, Fin.cast har.symm l⟩)))
          (LimitStage.limFull E G C) :=
        hop.comp_of_eq htup rfl
      have hproj : AnalyticAt ℝ
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            z (posVal E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)))
          (LimitStage.limFull E G C) :=
        (ContinuousLinearMap.proj (posVal E G C
          (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) :
          Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticAt _
      exact hproj.sub hcomp

/-- Stage-2 limit projects to the original limit on old coordinates. -/
private theorem limFull_base_eq :
    (fun i : Fin (a + n + extra) =>
      (LimitStage.limFull E G C) (Fin.castAdd (addC_full2 E G C) i)) =
      C.originalLimit :=
  funext (limFull_old E G C)

/-- The stage-2 limit lies in the block-regularity ambient when the original
limit satisfies the base predicate. This isolates the exact missing
hypothesis for boundary corners: `BaseM` is open, so limits of base points
need not lie in it. -/
private theorem limFull_mem_ambientBlockReg
    (hM : JetReduction.BaseM E G C C.originalLimit) :
    LimitStage.limFull E G C ∈ ambientBlockReg E G C := by
  have hbase : (fun i : Fin (a + n + extra) =>
      (LimitStage.limFull E G C) (Fin.castAdd (addC_full2 E G C) i)) =
      C.originalLimit :=
    funext (limFull_old E G C)
  simp only [ambientBlockReg, oldPartBase, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_preimage, Set.mem_setOf_eq]
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · rw [hbase]
    exact valArgV_regular E G C s.1 s.2 C.originalLimit hM
  · rw [hbase]
    exact hM
  · rw [hbase]
    exact hM

/-- Block equations are analytic at the stage-2 limit under the base
hypothesis (conditional version; the unconditional stump needs the missing
`BaseM` hypothesis above). -/
private theorem eqBlock_analyticAt_limFull_of_baseM
    (hM : JetReduction.BaseM E G C C.originalLimit) :
    AnalyticAt ℝ (eqBlock E G C) (LimitStage.limFull E G C) :=
  (eqBlock_analyticOnNhd E G C) _
    (limFull_mem_ambientBlockReg E G C hM)

/- Unconditional block limit-analyticity would need `BaseM` at a
possibly-boundary original limit; see `eqBlock_analyticAt_limFull_of_baseM`. -/

/-- Combined graph equation is analytic at the stage-2 limit under the base
hypothesis. -/
private theorem graphEquation_analyticAt_limFull_of_baseM
    (hM : JetReduction.BaseM E G C C.originalLimit) :
    AnalyticAt ℝ (graphEquation E G C) (LimitStage.limFull E G C) := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun b => ?_) (fun r => ?_) i
  · have h : AnalyticAt ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        eqBranch E G C z b) (LimitStage.limFull E G C) :=
      analyticAt_pi_iff.mp (eqBranch_analyticAt_limFull E G C) b
    have heq : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        graphEquation E G C z (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          eqBranch E G C z b) := by
      funext z
      simp only [graphEquation, Fin.append_left]
    rw [heq]
    exact h
  · refine Fin.addCases (fun k => ?_) (fun s => ?_) r
    · have h : AnalyticAt ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          eqRoot E G C z k) (LimitStage.limFull E G C) :=
        analyticAt_pi_iff.mp (eqRoot_analyticAt_limFull E G C) k
      have heq : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          graphEquation E G C z (Fin.natAdd (branchAdded E G C)
            (Fin.castAdd (atotV E G C + vtot E G C) k))) =
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            eqRoot E G C z k) := by
        funext z
        simp only [graphEquation, Fin.append_right, Fin.append_left]
      rw [heq]
      exact h
    · refine Fin.addCases (fun b => ?_) (fun t => ?_) s
      · have h : AnalyticAt ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            eqBlock E G C z b) (LimitStage.limFull E G C) :=
          analyticAt_pi_iff.mp (eqBlock_analyticAt_limFull_of_baseM E G C hM) b
        have heq : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            graphEquation E G C z (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))) =
            (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              eqBlock E G C z b) := by
          funext z
          simp only [graphEquation, Fin.append_right, Fin.append_right,
            Fin.append_left]
        rw [heq]
        exact h
      · have h : AnalyticAt ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            eqVal E G C z t) (LimitStage.limFull E G C) :=
          analyticAt_pi_iff.mp (eqVal_analyticAt_limFull E G C) t
        have heq : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            graphEquation E G C z (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))) =
            (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              eqVal E G C z t) := by
          funext z
          simp only [graphEquation, Fin.append_right, Fin.append_right,
            Fin.append_right]
        rw [heq]
        exact h

/-- Common quotient neighborhood (finite intersections of quotient `W`s). -/
noncomputable def liftedNeighborhood : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  (⋂ j : Fin m, ⋂ w : JetWord G, (jetQuotEq E G C j w).2.2) ∩
    (⋂ j : Fin S.marginCount, ⋂ w : JetWord G, (jetQuotMg E G C j w).2.2)

/-! ## Public assembly interface.

The limit, convergence, quotient and base facts the assembly graph needs.
Each proof cites the private development above; only these statements are
imported elsewhere. -/

/-- Subsequence points satisfy the base predicate. -/
theorem seqBaseM_public (q : ℕ) :
    JetReduction.BaseM E G C (sequence (C.subsequence q)) :=
  seqBaseM_full E G C q

/-- The fixed refinement is strictly monotone. -/
theorem limPhi_mono_public : StrictMono (LimitStage.limPhi E G C) :=
  LimitStage.limPhi_mono E G C

/-- Stage-2 lifts converge to the full limit along the fixed refinement. -/
theorem liftM_full2_converges_public :
    Tendsto (fun q => liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C q)))) atTop
      (𝓝 (LimitStage.limFull E G C)) :=
  LimitStage.liftM_full2_converges E G C

/-- The graph base is open. -/
theorem graphBase_open_public : IsOpen (graphBase E G C) :=
  graphBase_open E G C

/-- Base points satisfy the base predicate. -/
theorem graphBase_mem_public (x : Blueprint.Space (a + n + extra))
    (hx : x ∈ graphBase E G C) :
    JetReduction.BaseM E G C x :=
  graphBase_mem E G C x hx

/-- Graph branches are analytic on the base. -/
theorem graphBranch_analyticOnNhd_public :
    AnalyticOnNhd ℝ (graphBranch E G C) { x | JetReduction.BaseM E G C x } :=
  graphBranch_analyticOnNhd E G C

/-- Stage-2 limits preserve old coordinates. -/
theorem limFull_old_public (i : Fin (a + n + extra)) :
    (LimitStage.limFull E G C) (Fin.castAdd (addC_full2 E G C) i) =
      C.originalLimit i :=
  limFull_old E G C i

/-- Stage-2 limits expose branch coordinates. -/
theorem limFull_branch_public (b : Fin (branchAdded E G C)) :
    (LimitStage.limFull E G C) (posBranch E G C b) =
      (LimitStage.limBranch E G C) b :=
  limFull_branch E G C b

/-- Branch equations are analytic at the stage-2 limit. -/
theorem eqBranch_analyticAt_limFull_public :
    AnalyticAt ℝ (eqBranch E G C) (LimitStage.limFull E G C) :=
  eqBranch_analyticAt_limFull E G C

/-- Root equations are analytic at the stage-2 limit. -/
theorem eqRoot_analyticAt_limFull_public :
    AnalyticAt ℝ (eqRoot E G C) (LimitStage.limFull E G C) :=
  eqRoot_analyticAt_limFull E G C

/-- Value equations are analytic at the stage-2 limit. -/
theorem eqVal_analyticAt_limFull_public :
    AnalyticAt ℝ (eqVal E G C) (LimitStage.limFull E G C) :=
  eqVal_analyticAt_limFull E G C

/-- Fully eliminated equation evals equal old big jets on the base. -/
theorem jetExprEqFull2_eval_public (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprEqFull2 E G C j w hw).eval (liftM_full2 E G C x) =
      Blueprint.independentJet w (fun y => S.equation (S.original extra y) j) x :=
  jetExprEqFull2_eval E G C j w hw x hM

/-- Fully eliminated margin evals equal old big jets on the base. -/
theorem jetExprMgFull2_eval_public (j : Fin S.marginCount)
    (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprMgFull2 E G C j w hw).eval (liftM_full2 E G C x) =
      Blueprint.independentJet w (fun y => S.margin j (S.original extra y)) x :=
  jetExprMgFull2_eval E G C j w hw x hM

/-- Fully eliminated equation jets stay regular on the base. -/
theorem jetExprEqFull2_regular_public (j : Fin m) (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprEqFull2 E G C j w hw).RegularAt (liftM_full2 E G C x) :=
  jetExprEqFull2_regular E G C j w hw x hM

/-- Fully eliminated margin jets stay regular on the base. -/
theorem jetExprMgFull2_regular_public (j : Fin S.marginCount)
    (w : List (Fin (a + n + extra)))
    (hw : w.length ≤ G.demandOrder) (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    (jetExprMgFull2 E G C j w hw).RegularAt (liftM_full2 E G C x) :=
  jetExprMgFull2_regular E G C j w hw x hM

/-- Chosen equation-jet quotient data. -/
theorem jetQuotEq_spec (j : Fin m) (w : JetWord G) :
    AnalyticAt ℝ (jetQuotEq E G C j w).1 (LimitStage.limFull E G C) ∧
    AnalyticAt ℝ (jetQuotEq E G C j w).2.1 (LimitStage.limFull E G C) ∧
    IsOpen (jetQuotEq E G C j w).2.2 ∧
    LimitStage.limFull E G C ∈ (jetQuotEq E G C j w).2.2 ∧
    ∀ x : Blueprint.Space (a + n + extra),
      JetReduction.BaseM E G C x →
      liftM_full2 E G C x ∈ (jetQuotEq E G C j w).2.2 →
      (jetExprEqFull2 E G C j w.1 (wLenProof G w.2)).RegularAt
        (liftM_full2 E G C x) →
      ((jetExprEqFull2 E G C j w.1 (wLenProof G w.2)).eval
        (liftM_full2 E G C x) =
        (jetQuotEq E G C j w).1 (liftM_full2 E G C x) /
          (jetQuotEq E G C j w).2.1 (liftM_full2 E G C x) ∧
        (jetQuotEq E G C j w).2.1 (liftM_full2 E G C x) ≠ 0) :=
  Classical.choose_spec (jetQuotEq_exists E G C j w)

/-- Chosen margin-jet quotient data. -/
theorem jetQuotMg_spec (j : Fin S.marginCount) (w : JetWord G) :
    AnalyticAt ℝ (jetQuotMg E G C j w).1 (LimitStage.limFull E G C) ∧
    AnalyticAt ℝ (jetQuotMg E G C j w).2.1 (LimitStage.limFull E G C) ∧
    IsOpen (jetQuotMg E G C j w).2.2 ∧
    LimitStage.limFull E G C ∈ (jetQuotMg E G C j w).2.2 ∧
    ∀ x : Blueprint.Space (a + n + extra),
      JetReduction.BaseM E G C x →
      liftM_full2 E G C x ∈ (jetQuotMg E G C j w).2.2 →
      (jetExprMgFull2 E G C j w.1 (wLenProof G w.2)).RegularAt
        (liftM_full2 E G C x) →
      ((jetExprMgFull2 E G C j w.1 (wLenProof G w.2)).eval
        (liftM_full2 E G C x) =
        (jetQuotMg E G C j w).1 (liftM_full2 E G C x) /
          (jetQuotMg E G C j w).2.1 (liftM_full2 E G C x) ∧
        (jetQuotMg E G C j w).2.1 (liftM_full2 E G C x) ≠ 0) :=
  Classical.choose_spec (jetQuotMg_exists E G C j w)

/-- Chosen block-argument quotient data. -/
theorem blockQuot_spec (s : BlockIdx E G C) :
    AnalyticAt ℝ (blockQuot E G C s).1 (LimitStage.limFull E G C) ∧
    AnalyticAt ℝ (blockQuot E G C s).2.1 (LimitStage.limFull E G C) ∧
    IsOpen (blockQuot E G C s).2.2 ∧
    LimitStage.limFull E G C ∈ (blockQuot E G C s).2.2 ∧
    ∀ x : Blueprint.Space (a + n + extra),
      JetReduction.BaseM E G C x →
      liftM_full2 E G C x ∈ (blockQuot E G C s).2.2 →
      ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x) =
        (blockQuot E G C s).1 (liftM_full2 E G C x) /
          (blockQuot E G C s).2.1 (liftM_full2 E G C x) ∧
        (blockQuot E G C s).2.1 (liftM_full2 E G C x) ≠ 0) :=
  Classical.choose_spec (blockQuot_exists E G C s)

/-- Quotient quadruple type (triple plus analyticity domain). -/
abbrev QuotQuad : Type :=
  QuotTriple E G C × Set (Blueprint.Space ((a + n + extra) + addC_full2 E G C))

/-- Block-argument quotients with an explicit analyticity domain,
repackaged for clean choice. -/
private theorem blockQuotDom_exists (s : BlockIdx E G C) :
    ∃ t : QuotQuad E G C,
      AnalyticOnNhd ℝ t.1.1 t.2 ∧ AnalyticOnNhd ℝ t.1.2.1 t.2 ∧
      LimitStage.limFull E G C ∈ t.2 ∧ IsOpen t.2 ∧
      IsOpen t.1.2.2 ∧ LimitStage.limFull E G C ∈ t.1.2.2 ∧
      (∀ x : Blueprint.Space (a + n + extra),
        JetReduction.BaseM E G C x →
        liftM_full2 E G C x ∈ t.1.2.2 →
        ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x) =
          t.1.1 (liftM_full2 E G C x) / t.1.2.1 (liftM_full2 E G C x) ∧
          t.1.2.1 (liftM_full2 E G C x) ≠ 0)) ∧
      ∀ z₁ z₂ : Blueprint.Space ((a + n + extra) + addC_full2 E G C),
        (∀ j ∈ embRangeFin E G C ∪ deepValFin E G C (valDepth E G C s.1),
          z₁ j = z₂ j) →
        t.1.1 z₁ = t.1.1 z₂ ∧ t.1.2.1 z₁ = t.1.2.1 z₂ := by
  obtain ⟨num, den, W, U', hnumOn, hdenOn, hU'mem, hU'open, hWO, hWM, hID, hAgree⟩ :=
    QuotientStage.blockQuotientDom E G C s.1 s.2
  exact ⟨⟨⟨num, den, W⟩, U'⟩, hnumOn, hdenOn, hU'mem, hU'open, hWO, hWM, hID, hAgree⟩

/-- Chosen block-argument quotient data with analyticity domain. -/
noncomputable def blockQuotDom (s : BlockIdx E G C) : QuotQuad E G C :=
  Classical.choose (blockQuotDom_exists E G C s)

/-- Chosen block quotient domain data. -/
theorem blockQuotDom_spec (s : BlockIdx E G C) :
    AnalyticOnNhd ℝ (blockQuotDom E G C s).1.1 (blockQuotDom E G C s).2 ∧
    AnalyticOnNhd ℝ (blockQuotDom E G C s).1.2.1 (blockQuotDom E G C s).2 ∧
    LimitStage.limFull E G C ∈ (blockQuotDom E G C s).2 ∧
    IsOpen (blockQuotDom E G C s).2 ∧
    IsOpen (blockQuotDom E G C s).1.2.2 ∧
    LimitStage.limFull E G C ∈ (blockQuotDom E G C s).1.2.2 ∧
    (∀ x : Blueprint.Space (a + n + extra),
      JetReduction.BaseM E G C x →
      liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2 →
      ((valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x) =
        (blockQuotDom E G C s).1.1 (liftM_full2 E G C x) /
          (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x) ∧
        (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x) ≠ 0)) ∧
    ∀ z₁ z₂ : Blueprint.Space ((a + n + extra) + addC_full2 E G C),
      (∀ j ∈ embRangeFin E G C ∪ deepValFin E G C (valDepth E G C s.1),
        z₁ j = z₂ j) →
      (blockQuotDom E G C s).1.1 z₁ = (blockQuotDom E G C s).1.1 z₂ ∧
        (blockQuotDom E G C s).1.2.1 z₁ = (blockQuotDom E G C s).1.2.1 z₂ :=
  Classical.choose_spec (blockQuotDom_exists E G C s)

/-- Stage-2 lifts expose blocks at block positions. -/
theorem liftM_posBlock_public (x : Blueprint.Space (a + n + extra))
    (s : BlockIdx E G C) :
    liftM_full2 E G C x (posBlock E G C s) =
      analyticValsV E G C x (occBlockV E G C s.1 s.2) :=
  liftM_posBlock E G C x s

/-- Value-stage block agreement. -/
theorem analyticValsV_block_public (x : Blueprint.Space (a + n + extra))
    (v : ValIdx E G C) (l : Fin (arityV E G C v)) :
    analyticValsV E G C x (occBlockV E G C v l) =
      ((valArgV E G C v l).eval (RpowElim.liftM_rpow E G C x)) :=
  analyticValsV_block E G C x v l

/-- Stage-2 lifts lie in the graph ambient over the base. -/
theorem liftM_mem_graphAmbient_public (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    liftM_full2 E G C x ∈ graphAmbient E G C :=
  liftM_mem_graphAmbient E G C x hM

/-- Branch equations vanish at lifts on the base. -/
theorem eqBranch_tied_public (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    eqBranch E G C (liftM_full2 E G C x) = 0 :=
  eqBranch_tied E G C x hM

/-- Root equations vanish at lifts on the base. -/
theorem eqRoot_tied_public (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    eqRoot E G C (liftM_full2 E G C x) = 0 :=
  eqRoot_tied E G C x hM

/-- Value equations vanish at lifts on the base. -/
theorem eqVal_tied_public (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x) :
    eqVal E G C (liftM_full2 E G C x) = 0 :=
  eqVal_tied E G C x hM

/-- The graph ambient is open. -/
theorem graphAmbient_open_public : IsOpen (graphAmbient E G C) :=
  graphAmbient_open E G C

/-- Branch equations are analytic on the branch ambient. -/
theorem eqBranch_analyticOnNhd_public :
    AnalyticOnNhd ℝ (eqBranch E G C) (ambientBranch E G C) :=
  eqBranch_analyticOnNhd E G C

/-- Root equations are analytic everywhere. -/
theorem eqRoot_analyticOnNhd_public :
    AnalyticOnNhd ℝ (eqRoot E G C) Set.univ :=
  eqRoot_analyticOnNhd E G C

/-- Value equations are analytic on the value-ball ambient. -/
theorem eqVal_analyticOnNhd_public :
    AnalyticOnNhd ℝ (eqVal E G C) (ambientValBall E G C) :=
  eqVal_analyticOnNhd E G C

/-- A differentiable function constant on coordinate-agreement classes has
vanishing derivative in agreement-vanishing directions (curve argument). -/
private theorem fderiv_agree_vanish {D : ℕ} (f : Blueprint.Space D → ℝ)
    (S : Finset (Fin D)) (z₀ : Blueprint.Space D) (v : Blueprint.Space D)
    (hagree : ∀ z₁ z₂ : Blueprint.Space D,
      (∀ j ∈ S, z₁ j = z₂ j) → f z₁ = f z₂)
    (hdiff : DifferentiableAt ℝ f z₀)
    (hvan : ∀ j ∈ S, v j = 0) :
    fderiv ℝ f z₀ v = 0 := by
  have hconst : ∀ t : ℝ, f (z₀ + t • v) = f z₀ := by
    intro t
    apply hagree
    intro j hj
    simp only [Pi.add_apply, Pi.smul_apply, hvan j hj, smul_zero, add_zero]
  have hc : HasFDerivAt (fun t : ℝ => z₀ + t • v)
      (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight v) (0 : ℝ) :=
    (hasFDerivAt_const z₀ (0 : ℝ)).add ((hasFDerivAt_id (0 : ℝ)).smul_const v)
  have hfd : HasFDerivAt f (fderiv ℝ f z₀)
      ((fun t : ℝ => z₀ + t • v) 0) := by
    rw [show (fun t : ℝ => z₀ + t • v) 0 = z₀ from by simp]
    exact hdiff.hasFDerivAt
  have hcomp := hfd.comp (0 : ℝ) hc
  have hfun : (f ∘ fun t : ℝ => z₀ + t • v) = fun _ => f z₀ :=
    funext hconst
  rw [hfun] at hcomp
  have heq := hcomp.unique (hasFDerivAt_const (f z₀) (0 : ℝ))
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at h1
  have hval : ((0 : ℝ →L[ℝ] Blueprint.Space D) +
      (ContinuousLinearMap.id ℝ ℝ).smulRight v) 1 = v := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
      zero_add, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul]
  rw [hval] at h1
  exact h1

/-- Old-plus-adjoined zero padding as a continuous linear map. -/
noncomputable def append0CLM : (Blueprint.Space (addC_full2 E G C) →L[ℝ]
    Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun _ : Fin (a + n + extra) =>
      (0 : Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ))
    (fun j : Fin (addC_full2 E G C) => ContinuousLinearMap.proj j))

/-- Zero padding agrees with appending zero on the old block. -/
private theorem append0CLM_left (w : Blueprint.Space (addC_full2 E G C))
    (i : Fin (a + n + extra)) :
    append0CLM E G C w (Fin.castAdd (addC_full2 E G C) i) = 0 := by
  simp only [append0CLM, ContinuousLinearMap.pi_apply, Fin.addCases_left,
    ContinuousLinearMap.zero_apply]

/-- Zero padding agrees with the direction on the adjoined block. -/
private theorem append0CLM_right (w : Blueprint.Space (addC_full2 E G C))
    (j : Fin (addC_full2 E G C)) :
    append0CLM E G C w (Fin.natAdd (a + n + extra) j) = w j := by
  simp only [append0CLM, ContinuousLinearMap.pi_apply, Fin.addCases_right,
    ContinuousLinearMap.proj_apply]

/-- Cleared block equation (limit-analytic form; definitionally the limit
graph's equation, restated here so the derivative construction sees every
ingredient). -/
noncomputable def clearedBlockEqC (s : BlockIdx E G C)
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) : ℝ :=
  z (posBlock E G C s) * (blockQuotDom E G C s).1.2.1 z -
    (blockQuotDom E G C s).1.1 z

/-- Block equations over all block slots (limit-analytic form). -/
noncomputable def limitBlockEqC
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (atotV E G C) :=
  fun b =>
    let s := (Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b
    clearedBlockEqC E G C s z

/-- Combined limit equation (limit-analytic form). -/
noncomputable def limitEquationC
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (addC_full2 E G C) :=
  Fin.append (eqBranch E G C z)
    (Fin.append (eqRoot E G C z)
      (Fin.append (limitBlockEqC E G C z) (eqVal E G C z)))

/-- Cleared block row derivative at a lift: denominator-scaled unit
diagonal plus quotient-derivative corrections through zero padding. -/
noncomputable def clearedBlockRowOf (x : Blueprint.Space (a + n + extra))
    (s : BlockIdx E G C) : (Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ) :=
  (liftM_full2 E G C x (posBlock E G C s)) •
      (fderiv ℝ (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x)).comp
        (append0CLM E G C) +
    ((blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x)) •
      (ContinuousLinearMap.proj (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
          (occBlockV E G C s.1 s.2))))) -
    (fderiv ℝ (blockQuotDom E G C s).1.1 (liftM_full2 E G C x)).comp
      (append0CLM E G C)

/-- Cleared block rows have their explicit derivative at the branch point. -/
private theorem clearedBlockRow_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (s : BlockIdx E G C)
    (hU : liftM_full2 E G C x ∈ (blockQuotDom E G C s).2) :
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
        clearedBlockEqC E G C s (Fin.append x y))
      (clearedBlockRowOf E G C x s) (graphBranch E G C x) := by
  have hpos0 : posBlock E G C s = Fin.natAdd (a + n + extra)
      (Fin.natAdd (branchAdded E G C) (Fin.natAdd (RpowElim.rd E G C)
        (Fin.castAdd (vtot E G C) (occBlockV E G C s.1 s.2)))) := rfl
  have hAfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
      (Fin.append x y) (posBlock E G C s)) =
      (fun y : Blueprint.Space (addC_full2 E G C) =>
        y (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
            (occBlockV E G C s.1 s.2))))) := by
    funext y
    rw [hpos0, Fin.append_right]
  have hA : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
      (Fin.append x y) (posBlock E G C s))
      (ContinuousLinearMap.proj (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
          (occBlockV E G C s.1 s.2)))) :
        Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ)
      (graphBranch E G C x) := by
    rw [hAfun]
    exact ((ContinuousLinearMap.proj (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
        (occBlockV E G C s.1 s.2)))) :
      Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ)).hasFDerivAt
  have hnumAt : AnalyticAt ℝ (blockQuotDom E G C s).1.1
      (liftM_full2 E G C x) :=
    (blockQuotDom_spec E G C s).1 _ hU
  have hdenAt : AnalyticAt ℝ (blockQuotDom E G C s).1.2.1
      (liftM_full2 E G C x) :=
    (blockQuotDom_spec E G C s).2.1 _ hU
  have hnum : HasFDerivAt (blockQuotDom E G C s).1.1
      (fderiv ℝ (blockQuotDom E G C s).1.1 (liftM_full2 E G C x))
      ((fun y : Blueprint.Space (addC_full2 E G C) => Fin.append x y)
        (graphBranch E G C x)) :=
    hnumAt.differentiableAt.hasFDerivAt
  have hden : HasFDerivAt (blockQuotDom E G C s).1.2.1
      (fderiv ℝ (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x))
      ((fun y : Blueprint.Space (addC_full2 E G C) => Fin.append x y)
        (graphBranch E G C x)) :=
    hdenAt.differentiableAt.hasFDerivAt
  have hg_eq : (fun y : Blueprint.Space (addC_full2 E G C) => Fin.append x y) =
      (fun y => append0CLM E G C y +
        Fin.append x (0 : Blueprint.Space (addC_full2 E G C))) := by
    funext y i
    obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (addC_full2 E G C),
        finSumFinEquiv t = i :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    cases t with
    | inl o =>
        have hi : i = Fin.castAdd (addC_full2 E G C) o := by
          rw [← ht]
          exact finSumFinEquiv_apply_left _
        rw [hi, Fin.append_left, Pi.add_apply, append0CLM_left,
          Fin.append_left, zero_add]
    | inr j =>
        have hi : i = Fin.natAdd (a + n + extra) j := by
          rw [← ht]
          exact finSumFinEquiv_apply_right _
        rw [hi, Fin.append_right, Pi.add_apply, append0CLM_right,
          Fin.append_right, Pi.zero_apply, add_zero]
  have Hg : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
      Fin.append x y) (append0CLM E G C) (graphBranch E G C x) := by
    rw [hg_eq]
    have h := (append0CLM E G C).hasFDerivAt.add
      (hasFDerivAt_const (Fin.append x (0 : Blueprint.Space (addC_full2 E G C)))
        (graphBranch E G C x))
    rw [add_zero] at h
    exact h
  have hBden : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
      (blockQuotDom E G C s).1.2.1 (Fin.append x y))
      ((fderiv ℝ (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x)).comp
        (append0CLM E G C)) (graphBranch E G C x) :=
    hden.comp _ Hg
  have hBnum : HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
      (blockQuotDom E G C s).1.1 (Fin.append x y))
      ((fderiv ℝ (blockQuotDom E G C s).1.1 (liftM_full2 E G C x)).comp
        (append0CLM E G C)) (graphBranch E G C x) :=
    hnum.comp _ Hg
  have hmul := hA.mul hBden
  have hsub := hmul.sub hBnum
  have hF : (fun y : Blueprint.Space (addC_full2 E G C) =>
      clearedBlockEqC E G C s (Fin.append x y)) =
      (fun y => (Fin.append x y) (posBlock E G C s) *
        (blockQuotDom E G C s).1.2.1 (Fin.append x y) -
        (blockQuotDom E G C s).1.1 (Fin.append x y)) := rfl
  rw [hF]
  exact hsub

/-- Limit full row: branch, root and value rows are reused; block rows
are the cleared quotient rows. -/
noncomputable def limitFullRow (x : Blueprint.Space (a + n + extra)) :
    Fin (addC_full2 E G C) → (Blueprint.Space (addC_full2 E G C) →L[ℝ] ℝ) :=
  Fin.addCases (fun b => branchRowOf E G C x b)
    (Fin.addCases (fun k => rootRow E G C x k)
      (Fin.addCases (fun b => clearedBlockRowOf E G C x
        ((Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b))
        (fun t => valRow E G C x ((Fintype.equivFin (ValIdx E G C)).symm t))))

/-- Limit full derivative. -/
noncomputable def limitFullDeriv (x : Blueprint.Space (a + n + extra)) :
    (Blueprint.Space (addC_full2 E G C) →L[ℝ]
      Blueprint.Space (addC_full2 E G C)) :=
  ContinuousLinearMap.pi (limitFullRow E G C x)

/-- Every limit full-row coordinate has the block derivative. -/
private theorem limitFullRow_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hU : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).2)
    (i : Fin (addC_full2 E G C)) :
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
        limitEquationC E G C (Fin.append x y) i)
      ((ContinuousLinearMap.proj i).comp (limitFullDeriv E G C x))
      (graphBranch E G C x) := by
  refine Fin.addCases (fun b => ?_) (fun r => ?_) i
  · have hD : (ContinuousLinearMap.proj
        (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)).comp
        (limitFullDeriv E G C x) = branchRowOf E G C x b := by
      simp only [limitFullDeriv, ContinuousLinearMap.proj_pi, limitFullRow,
        Fin.addCases_left]
    have hfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
        limitEquationC E G C (Fin.append x y)
          (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
        (fun y => graphEquation E G C (Fin.append x y)
          (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) := by
      funext y
      simp only [limitEquationC, graphEquation, Fin.append_left]
    rw [hD, hfun]
    exact branchRow_hasFDerivAt E G C x hM b
  · refine Fin.addCases (fun k => ?_) (fun s => ?_) r
    · have hD : (ContinuousLinearMap.proj
          (Fin.natAdd (branchAdded E G C)
            (Fin.castAdd (atotV E G C + vtot E G C) k))).comp
          (limitFullDeriv E G C x) = rootRow E G C x k := by
        simp only [limitFullDeriv, ContinuousLinearMap.proj_pi, limitFullRow,
          Fin.addCases_right, Fin.addCases_left]
      have hfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
          limitEquationC E G C (Fin.append x y)
            (Fin.natAdd (branchAdded E G C)
              (Fin.castAdd (atotV E G C + vtot E G C) k))) =
          (fun y => graphEquation E G C (Fin.append x y)
            (Fin.natAdd (branchAdded E G C)
              (Fin.castAdd (atotV E G C + vtot E G C) k))) := by
        funext y
        simp only [limitEquationC, graphEquation, Fin.append_right,
          Fin.append_left]
      rw [hD, hfun]
      exact rootRow_hasFDerivAt E G C x k
    · refine Fin.addCases (fun b => ?_) (fun t => ?_) s
      · have hD : (ContinuousLinearMap.proj
            (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))).comp
            (limitFullDeriv E G C x) = clearedBlockRowOf E G C x
              ((Fintype.equivFin (Σ v : ValIdx E G C,
                Fin (arityV E G C v))).symm b) := by
          simp only [limitFullDeriv, ContinuousLinearMap.proj_pi, limitFullRow,
            Fin.addCases_right, Fin.addCases_right]
          exact Fin.addCases_left b
        have hfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
            limitEquationC E G C (Fin.append x y)
              (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C)
                  (Fin.castAdd (vtot E G C) b)))) =
            (fun y => clearedBlockEqC E G C
              ((Fintype.equivFin (Σ v : ValIdx E G C,
                Fin (arityV E G C v))).symm b) (Fin.append x y)) := by
          funext y
          simp only [limitEquationC, limitBlockEqC, clearedBlockEqC,
            Fin.append_right, Fin.append_left]
        rw [hD, hfun]
        exact clearedBlockRow_hasFDerivAt E G C x
          ((Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b)
          (hU _)
      · have hvt : valSlot E G C
            ((Fintype.equivFin (ValIdx E G C)).symm t) = t := by
          show (Fintype.equivFin (ValIdx E G C))
            ((Fintype.equivFin (ValIdx E G C)).symm t) = t
          exact Equiv.apply_symm_apply _ _
        have hD : (ContinuousLinearMap.proj
            (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))).comp
            (limitFullDeriv E G C x) =
            valRow E G C x ((Fintype.equivFin (ValIdx E G C)).symm t) := by
          simp only [limitFullDeriv, ContinuousLinearMap.proj_pi, limitFullRow,
            Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
        have hfun : (fun y : Blueprint.Space (addC_full2 E G C) =>
            limitEquationC E G C (Fin.append x y)
              (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C)
                  (Fin.natAdd (atotV E G C) t)))) =
            (fun y => graphEquation E G C (Fin.append x y)
              (Fin.natAdd (branchAdded E G C)
                (Fin.natAdd (RpowElim.rd E G C)
                  (Fin.natAdd (atotV E G C) t)))) := by
          funext y
          simp only [limitEquationC, graphEquation, Fin.append_right]
        rw [hD, hfun]
        have H := valRow_hasFDerivAt E G C x hM
          ((Fintype.equivFin (ValIdx E G C)).symm t)
        rw [hvt] at H
        exact H

/-- The limit equation has the limit full derivative at the branch point. -/
private theorem limit_hasFDerivAt (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hU : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).2) :
    HasFDerivAt (fun y : Blueprint.Space (addC_full2 E G C) =>
      limitEquationC E G C (Fin.append x y))
      (limitFullDeriv E G C x) (graphBranch E G C x) :=
  hasFDerivAt_pi'.2 (limitFullRow_hasFDerivAt E G C x hM hU)

/-- The limit Fréchet derivative equals the limit full derivative. -/
private theorem limit_fderiv_eq (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hU : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).2) :
    fderiv ℝ (fun y : Blueprint.Space (addC_full2 E G C) =>
      limitEquationC E G C (Fin.append x y)) (graphBranch E G C x) =
      (limitFullDeriv E G C x : Blueprint.Space (addC_full2 E G C) →L[ℝ]
        Blueprint.Space (addC_full2 E G C)) :=
  (limit_hasFDerivAt E G C x hM hU).fderiv

/-- Limit branch takes commute with the limit derivative. -/
private theorem takeB_limitFullDeriv (x : Blueprint.Space (a + n + extra))
    (w : Blueprint.Space (addC_full2 E G C)) :
    takeBCLM E G C (limitFullDeriv E G C x w) =
      branchDerivCLM E G C x (takeBCLM E G C w) := by
  funext b
  simp only [takeBCLM_apply, limitFullDeriv, ContinuousLinearMap.pi_apply,
    limitFullRow, Fin.addCases_left, branchRowOf, branchDeriv_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- Limit branch takes agree on derivative-agreeing points. -/
private theorem takeB_inj_limit (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : limitFullDeriv E G C x u = limitFullDeriv E G C x v) :
    takeBCLM E G C u = takeBCLM E G C v := by
  have h1 := congrArg (takeBCLM E G C) huv
  rw [takeB_limitFullDeriv E G C x u, takeB_limitFullDeriv E G C x v] at h1
  exact (branchDeriv_bijective E G C x (fun j => (hM.1 j))).1 h1

/-- Limit root rows read the scaled root take minus the branch term. -/
private theorem D_root_app_limit (x : Blueprint.Space (a + n + extra))
    (w : Blueprint.Space (addC_full2 E G C)) (k : Fin (RpowElim.rd E G C)) :
    (limitFullDeriv E G C x w) (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k)) =
      ((RpowElim.rootB E G C k) •
        ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1))) *
        ((takeRCLM E G C w) k) - (rootDt E G C k w) := by
  simp only [limitFullDeriv, ContinuousLinearMap.pi_apply, limitFullRow,
    Fin.addCases_right, Fin.addCases_left, rootRow, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    takeRCLM_apply, smul_eq_mul]

/-- Limit root takes agree on derivative-agreeing points. -/
private theorem takeR_inj_limit (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : limitFullDeriv E G C x u = limitFullDeriv E G C x v)
    (hB : takeBCLM E G C u = takeBCLM E G C v) :
    takeRCLM E G C u = takeRCLM E G C v := by
  funext k
  have hk := congrFun huv (Fin.natAdd (branchAdded E G C)
    (Fin.castAdd (atotV E G C + vtot E G C) k))
  simp only [D_root_app_limit] at hk
  have hDt : rootDt E G C k u = rootDt E G C k v := by
    simp only [rootDt, sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hc : (RpowElim.rootBase E G C k = Fin.natAdd (a + n + extra) b)
    · rw [if_pos hc]
      simp only [ContinuousLinearMap.proj_apply]
      exact congrFun hB b
    · rw [if_neg hc]
      simp
  have hscale : (RpowElim.rootB E G C k) •
      ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1)) ≠ 0 :=
    ne_of_gt (rootScale_pos E G C x hM k)
  rw [hDt] at hk
  have hmul : ((RpowElim.rootB E G C k) •
      ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1))) *
      ((takeRCLM E G C u) k) =
      ((RpowElim.rootB E G C k) •
        ((RpowElim.rootVals E G C x k) ^ ((RpowElim.rootB E G C k) - 1))) *
        ((takeRCLM E G C v) k) := by
    linarith [hk]
  exact mul_left_cancel₀ hscale hmul

/-- Limit-derivative value rows land in value rows. -/
private theorem D_val_app_general_limit (x : Blueprint.Space (a + n + extra))
    (w : Blueprint.Space (addC_full2 E G C)) (v' : ValIdx E G C) :
    (limitFullDeriv E G C x w) (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C)
        (Fin.natAdd (atotV E G C) (valSlot E G C v')))) =
      valRow E G C x v' w := by
  have hvs : (Fintype.equivFin (ValIdx E G C)).symm (valSlot E G C v') = v' := by
    show (Fintype.equivFin (ValIdx E G C)).symm
      ((Fintype.equivFin (ValIdx E G C)) v') = v'
    exact Equiv.symm_apply_apply _ _
  simp only [limitFullDeriv, ContinuousLinearMap.pi_apply, limitFullRow,
    Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, hvs]

/-- Limit value takes agree on derivative-agreeing points. -/
private theorem takeV_inj_limit (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : limitFullDeriv E G C x u = limitFullDeriv E G C x v)
    (hBl : takeBlCLM E G C u = takeBlCLM E G C v) :
    takeVCLM E G C u = takeVCLM E G C v := by
  funext t
  obtain ⟨v', hv⟩ := valSlot_surjective E G C t
  rw [← hv]
  cases v' with
  | inl wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprEqRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
      have eD : ∀ d : Blueprint.Space (addC_full2 E G C),
          (limitFullDeriv E G C x d) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C)
                (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))))) =
          (takeVCLM E G C d) (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
            (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x)))
              (fun l : Fin ar => (takeBlCLM E G C d)
                (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l))) := by
        intro d
        have s1 := D_val_app_general_limit E G C x d (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
        rw [s1]
        have s2 := valRow_red_inl E G C x j w p hmem ar op args hsome har
        rw [s2]
        rfl
      have eDu := eD u
      have eDv := eD v
      have hDrow := congrFun huv (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C)
          (Fin.natAdd (atotV E G C)
            (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)))))
      rw [eDu, eDv] at hDrow
      have hDop : (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
          (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (takeBlCLM E G C u)
            (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l))) =
          (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (takeBlCLM E G C v)
            (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l))) := by
        congr 1
        funext l
        exact congrFun hBl _
      have htake : (takeVCLM E G C u) (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) =
          (takeVCLM E G C v) (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) := by
        linarith [hDrow, hDop]
      exact htake
  | inr wj =>
      obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
      obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
        (RpowElim.jetExprMgRpow E G C j w.1
          (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof G w.2)) p hmem
      have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
          E G C j w p = some ⟨ar, op, args⟩ :=
        _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
          E G C j w p ar op args hsubA
      have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
        LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
      have eD : ∀ d : Blueprint.Space (addC_full2 E G C),
          (limitFullDeriv E G C x d) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C)
              (Fin.natAdd (atotV E G C)
                (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))))) =
          (takeVCLM E G C d) (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
            (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
              (RpowElim.liftM_rpow E G C x)))
              (fun l : Fin ar => (takeBlCLM E G C d)
                (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                  (Fin.cast har.symm l))) := by
        intro d
        have s1 := D_val_app_general_limit E G C x d (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
        rw [s1]
        have s2 := valRow_red_inr E G C x j w p hmem ar op args hsome har
        rw [s2]
        rfl
      have eDu := eD u
      have eDv := eD v
      have hDrow := congrFun huv (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C)
          (Fin.natAdd (atotV E G C)
            (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)))))
      rw [eDu, eDv] at hDrow
      have hDop : (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
          (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (takeBlCLM E G C u)
            (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l))) =
          (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
            (RpowElim.liftM_rpow E G C x)))
          (fun l : Fin ar => (takeBlCLM E G C v)
            (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
              (Fin.cast har.symm l))) := by
        congr 1
        funext l
        exact congrFun hBl _
      have htake : (takeVCLM E G C u) (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) =
          (takeVCLM E G C v) (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) := by
        linarith [hDrow, hDop]
      exact htake

/-- Block slots round-trip through the finite index equivalence. -/
private theorem symm_occBlockV (s : BlockIdx E G C) :
    (Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm
      (occBlockV E G C s.1 s.2) = s := by
  cases s with
  | mk v l => simp only [occBlockV_apply, Equiv.symm_apply_apply]

/-- Limit projection onto a cleared block row. -/
private theorem limitProj_block_eq (x : Blueprint.Space (a + n + extra))
    (b : Fin (atotV E G C)) :
    ((ContinuousLinearMap.proj (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))).comp
      (limitFullDeriv E G C x)) =
      clearedBlockRowOf E G C x
        ((Fintype.equivFin (Σ v : ValIdx E G C,
          Fin (arityV E G C v))).symm b) := by
  simp only [limitFullDeriv, ContinuousLinearMap.proj_pi, limitFullRow,
    Fin.addCases_right, Fin.addCases_right]
  exact Fin.addCases_left b

/-- Limit-derivative cleared rows evaluate through quotient data. -/
private theorem D_cleared_app_limit (x : Blueprint.Space (a + n + extra))
    (w : Blueprint.Space (addC_full2 E G C)) (s : BlockIdx E G C) :
    (limitFullDeriv E G C x w) (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
        (occBlockV E G C s.1 s.2)))) =
      clearedBlockRowOf E G C x s w := by
  have h2 := limitProj_block_eq E G C x (occBlockV E G C s.1 s.2)
  have h3 : takeBlCLM E G C (limitFullDeriv E G C x w)
      (occBlockV E G C s.1 s.2) =
      clearedBlockRowOf E G C x s w := by
    have happ : takeBlCLM E G C (limitFullDeriv E G C x w)
        (occBlockV E G C s.1 s.2) =
        ((ContinuousLinearMap.proj (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
            (occBlockV E G C s.1 s.2))))).comp
          (limitFullDeriv E G C x)) w := rfl
    rw [happ, h2, symm_occBlockV]
  have htake : takeBlCLM E G C (limitFullDeriv E G C x w)
      (occBlockV E G C s.1 s.2) =
      (limitFullDeriv E G C x w) (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
          (occBlockV E G C s.1 s.2)))) := rfl
  rw [htake] at h3
  exact h3

/-- Cleared rows expand through quotient derivatives. -/
private theorem clearedRow_expand (x : Blueprint.Space (a + n + extra))
    (s : BlockIdx E G C) (w : Blueprint.Space (addC_full2 E G C)) :
    clearedBlockRowOf E G C x s w =
      liftM_full2 E G C x (posBlock E G C s) *
        (fderiv ℝ (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x))
          (append0CLM E G C w) +
      (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x) *
        w (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
            (occBlockV E G C s.1 s.2)))) -
      (fderiv ℝ (blockQuotDom E G C s).1.1 (liftM_full2 E G C x))
        (append0CLM E G C w) := by
  simp only [clearedBlockRowOf, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Direction differences vanish on the embedded range once branch and
root takes agree. -/
private theorem limitDir_emb_vanish (x : Blueprint.Space (a + n + extra))
    (u v : Blueprint.Space (addC_full2 E G C))
    (hB : takeBCLM E G C u = takeBCLM E G C v)
    (hR : takeRCLM E G C u = takeRCLM E G C v)
    (j : Fin ((a + n + extra) + addC_full2 E G C))
    (hj : j ∈ embRangeFin E G C) :
    (append0CLM E G C (u - v)) j = 0 := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C),
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (RpowElim.addC_rpow E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hs, embRpowFull2_inl, append0CLM_left]
  | inr e =>
      obtain ⟨u', hu⟩ : ∃ u : Fin (branchAdded E G C) ⊕ Fin (RpowElim.rd E G C),
          finSumFinEquiv u = e :=
        ⟨_, Equiv.apply_symm_apply _ _⟩
      cases u' with
      | inl b =>
          have he : e = Fin.castAdd (RpowElim.rd E G C) b := by
            rw [← hu]
            exact finSumFinEquiv_apply_left _
          have hs : s = Fin.natAdd (a + n + extra) e := by
            rw [← ht]
            exact finSumFinEquiv_apply_right _
          rw [hs, embRpowFull2_inr, he, embRpowExtra2_inl, append0CLM_right]
          have hBu : takeBCLM E G C u b = u (Fin.castAdd
              (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) := by
            rw [takeBCLM_apply]
          have hBv : takeBCLM E G C v b = v (Fin.castAdd
              (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) := by
            rw [takeBCLM_apply]
          have hEq : u (Fin.castAdd
              (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) =
              v (Fin.castAdd
              (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) := by
            rw [← hBu, ← hBv, hB]
          simp only [Pi.sub_apply] at hEq ⊢
          exact sub_eq_zero.mpr hEq
      | inr k =>
          have he : e = Fin.natAdd (branchAdded E G C) k := by
            rw [← hu]
            exact finSumFinEquiv_apply_right _
          have hs : s = Fin.natAdd (a + n + extra) e := by
            rw [← ht]
            exact finSumFinEquiv_apply_right _
          rw [hs, embRpowFull2_inr, he, embRpowExtra2_inr, append0CLM_right]
          have hRu : takeRCLM E G C u k = u (Fin.natAdd (branchAdded E G C)
              (Fin.castAdd (atotV E G C + vtot E G C) k)) := by
            rw [takeRCLM_apply]
          have hRv : takeRCLM E G C v k = v (Fin.natAdd (branchAdded E G C)
              (Fin.castAdd (atotV E G C + vtot E G C) k)) := by
            rw [takeRCLM_apply]
          have hEq : u (Fin.natAdd (branchAdded E G C)
              (Fin.castAdd (atotV E G C + vtot E G C) k)) =
              v (Fin.natAdd (branchAdded E G C)
              (Fin.castAdd (atotV E G C + vtot E G C) k)) := by
            rw [← hRu, ← hRv, hR]
          simp only [Pi.sub_apply] at hEq ⊢
          exact sub_eq_zero.mpr hEq

/-- Maximal value depth over block slots (fuel bound for descending take
agreement). -/
noncomputable def limitDepthMax : ℕ :=
  Finset.univ.sup (fun s : BlockIdx E G C => valDepth E G C s.1)

/-- Cleared block takes agree down to depth `limitDepthMax + 1 - k`. -/
private theorem takeBl_inj_downto (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hU : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).2)
    (hW : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2)
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : limitFullDeriv E G C x u = limitFullDeriv E G C x v)
    (hB : takeBCLM E G C u = takeBCLM E G C v)
    (hR : takeRCLM E G C u = takeRCLM E G C v)
    (k : ℕ) : ∀ s : BlockIdx E G C,
      limitDepthMax E G C + 1 - k ≤ valDepth E G C s.1 →
      takeBlCLM E G C u (occBlockV E G C s.1 s.2) =
        takeBlCLM E G C v (occBlockV E G C s.1 s.2) := by
  induction k with
  | zero =>
      intro s hs
      have hle : valDepth E G C s.1 ≤ limitDepthMax E G C :=
        Finset.le_sup (f := fun t : BlockIdx E G C => valDepth E G C t.1)
          (Finset.mem_univ s)
      omega
  | succ k ih =>
      intro s hs
      by_cases hle : limitDepthMax E G C + 1 - k ≤ valDepth E G C s.1
      · exact ih s hle
      · have hkM : k ≤ limitDepthMax E G C := by omega
        have hdeq : valDepth E G C s.1 = limitDepthMax E G C - k := by omega
        have hDF0 : limitFullDeriv E G C x (u - v) = 0 := by
          simp only [map_sub, huv, sub_self]
        have hDne : (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x) ≠ 0 := by
          obtain ⟨_, hne⟩ :=
            (blockQuotDom_spec E G C s).2.2.2.2.2.2.1 x hM (hW s)
          exact hne
        have hval : ∀ v' : ValIdx E G C,
            limitDepthMax E G C - k < valDepth E G C v' →
            takeVCLM E G C (u - v) (valSlot E G C v') = 0 := by
          intro v' hv'
          cases v' with
          | inl wj =>
              obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
              obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
                (RpowElim.jetExprEqRpow E G C j w.1
                  (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof
                    G w.2)) p hmem
              have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq
                  E G C j w p = some ⟨ar, op, args⟩ :=
                _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataEq_correct
                  E G C j w p ar op args hsubA
              have har : arityV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
                LimitStage.arityV_eq_inl E G C j w p hmem ar op args hsome
              have eD : (limitFullDeriv E G C x (u - v))
                  (Fin.natAdd (branchAdded E G C)
                    (Fin.natAdd (RpowElim.rd E G C)
                      (Fin.natAdd (atotV E G C)
                        (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))))) =
                  (takeVCLM E G C (u - v))
                    (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)) -
                    (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
                      (RpowElim.liftM_rpow E G C x)))
                      (fun l : Fin ar => (takeBlCLM E G C (u - v))
                        (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                          (Fin.cast har.symm l))) := by
                have s1 := D_val_app_general_limit E G C x (u - v)
                  (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                rw [s1]
                have s2 := valRow_red_inl E G C x j w p hmem ar op args hsome har
                rw [s2]
                rfl
              have hDF0v : (limitFullDeriv E G C x (u - v))
                  (Fin.natAdd (branchAdded E G C)
                    (Fin.natAdd (RpowElim.rd E G C)
                      (Fin.natAdd (atotV E G C)
                        (valSlot E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩))))) = 0 := by
                simp only [hDF0, Pi.zero_apply]
              have hDop0 : (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
                  (RpowElim.liftM_rpow E G C x)))
                  (fun l : Fin ar => (takeBlCLM E G C (u - v))
                    (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                      (Fin.cast har.symm l))) = 0 := by
                have htuple : (fun l : Fin ar => (takeBlCLM E G C (u - v))
                    (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                      (Fin.cast har.symm l))) = 0 := by
                  funext l
                  have hds : limitDepthMax E G C + 1 - k ≤
                      valDepth E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩) := by
                    omega
                  have hstep := ih ⟨Sum.inl ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast har.symm l⟩ hds
                  have hdd0 : takeBlCLM E G C (u - v)
                      (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                        (Fin.cast har.symm l)) = 0 := by
                    have hsub : takeBlCLM E G C u
                        (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                          (Fin.cast har.symm l)) -
                        takeBlCLM E G C v
                          (occBlockV E G C (Sum.inl ⟨j, w, ⟨p, hmem⟩⟩)
                            (Fin.cast har.symm l)) = 0 :=
                      sub_eq_zero.mpr hstep
                    simpa [map_sub] using hsub
                  exact hdd0
                rw [htuple]
                exact map_zero _
              linarith [hDF0v, eD, hDop0]
          | inr wj =>
              obtain ⟨j, w, ⟨p, hmem⟩⟩ := wj
              obtain ⟨ar, op, args, hsubA⟩ := LimitStage.paths_mem_analytic
                (RpowElim.jetExprMgRpow E G C j w.1
                  (_root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.wLenProof
                    G w.2)) p hmem
              have hsome : _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg
                  E G C j w p = some ⟨ar, op, args⟩ :=
                _root_.Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.valDataMg_correct
                  E G C j w p ar op args hsubA
              have har : arityV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) = ar :=
                LimitStage.arityV_eq_inr E G C j w p hmem ar op args hsome
              have eD : (limitFullDeriv E G C x (u - v))
                  (Fin.natAdd (branchAdded E G C)
                    (Fin.natAdd (RpowElim.rd E G C)
                      (Fin.natAdd (atotV E G C)
                        (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))))) =
                  (takeVCLM E G C (u - v))
                    (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)) -
                    (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
                      (RpowElim.liftM_rpow E G C x)))
                      (fun l : Fin ar => (takeBlCLM E G C (u - v))
                        (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                          (Fin.cast har.symm l))) := by
                have s1 := D_val_app_general_limit E G C x (u - v)
                  (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                rw [s1]
                have s2 := valRow_red_inr E G C x j w p hmem ar op args hsome har
                rw [s2]
                rfl
              have hDF0v : (limitFullDeriv E G C x (u - v))
                  (Fin.natAdd (branchAdded E G C)
                    (Fin.natAdd (RpowElim.rd E G C)
                      (Fin.natAdd (atotV E G C)
                        (valSlot E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩))))) = 0 := by
                simp only [hDF0, Pi.zero_apply]
              have hDop0 : (fderiv ℝ op.value (fun l : Fin ar => (args l).eval
                  (RpowElim.liftM_rpow E G C x)))
                  (fun l : Fin ar => (takeBlCLM E G C (u - v))
                    (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                      (Fin.cast har.symm l))) = 0 := by
                have htuple : (fun l : Fin ar => (takeBlCLM E G C (u - v))
                    (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                      (Fin.cast har.symm l))) = 0 := by
                  funext l
                  have hds : limitDepthMax E G C + 1 - k ≤
                      valDepth E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩) := by
                    omega
                  have hstep := ih ⟨Sum.inr ⟨j, w, ⟨p, hmem⟩⟩,
                      Fin.cast har.symm l⟩ hds
                  have hdd0 : takeBlCLM E G C (u - v)
                      (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                        (Fin.cast har.symm l)) = 0 := by
                    have hsub : takeBlCLM E G C u
                        (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                          (Fin.cast har.symm l)) -
                        takeBlCLM E G C v
                          (occBlockV E G C (Sum.inr ⟨j, w, ⟨p, hmem⟩⟩)
                            (Fin.cast har.symm l)) = 0 :=
                      sub_eq_zero.mpr hstep
                    simpa [map_sub] using hsub
                  exact hdd0
                rw [htuple]
                exact map_zero _
              linarith [hDF0v, eD, hDop0]
        have hagreeS : ∀ j ∈ embRangeFin E G C ∪
            deepValFin E G C (valDepth E G C s.1),
            (append0CLM E G C (u - v)) j = 0 := by
          intro j hj
          rcases Finset.mem_union.mp hj with hmem | hmem
          · exact limitDir_emb_vanish E G C x u v hB hR j hmem
          · obtain ⟨v', hv'mem, rfl⟩ := Finset.mem_image.mp hmem
            have hlt : valDepth E G C s.1 < valDepth E G C v' :=
              (Finset.mem_filter.mp hv'mem).2
            rw [append0CLM_right, valPosV_apply]
            have htv := takeVCLM_apply E G C (u - v) (valSlot E G C v')
            rw [← htv]
            exact hval v' (by omega)
        have hAgS := (blockQuotDom_spec E G C s).2.2.2.2.2.2.2
        have hDden0 : (fderiv ℝ (blockQuotDom E G C s).1.2.1
            (liftM_full2 E G C x)) (append0CLM E G C (u - v)) = 0 := by
          apply fderiv_agree_vanish _ _ _ _
            (fun z₁ z₂ h => (hAgS z₁ z₂ h).2)
          · exact (((blockQuotDom_spec E G C s).2.1 _ (hU s)).differentiableAt)
          · intro j hj
            exact hagreeS j hj
        have hDnum0 : (fderiv ℝ (blockQuotDom E G C s).1.1
            (liftM_full2 E G C x)) (append0CLM E G C (u - v)) = 0 := by
          apply fderiv_agree_vanish _ _ _ _
            (fun z₁ z₂ h => (hAgS z₁ z₂ h).1)
          · exact (((blockQuotDom_spec E G C s).1 _ (hU s)).differentiableAt)
          · intro j hj
            exact hagreeS j hj
        have hBs : (limitFullDeriv E G C x u)
            (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C s.1 s.2)))) =
            (limitFullDeriv E G C x v)
            (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
                (occBlockV E G C s.1 s.2)))) :=
          congrFun huv _
        have eU := D_cleared_app_limit E G C x u s
        have eV := D_cleared_app_limit E G C x v s
        rw [eU, eV] at hBs
        have hBs0 : clearedBlockRowOf E G C x s (u - v) = 0 := by
          have hsub : clearedBlockRowOf E G C x s u -
              clearedBlockRowOf E G C x s v = 0 :=
            sub_eq_zero.mpr hBs
          simpa [map_sub] using hsub
        have hexpand := clearedRow_expand E G C x s (u - v)
        rw [hexpand, hDden0, hDnum0, mul_zero, zero_add, sub_zero] at hBs0
        have hW0 : (u - v) (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
              (occBlockV E G C s.1 s.2)))) = 0 := by
          rcases mul_eq_zero.mp hBs0 with h | h
          · exact absurd h hDne
          · exact h
        have htake0 : takeBlCLM E G C (u - v) (occBlockV E G C s.1 s.2) = 0 := by
          simp only [takeBlCLM_apply] at hW0 ⊢
          exact hW0
        have hsub : takeBlCLM E G C u (occBlockV E G C s.1 s.2) -
            takeBlCLM E G C v (occBlockV E G C s.1 s.2) = 0 := by
          simpa [map_sub] using htake0
        exact sub_eq_zero.mp hsub

/-- Cleared block takes agree on derivative-agreeing points. -/
private theorem takeBl_inj_limit (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hU : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).2)
    (hW : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2)
    (u v : Blueprint.Space (addC_full2 E G C))
    (huv : limitFullDeriv E G C x u = limitFullDeriv E G C x v)
    (hB : takeBCLM E G C u = takeBCLM E G C v)
    (hR : takeRCLM E G C u = takeRCLM E G C v) :
    takeBlCLM E G C u = takeBlCLM E G C v := by
  funext b
  obtain ⟨s, hb⟩ := (Fintype.equivFin
    (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have hocc : occBlockV E G C s.1 s.2 = b := by
    rw [occBlockV_apply]
    have heta : (⟨s.1, s.2⟩ :
        Σ v : ValIdx E G C, Fin (arityV E G C v)) = s := rfl
    rw [heta]
    exact hb
  have hagree := takeBl_inj_downto E G C x hM hU hW u v huv hB hR
    (limitDepthMax E G C + 1) s (by omega)
  rw [← hocc]
  exact hagree

/-- The limit full derivative is injective. -/
private theorem limitFullDeriv_injective (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hU : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).2)
    (hW : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2) :
    Function.Injective (limitFullDeriv E G C x) := by
  intro u v huv
  have hB := takeB_inj_limit E G C x hM u v huv
  have hR := takeR_inj_limit E G C x hM u v huv hB
  have hBl := takeBl_inj_limit E G C x hM hU hW u v huv hB hR
  have hV := takeV_inj_limit E G C x hM u v huv hBl
  exact takes_eq E G C u v hB hR hBl hV

/-- The limit full derivative is bijective (finite-dimensional). -/
private theorem limitFullDeriv_bijective (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hU : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).2)
    (hW : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2) :
    Function.Bijective (limitFullDeriv E G C x) := by
  have hinj : Function.Injective (limitFullDeriv E G C x) :=
    limitFullDeriv_injective E G C x hM hU hW
  have hlinj : Function.Injective ((limitFullDeriv E G C x).toLinearMap) := hinj
  have hsurj_lin : Function.Surjective ((limitFullDeriv E G C x).toLinearMap) :=
    LinearMap.surjective_of_injective hlinj
  have hsurj : Function.Surjective (limitFullDeriv E G C x) := by
    intro y
    obtain ⟨w, hw⟩ := hsurj_lin y
    exact ⟨w, hw⟩
  exact ⟨hinj, hsurj⟩

/-- The limit Jacobian is bijective (public interface for the limit graph). -/
theorem limitFullDeriv_bijective_public (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (hU : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).2)
    (hW : ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2) :
    Function.Bijective (fderiv ℝ
      (fun y : Blueprint.Space (addC_full2 E G C) =>
        limitEquationC E G C (Fin.append x y))
      (graphBranch E G C x)) := by
  rw [limit_fderiv_eq E G C x hM hU]
  exact limitFullDeriv_bijective E G C x hM hU hW

end GraphStage

end AnalyticStage

end ReindexCorner

end Hilbert16.GeneratorJets
