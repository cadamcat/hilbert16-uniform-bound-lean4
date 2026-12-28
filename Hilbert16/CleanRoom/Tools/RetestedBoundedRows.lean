import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedBoundedOrigins
import Hilbert16.CleanRoom.Tools.RetestedResidualGrouping
import Hilbert16.Retest.PrefixSupport
/-! # The retained ordinary rows of a grouped free retest

The matching of the recorded operations keeps the ordinary arity.
A retained affine row uses the actual affine pair. In a promotion,
the separate residual receipt identifies the coordinate removed
from that row trace. Source: `05-elimination.tex:84–118,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private inductive OrdinaryStep where
  | unchanged
  | store
  | affine
  | passive
  | solve (arity : ℕ)
  | restrict (arity : ℕ)
  deriving DecidableEq

private def Instruction.ordinaryStep : Instruction → OrdinaryStep
  | .absorb _ => .store
  | .affine .. => .affine
  | .passive _ => .passive
  | .solve (n := l) .. => .solve l
  | .restrict l => .restrict l
  | _ => .unchanged

private theorem LiftedInstruction.same_ordinary_step {M K : ℕ} {i j : Instruction}
    (pair : LiftedInstruction source 0 M K i j) : i.ordinaryStep = j.ordinaryStep := by
  obtain ⟨U,V,U',V',q,pass,zero,hm,hk,step,_,_⟩ := pair
  have le : U.n ≤ V.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have dim : U.n = V.n := by omega
  rcases step with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨l,L,old,new,rfl,rfl,_⟩ | ⟨l,L,q,c,c',root,idx,old,new,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> try rfl
  all_goals have same : l = L := by omega
  all_goals simp only [Instruction.ordinaryStep,same]

private def OrdinaryStep.solveArity : OrdinaryStep → Option ℕ
  | .solve l => some l
  | _ => none

private def boundOfOrdinarySteps : List OrdinaryStep → Option ℕ
  | [.restrict l] => some l
  | .passive :: tail | .store :: .store :: tail => tail.getLast?.bind OrdinaryStep.solveArity
  | .store :: .passive :: tail => (tail.getLast?.bind OrdinaryStep.solveArity).map Nat.pred
  | _ => none

private def Change.ordinaryBound {M K : ℕ} (a : Change M K) : Option ℕ :=
  boundOfOrdinarySteps (a.instructions.map Instruction.ordinaryStep)

private def Change.retainsOrdinary {M K : ℕ} (a : Change M K) (j : ℕ) : Prop :=
  match a with
  | .promotion _ _ p _ => .ordinary j ≠ InputPlace.residual p.residual
  | _ => True

private theorem RetestedResidual.retains_ordinary {M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {c : Change M K} {d : Change M' K'} (h : RetestedResidual f c d) (i : ℕ)
    (old : c.retainsOrdinary i) : d.retainsOrdinary i := by
  cases d <;> try exact True.intro
  case promotion d b q v =>
    cases c <;> try exact False.elim h
    case promotion c b' p u =>
      cases hp : p.residual <;> cases hq : q.residual <;>
        simp only [RetestedResidual,hp,hq] at h <;> try exact h.elim
      · simpa only [Change.retainsOrdinary,hp,hq,InputPlace.residual,← h] using old
      · simp [Change.retainsOrdinary,hq,InputPlace.residual]

private theorem Change.keeps_ordinary_at_bound {M K l i j : ℕ} (c : Change M K)
    (h : c.ordinaryBound = some l) :
    Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) ↔
      i < l ∧ c.retainsOrdinary i ∧ i = j := by
  cases c <;> simp [Change.ordinaryBound, Change.instructions, Instruction.ordinaryStep,
    Replacement.regular, Replacement.system, Replacement.withFresh, Replacement.thickness,
    Replacement.promotion, boundOfOrdinarySteps, OrdinaryStep.solveArity] at h
  all_goals subst l
  all_goals simp [Change.shape, follows_single, Shape.keeps, InputPlace.retained, Change.retainsOrdinary]

set_option backward.isDefEq.respectTransparency false in
private theorem LiftedInstruction.retains_affine_ordinary {M K l L i j : ℕ}
    {a b : Space l} {a' b' : Space L} {f : Space l ≃L[ℝ] Space l} {g : Space L ≃L[ℝ] Space L}
    (pair : LiftedInstruction source 0 M K (.affine a b f) (.affine a' b' g))
    (old : InputPlace.affine a b f (.ordinary i) (.ordinary j)) :
    InputPlace.affine a' b' g (.ordinary i) (.ordinary j) := by
  obtain ⟨U,V,U',V',q,pass,zero,hm,hk,step,_,_⟩ := pair
  rcases step with ⟨_,bad,_⟩ | ⟨u,F,v,G,readU,readV,ret⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ |
    ⟨_,_,_,_,bad,_,_,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hl,ha,hb,hf⟩ := Instruction.affine.inj readU
  obtain ⟨hL,ha',hb',hg⟩ := Instruction.affine.inj readV
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change l = NU at hl
  change L = NV at hL
  subst NU NV
  have ea : a = bU := eq_of_heq ha
  have eb : b = u := eq_of_heq hb
  have ef : f = F := eq_of_heq hf
  have ea' : a' = bV := eq_of_heq ha'
  have eb' : b' = v := eq_of_heq hb'
  have eg : g = G := eq_of_heq hg
  have rows : RetainedAffine q.ordinary a b f a' b' g := by
    simpa only [ea,eb,ef,ea',eb',eg] using ret
  have same (x : Fin l) : (q.ordinary x).val = x.val := by
    simpa only [zero,Nat.zero_add] using pass.1 x
  exact InputPlace.affine_ordinary_of_retained same rows old

private theorem LiftedInstruction.map_ordinary_steps {M K : ℕ} {cs ds : List Instruction}
    (pairs : List.Forall₂ (LiftedInstruction source 0 M K) cs ds) :
    cs.map Instruction.ordinaryStep = ds.map Instruction.ordinaryStep := by
  induction pairs with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,h.same_ordinary_step,ih]

set_option backward.isDefEq.respectTransparency false in
/-- The actual grouped peer retains every ordinary row followed by
an earlier residual. -/
theorem FreeRetestedChange.keeps_ordinary {M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {c : Change M K} {d : Change M' K'} (pair : FreeRetestedChange source c d)
    (residual : RetestedResidual f c d) (i j : ℕ)
    (old : Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j)) :
    Follows Shape.keeps d.shape.toList (.ordinary i) (.ordinary j) := by
  have same := LiftedInstruction.map_ordinary_steps pair.1
  have bound : c.ordinaryBound = d.ordinaryBound := congrArg boundOfOrdinarySteps same
  by_cases neutral : c.shape = none
  · have other : d.shape = none := by
      have shape := pair.2.1
      cases h : d.shape <;> simp_all
    simp only [neutral,Option.toList_none,Follows] at old
    simpa only [other,Option.toList_none,Follows] using old
  cases h : c.ordinaryBound with
  | some l =>
    obtain ⟨inRange,notUsed,rfl⟩ := (c.keeps_ordinary_at_bound h).mp old
    exact (d.keeps_ordinary_at_bound (bound.symm.trans h)).mpr
      ⟨inRange,residual.retains_ordinary i notUsed,rfl⟩
  | none =>
    cases c <;> simp [Change.shape,Change.ordinaryBound,Change.instructions,Replacement.regular,
      Replacement.system,Replacement.thickness,Replacement.withFresh,Replacement.promotion,
      Instruction.ordinaryStep,boundOfOrdinarySteps,OrdinaryStep.solveArity] at h neutral
    case affine a b f' =>
      cases d <;> simp [Change.instructions,Replacement.regular,Replacement.system,
        Replacement.thickness,Replacement.withFresh,Replacement.promotion,Instruction.ordinaryStep] at same
      case affine a' b' g =>
        have affinePair : LiftedInstruction source 0 M' K' (.affine a b f') (.affine a' b' g) := by
          have literal := pair.1
          change List.Forall₂ (LiftedInstruction source 0 M' K') [.affine a b f'] [.affine a' b' g] at literal
          cases literal with
          | cons step _ => exact step
        have oldRow : InputPlace.affine a b f' (.ordinary i) (.ordinary j) := by
          simpa only [Change.shape,Option.toList_some,follows_single,Shape.keeps] using old
        simpa only [Change.shape,Option.toList_some,follows_single,Shape.keeps] using
          affinePair.retains_affine_ordinary oldRow

#print axioms FreeRetestedChange.keeps_ordinary

namespace Segment

variable {X I E J K : Endpoint source}

/-- Read the original bounded residual input from the paired
ordinary rows of the actual grouped calculation. -/
theorem retested_bounded_origin_of_groups (B : Segment X I E) (C : Segment X J K) (q : Retention I J)
    (start : C.retention = B.retention.compose q) (positions : ∀ i, (q.ordinary i).val = i.val)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (residuals : List.Forall₂ (RetestedResidual q.free) B.changes C.changes)
    (t i : ℕ) (origin : ∃ j ∉ Set.range B.retention.position,
      Change.preserves (B.changes.take t) (InputPlace.ofIndex j) (.ordinary i)) :
    ∃ j ∉ Set.range C.retention.position,
      Change.preserves (C.changes.take t) (InputPlace.ofIndex j) (.ordinary i) := by
  apply B.retested_bounded_origin C q start positions _ t i origin
  apply List.forall₂_iff_get.mpr
  refine ⟨pairs.length_eq,?_⟩
  intro j hj hk
  exact ((List.forall₂_iff_get.mp pairs).2 j hj hk).keeps_ordinary
    ((List.forall₂_iff_get.mp residuals).2 j hj hk)

#print axioms retested_bounded_origin_of_groups

end Segment

end Hilbert16.CleanRoom
