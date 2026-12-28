import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.PromotionValid
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The initial position consumed by a promotion

At each retained affine row the target coordinate is unique.
Each promotion excludes its residual from the retained positions,
so the initial added input traced to that residual cannot survive
through that promotion. Source: `05-elimination.tex:84–117,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n : ℕ} {a b c : InputPlace}

/-- A retained affine row has only one target coordinate. -/
theorem InputPlace.affine.target {u v : Space n} {L : Space n ≃L[ℝ] Space n}
    (h : InputPlace.affine u v L a b) (g : InputPlace.affine u v L a c) : b=c := by
  rcases h with ⟨j,rfl,rfl⟩ | ⟨s,t,rfl,rfl,_,row⟩
  · rcases g with ⟨q,eq,eq'⟩ | ⟨_,_,eq,_,_,_⟩
    · exact eq.trans eq'.symm
    · cases eq
  · rcases g with ⟨_,eq,_⟩ | ⟨s',t',eq,rfl,_,row'⟩
    · cases eq
    · obtain rfl : s=s' := Fin.ext (InputPlace.ordinary.inj eq)
      have same := DFunLike.congr_fun (row.symm.trans row') (fun j => (j.val : ℝ))
      change (t.val : ℝ) = t'.val at same
      exact congrArg InputPlace.ordinary (by exact_mod_cast same)

/-- Each structural retained row has a unique target. -/
theorem Shape.keeps.target {s : Shape m k} (h : s.keeps a b) (g : s.keeps a c) : b=c := by
  cases s with
  | affine => exact InputPlace.affine.target h g
  | promotion => exact h.2.2.symm.trans g.2.2
  | _ => exact h.2.symm.trans g.2

/-- The trace along an entire structural list is single-valued. -/
theorem Follows.unique_target {xs : List (Shape m k)} (h : Follows Shape.keeps xs a b)
    (g : Follows Shape.keeps xs a c) : b=c := by
  induction xs generalizing a with
  | nil => exact (show a=b from h).symm.trans (show a=c from g)
  | cons s xs ih =>
    obtain ⟨u,first,tail⟩ := h
    obtain ⟨v,next,rest⟩ := g
    obtain rfl := first.target next
    exact ih tail rest

/-- Once a particular initial slot reaches the consumed residual,
that slot has no retained trace through a later boundary. -/
theorem Change.no_trace_after_promotion {cs : List (Change m k)} {i j d l : ℕ}
    {u : Space l} {p : Promotion l m k} {v : Option (PacketFormula d (l+1) m k)}
    (get : cs[i]? = some (.promotion d u p v)) (lt : i<j)
    (early : Change.preserves (cs.take i) a (InputPlace.residual p.residual))
    (later : Change.preserves (cs.take j) a b) : False := by
  have split : cs.take j = (cs.take (i+1)) ++ (cs.take j).drop (i+1) := by
    calc cs.take j = (cs.take j).take (i+1) ++ (cs.take j).drop (i+1) :=
          (List.take_append_drop _ _).symm
      _ = _ := by rw [List.take_take,show min (i+1) j=i+1 by omega]
  rw [split,Change.preserves,List.filterMap_append,follows_append] at later
  obtain ⟨z,through,_⟩ := later
  have first : cs.take (i+1) = cs.take i ++ [.promotion d u p v] := by
    rw [List.take_add_one,get,Option.toList_some]
  rw [first,List.filterMap_append,follows_append] at through
  obtain ⟨q,before,after⟩ := through
  have identify := Follows.unique_target before early
  subst q
  change Follows Shape.keeps [.promotion u p] (InputPlace.residual p.residual) z at after
  obtain ⟨_,bad,_⟩ := after
  exact bad.2.1 rfl

#print axioms InputPlace.affine.target
#print axioms Follows.unique_target
#print axioms Change.no_trace_after_promotion

end Hilbert16.CleanRoom
