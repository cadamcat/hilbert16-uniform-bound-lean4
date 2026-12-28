import Hilbert16.CleanRoom.Tools.StrictCurveComposition
/-! # The single-part contribution in the composition formula -/

set_option autoImplicit false
noncomputable section

namespace OrderedFinpartition
open Set Function

/-- The ordered partition with one part contains all the arguments
in increasing order. -/
def indiscrete {j : ℕ} (hj : 0 < j) : OrderedFinpartition j where
  length := 1
  partSize _ := j
  partSize_pos _ := hj
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := by intro i hi k hk ne; exact False.elim (ne (Subsingleton.elim _ _))
  cover x := ⟨0,x,rfl⟩

/-- There is exactly one ordered partition with one part. -/
theorem eq_indiscrete {j : ℕ} (hj : 0 < j) (c : OrderedFinpartition j) (one : c.length=1) :
    c = indiscrete hj := by
  have sum := c.sum_partSize_eq
  rcases c with ⟨len,sz,positive,emb,mono,order,disjoint,cover⟩
  change len = 1 at one
  subst len
  change (∑ i : Fin 1, sz i) = j at sum
  rw [Fin.sum_univ_one] at sum
  have sizes : sz = fun _ => j := funext fun i => (congrArg sz (Subsingleton.elim i (0 : Fin 1))).trans sum
  subst sz
  have same : emb = fun _ => id := funext fun i => (mono i).eq_id
  subst emb
  rfl

end OrderedFinpartition

#print axioms OrderedFinpartition.eq_indiscrete
