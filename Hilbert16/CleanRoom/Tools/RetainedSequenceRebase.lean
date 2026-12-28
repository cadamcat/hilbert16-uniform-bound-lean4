import Hilbert16.Blueprint.FlagCalculus.BackgroundReevaluation
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Tools.PrimitiveSequenceRebase
/-! Rebase the numerical flag on the earlier retained scales while
keeping the exogenous reference values. Source: `02-flags.tex:120–158,192–259`,
`04-calculus.tex:1121–1135`, `05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m k n : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}

namespace FloorPlan

/-- The selected sequence on the inserted flag can be re-evaluated
on the old reference scales if the old free scales have changed by
bounded absolute amounts. The additional free values and the added
background values remain exactly those originally selected. -/
theorem rebase_scales (S : FlagSaturation O) (free : Fin k ↪o Fin S.freeCount)
    (preserve : ∀ i, S.oldNode (F.freeNode i) = S.signature.freeNode (free i))
    (old : FlagSequence F) (clock : ℕ → ℕ) (E M : ℝ) (E0 : 0 ≤ E) (M0 : 0 ≤ M)
    (near : ∀ a i, |old.scale (clock a) (F.freeNode i) -
      S.flag.sequence.scale a (S.signature.freeNode (free i))| ≤ E)
    (bound : ∀ a i, |S.flag.sequence.background a i| ≤ M)
    (oldBound : ∀ a i, |old.background (clock a) i| ≤ M) :
    ∃ (s : ℕ → ℕ) (Q : FlagSequence S.signature), StrictMono s ∧ Saturated Q ∧
      (∀ a i, Q.scale a (S.oldNode i) = old.scale (clock (s a)) i) ∧
      (∀ a i, Q.background a (S.oldNode i) = old.background (clock (s a)) i) ∧
      (∀ a j, j ∉ range free → Q.scale a (S.signature.freeNode j) =
        S.flag.sequence.scale (s a) (S.signature.freeNode j)) ∧
      (∀ a j, j ∉ range S.oldNode → Q.background a j = S.flag.sequence.background (s a) j) := by
  classical
  let f (a : ℕ) (j : Fin S.freeCount) :=
    if h : j ∈ range free then old.scale (clock a) (F.freeNode h.choose)
    else S.flag.sequence.scale a (S.signature.freeNode j)
  let bg (a : ℕ) (j : Fin S.scaleCount) :=
    if h : j ∈ range S.oldNode then old.background (clock a) h.choose
    else S.flag.sequence.background a j
  have atFree (a : ℕ) (i : Fin k) : f a (free i) = old.scale (clock a) (F.freeNode i) := by
    have h : free i ∈ range free := ⟨i,rfl⟩
    have e : h.choose = i := free.injective h.choose_spec
    simp only [f,dite_eq_left h,e]
  have atNode (a : ℕ) (i : Fin m) : bg a (S.oldNode i) = old.background (clock a) i := by
    have h : S.oldNode i ∈ range S.oldNode := ⟨i,rfl⟩
    have e : h.choose = i := S.oldNode.injective h.choose_spec
    simp only [bg,dite_eq_left h,e]
  have pos (a : ℕ) (i : Fin S.freeCount) : 0 < f a i := by
    unfold f; split <;> first | exact old.positive _ _ | exact S.flag.sequence.positive _ _
  have diff (a : ℕ) (i : Fin S.freeCount) : |f a i - S.flag.sequence.scale a (S.signature.freeNode i)| ≤ E := by
    by_cases h : i ∈ range free
    · obtain ⟨j,rfl⟩ := h
      rw [atFree]; exact near a j
    · simpa only [f,dite_eq_right h,sub_self,abs_zero] using E0
  have bgBound (a : ℕ) (i : Fin S.scaleCount) : |bg a i| ≤ M := by
    unfold bg; split <;> first | exact oldBound _ _ | exact bound _ _
  obtain ⟨s,Q,hs,sat,read,bgRead⟩ := saturated_rebase S.flag.sequence S.saturated f bg pos E M E0 M0 diff bound bgBound
  refine ⟨s,Q,hs,sat,?_,fun a i => (bgRead a _).trans (atNode _ _),?_,?_⟩
  · intro a i
    let v : Space m := fun j => Q.scale a (S.oldNode j)
    have freeEq (j : Fin k) : v (F.freeNode j) = old.scale (clock (s a)) (F.freeNode j) := by
      change Q.scale a (S.oldNode (F.freeNode j)) = _
      rw [preserve, read, atFree]
    have depEq (j : Fin m) (hj : j ∉ range F.freeNode) :
        Real.log (v j) = ∑ l, F.coefficient j l * v l + old.background (clock (s a)) j := by
      change Real.log (Q.scale a (S.oldNode j)) = _
      rw [Q.exact_dependency _ _ (S.old_dependent j hj), bgRead, atNode]
      congr 1
      calc ∑ l, S.signature.coefficient (S.oldNode j) l * Q.scale a l =
          ∑ l ∈ Finset.univ.map S.oldNode.toEmbedding,
            S.signature.coefficient (S.oldNode j) l * Q.scale a l := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro l _ hl
            rw [S.no_new_old_terms _ hj _ (by simpa using hl),zero_mul]
        _ = ∑ l, F.coefficient j l * v l := by
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl
          intro l _
          rw [show (S.oldNode.toEmbedding l) = S.oldNode l from rfl,S.old_coefficient j hj]
    have same := old.backgroundVariation.unique_scales (clock (s a)) _ v
      (fun i => Q.positive _ _) freeEq depEq
    have oldSame := old.backgroundVariation.unique_scales (clock (s a)) _ (old.scale (clock (s a)))
      (old.positive _) (fun _ => rfl) (old.exact_dependency _)
    exact congrFun (same.trans oldSame.symm) i
  · intro a j fresh
    rw [read]
    exact dite_eq_right fresh
  · intro a j fresh
    rw [bgRead]
    exact dite_eq_right fresh

#print axioms rebase_scales

end FloorPlan

end Hilbert16.CleanRoom
