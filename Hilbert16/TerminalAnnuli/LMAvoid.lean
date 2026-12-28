import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LMLetter
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
/-!
# Expressions not reading later tie blocks, for three auxiliary stages

Positions of different blocks of a letter system with three auxiliary tie
stages are distinct, and an expression avoiding the coordinates of the
blocks that change takes the same value.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P)
variable (i j : Fin L0.count) (p : ℕ) (nb nc nd na : ℕ)
variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (lmDim L0 i j p nb nc nd na)}

section Ne

theorem lmP_ne_B (s : Fin p) (q : Fin nb) : lmP L0 i j p nb nc nd na s ≠ lmB L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmP, lmB] at this; omega
theorem lmP_ne_C (s : Fin p) (q : Fin nc) : lmP L0 i j p nb nc nd na s ≠ lmC L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmP, lmC] at this; omega
theorem lmP_ne_D (s : Fin p) (q : Fin nd) : lmP L0 i j p nb nc nd na s ≠ lmD L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmP, lmD] at this; omega
theorem lmP_ne_S2 (s : Fin p) (q : Fin (na + 1)) :
    lmP L0 i j p nb nc nd na s ≠ lmS2 L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmP, lmS2] at this; omega

theorem lmTieI_ne_B (t : Fin 4) (q : Fin nb) :
    lmTieI L0 i j p nb nc nd na t ≠ lmB L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmTieI, lmB] at this; omega
theorem lmTieI_ne_C (t : Fin 4) (q : Fin nc) :
    lmTieI L0 i j p nb nc nd na t ≠ lmC L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmTieI, lmC] at this; omega
theorem lmTieI_ne_D (t : Fin 4) (q : Fin nd) :
    lmTieI L0 i j p nb nc nd na t ≠ lmD L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmTieI, lmD] at this; omega
theorem lmTieI_ne_S2 (t : Fin 4) (q : Fin (na + 1)) :
    lmTieI L0 i j p nb nc nd na t ≠ lmS2 L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmTieI, lmS2] at this; omega

theorem lmB_ne_C (t : Fin nb) (q : Fin nc) : lmB L0 i j p nb nc nd na t ≠ lmC L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmB, lmC] at this; omega
theorem lmB_ne_D (t : Fin nb) (q : Fin nd) : lmB L0 i j p nb nc nd na t ≠ lmD L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmB, lmD] at this; omega
theorem lmB_ne_S2 (t : Fin nb) (q : Fin (na + 1)) :
    lmB L0 i j p nb nc nd na t ≠ lmS2 L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmB, lmS2] at this; omega
theorem lmC_ne_D (t : Fin nc) (q : Fin nd) : lmC L0 i j p nb nc nd na t ≠ lmD L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmC, lmD] at this; omega
theorem lmC_ne_S2 (t : Fin nc) (q : Fin (na + 1)) :
    lmC L0 i j p nb nc nd na t ≠ lmS2 L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmC, lmS2] at this; omega
theorem lmD_ne_S2 (t : Fin nd) (q : Fin (na + 1)) :
    lmD L0 i j p nb nc nd na t ≠ lmS2 L0 i j p nb nc nd na q := by
  intro h; have := congrArg Fin.val h; simp [lmD, lmS2] at this; omega

end Ne

variable (xp : Space p) (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)

/-- A system point is unchanged at a coordinate outside every block that
changes. -/
theorem lmPt_off (vb vb' : Space nb) (vc vc' : Space nc) (vd vd' : Space nd) (w w' : Space (na + 1))
    (t : Fin (lmDim L0 i j p nb nc nd na))
    (hB : vb = vb' ∨ ∀ q, t ≠ lmB L0 i j p nb nc nd na q)
    (hC : vc = vc' ∨ ∀ q, t ≠ lmC L0 i j p nb nc nd na q)
    (hD : vd = vd' ∨ ∀ q, t ≠ lmD L0 i j p nb nc nd na q)
    (hS : w = w' ∨ ∀ q, t ≠ lmS2 L0 i j p nb nc nd na q) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w t =
      lmPt L0 i j p nb nc nd na xp e bi bj lg vb' vc' vd' w' t := by
  revert hB hC hD hS
  refine Fin.addCases (m := p)
    (n := 4 + ((((((L0.aux i + L0.aux j) + 4) + nb) + nc) + nd) + (na + 1)))
    (fun t1 => ?_) (fun t2 => ?_) t
  · intro _ _ _ _; simp [lmPt]
  refine Fin.addCases (m := 4) (n := (((((L0.aux i + L0.aux j) + 4) + nb) + nc) + nd) + (na + 1))
    (fun t3 => ?_) (fun t4 => ?_) t2
  · intro _ _ _ _; simp [lmPt]
  refine Fin.addCases (m := ((((L0.aux i + L0.aux j) + 4) + nb) + nc) + nd) (n := na + 1)
    (fun t5 => ?_) (fun t6 => ?_) t4
  swap
  · intro _ _ _ hS
    rcases hS with rfl | hS
    · simp [lmPt]
    · exact absurd rfl (hS t6)
  refine Fin.addCases (m := (((L0.aux i + L0.aux j) + 4) + nb) + nc) (n := nd)
    (fun t7 => ?_) (fun t8 => ?_) t5
  swap
  · intro _ _ hD _
    rcases hD with rfl | hD
    · simp [lmPt]
    · exact absurd rfl (hD t8)
  refine Fin.addCases (m := ((L0.aux i + L0.aux j) + 4) + nb) (n := nc)
    (fun t9 => ?_) (fun t10 => ?_) t7
  swap
  · intro _ hC _ _
    rcases hC with rfl | hC
    · simp [lmPt]
    · exact absurd rfl (hC t10)
  refine Fin.addCases (m := (L0.aux i + L0.aux j) + 4) (n := nb)
    (fun t11 => ?_) (fun t12 => ?_) t9
  · intro _ _ _ _; simp [lmPt]
  · intro hB _ _ _
    rcases hB with rfl | hB
    · simp [lmPt]
    · exact absurd rfl (hB t12)

/-- An expression avoiding the auxiliary and second-stage blocks ignores
them. -/
theorem lm_eval_bcds_irrel (E : TerminalExpression Qc)
    (hB : ∀ q, AvoidsCoord E (lmB L0 i j p nb nc nd na q))
    (hC : ∀ q, AvoidsCoord E (lmC L0 i j p nb nc nd na q))
    (hD : ∀ q, AvoidsCoord E (lmD L0 i j p nb nc nd na q))
    (hS : ∀ q, AvoidsCoord E (lmS2 L0 i j p nb nc nd na q))
    (vb vb' : Space nb) (vc vc' : Space nc) (vd vd' : Space nd) (w w' : Space (na + 1)) :
    E.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      E.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb' vc' vd' w') := by
  classical
  refine avoids_finset E ((Finset.univ.image (lmB L0 i j p nb nc nd na) ∪
    Finset.univ.image (lmC L0 i j p nb nc nd na)) ∪ (Finset.univ.image (lmD L0 i j p nb nc nd na) ∪
    Finset.univ.image (lmS2 L0 i j p nb nc nd na))) ?_ _ _ ?_
  · intro s hs
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with (⟨q, rfl⟩ | ⟨q, rfl⟩) | (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact hB q
    · exact hC q
    · exact hD q
    · exact hS q
  · intro t ht
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at ht
    exact lmPt_off L0 i j p nb nc nd na xp e bi bj lg _ _ _ _ _ _ _ _ t
      (.inr fun q h => ht.1.1 q h.symm) (.inr fun q h => ht.1.2 q h.symm)
      (.inr fun q h => ht.2.1 q h.symm) (.inr fun q h => ht.2.2 q h.symm)

/-- An expression avoiding the last two auxiliary blocks and the
second-stage block ignores them. -/
theorem lm_eval_cds_irrel (E : TerminalExpression Qc)
    (hC : ∀ q, AvoidsCoord E (lmC L0 i j p nb nc nd na q))
    (hD : ∀ q, AvoidsCoord E (lmD L0 i j p nb nc nd na q))
    (hS : ∀ q, AvoidsCoord E (lmS2 L0 i j p nb nc nd na q))
    (vb : Space nb) (vc vc' : Space nc) (vd vd' : Space nd) (w w' : Space (na + 1)) :
    E.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      E.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc' vd' w') := by
  classical
  refine avoids_finset E (Finset.univ.image (lmC L0 i j p nb nc nd na) ∪
    (Finset.univ.image (lmD L0 i j p nb nc nd na) ∪
    Finset.univ.image (lmS2 L0 i j p nb nc nd na))) ?_ _ _ ?_
  · intro s hs
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact hC q
    · exact hD q
    · exact hS q
  · intro t ht
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at ht
    exact lmPt_off L0 i j p nb nc nd na xp e bi bj lg _ _ _ _ _ _ _ _ t (.inl rfl)
      (.inr fun q h => ht.1 q h.symm) (.inr fun q h => ht.2.1 q h.symm)
      (.inr fun q h => ht.2.2 q h.symm)

/-- An expression avoiding the last auxiliary block and the second-stage
block ignores them. -/
theorem lm_eval_ds_irrel (E : TerminalExpression Qc)
    (hD : ∀ q, AvoidsCoord E (lmD L0 i j p nb nc nd na q))
    (hS : ∀ q, AvoidsCoord E (lmS2 L0 i j p nb nc nd na q))
    (vb : Space nb) (vc : Space nc) (vd vd' : Space nd) (w w' : Space (na + 1)) :
    E.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      E.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd' w') := by
  classical
  refine avoids_finset E (Finset.univ.image (lmD L0 i j p nb nc nd na) ∪
    Finset.univ.image (lmS2 L0 i j p nb nc nd na)) ?_ _ _ ?_
  · intro s hs
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact hD q
    · exact hS q
  · intro t ht
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at ht
    exact lmPt_off L0 i j p nb nc nd na xp e bi bj lg _ _ _ _ _ _ _ _ t (.inl rfl) (.inl rfl)
      (.inr fun q h => ht.1 q h.symm) (.inr fun q h => ht.2 q h.symm)

/-- An expression avoiding the second-stage block ignores it. -/
theorem lm_eval_s_irrel (E : TerminalExpression Qc)
    (hS : ∀ q, AvoidsCoord E (lmS2 L0 i j p nb nc nd na q))
    (vb : Space nb) (vc : Space nc) (vd : Space nd) (w w' : Space (na + 1)) :
    E.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      E.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w') := by
  classical
  refine avoids_finset E (Finset.univ.image (lmS2 L0 i j p nb nc nd na)) ?_ _ _ ?_
  · intro s hs
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨q, rfl⟩ := hs
    exact hS q
  · intro t ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at ht
    exact lmPt_off L0 i j p nb nc nd na xp e bi bj lg _ _ _ _ _ _ _ _ t (.inl rfl) (.inl rfl)
      (.inl rfl) (.inr fun q h => ht q h.symm)

#print axioms lm_eval_bcds_irrel

end Hilbert16.TerminalAnnuli
