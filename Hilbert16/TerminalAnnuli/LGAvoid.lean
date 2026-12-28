import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LGLetter
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
/-!
# Expressions not reading the explicit tie blocks, over a general letter base

An expression avoiding every auxiliary and every second-stage coordinate of
a letter system over a general letter base takes the same value whatever
these blocks are; one avoiding the second-stage block ignores it.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P)
variable (i j : Fin L0.count) (p : ℕ) (nb na : ℕ)
variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (lgDim L0 i j p nb na)}

theorem lgP_ne_B (s : Fin p) (q : Fin nb) : lgP L0 i j p nb na s ≠ lgB L0 i j p nb na q := by
  intro h; have := congrArg Fin.val h; simp [lgP, lgB] at this; omega

theorem lgP_ne_S2 (s : Fin p) (q : Fin (na + 1)) : lgP L0 i j p nb na s ≠ lgS2 L0 i j p nb na q := by
  intro h; have := congrArg Fin.val h; simp [lgP, lgS2] at this; omega

theorem lgE_ne_B (s : Fin 4) (q : Fin nb) : lgE L0 i j p nb na s ≠ lgB L0 i j p nb na q := by
  intro h; have := congrArg Fin.val h; simp [lgE, lgB] at this; omega

theorem lgE_ne_S2 (s : Fin 4) (q : Fin (na + 1)) : lgE L0 i j p nb na s ≠ lgS2 L0 i j p nb na q := by
  intro h; have := congrArg Fin.val h; simp [lgE, lgS2] at this; omega

theorem lgTieI_ne_B (t : Fin 4) (q : Fin nb) : lgTieI L0 i j p nb na t ≠ lgB L0 i j p nb na q := by
  intro h; have := congrArg Fin.val h; simp [lgTieI, lgB] at this; omega

theorem lgTieI_ne_S2 (t : Fin 4) (q : Fin (na + 1)) :
    lgTieI L0 i j p nb na t ≠ lgS2 L0 i j p nb na q := by
  intro h; have := congrArg Fin.val h; simp [lgTieI, lgS2] at this; omega

theorem lgB_ne_S2 (t : Fin nb) (q : Fin (na + 1)) : lgB L0 i j p nb na t ≠ lgS2 L0 i j p nb na q := by
  intro h; have := congrArg Fin.val h; simp [lgB, lgS2] at this; omega

theorem lgPt_off_blocks (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space nb)
    (w w' : Space (na + 1)) (t : Fin (lgDim L0 i j p nb na))
    (hB : ∀ q, t ≠ lgB L0 i j p nb na q) (hS : ∀ q, t ≠ lgS2 L0 i j p nb na q) :
    lgPt L0 i j p nb na xp e bi bj lg v w t = lgPt L0 i j p nb na xp e bi bj lg v' w' t := by
  revert hB hS
  refine Fin.addCases (m := p)
    (n := 4 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) (fun t1 => ?_) (fun t2 => ?_) t
  · intro _ _; simp [lgPt]
  · refine Fin.addCases (m := 4) (n := (((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))
      (fun t3 => ?_) (fun t4 => ?_) t2
    · intro _ _; simp [lgPt]
    · refine Fin.addCases (m := ((L0.aux i + L0.aux j) + 4) + nb) (n := na + 1)
        (fun t5 => ?_) (fun t6 => ?_) t4
      · refine Fin.addCases (m := (L0.aux i + L0.aux j) + 4) (n := nb)
          (fun t7 => ?_) (fun t8 => ?_) t5
        · intro _ _; simp [lgPt]
        · intro hB _; exact absurd rfl (hB t8)
      · intro _ hS; exact absurd rfl (hS t6)

theorem lgPt_off_s2 (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w w' : Space (na + 1)) (t : Fin (lgDim L0 i j p nb na))
    (hS : ∀ q, t ≠ lgS2 L0 i j p nb na q) :
    lgPt L0 i j p nb na xp e bi bj lg v w t = lgPt L0 i j p nb na xp e bi bj lg v w' t := by
  revert hS
  refine Fin.addCases (m := p)
    (n := 4 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) (fun t1 => ?_) (fun t2 => ?_) t
  · intro _; simp [lgPt]
  · refine Fin.addCases (m := 4) (n := (((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))
      (fun t3 => ?_) (fun t4 => ?_) t2
    · intro _; simp [lgPt]
    · refine Fin.addCases (m := ((L0.aux i + L0.aux j) + 4) + nb) (n := na + 1)
        (fun t5 => ?_) (fun t6 => ?_) t4
      · intro _; simp [lgPt]
      · intro hS; exact absurd rfl (hS t6)

/-- An expression avoiding both explicit blocks ignores them. -/
theorem lg_eval_blocks_irrel (E : TerminalExpression Qc)
    (hB : ∀ q, AvoidsCoord E (lgB L0 i j p nb na q)) (hS : ∀ q, AvoidsCoord E (lgS2 L0 i j p nb na q))
    (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space nb)
    (w w' : Space (na + 1)) :
    E.eval (lgPt L0 i j p nb na xp e bi bj lg v w) =
      E.eval (lgPt L0 i j p nb na xp e bi bj lg v' w') := by
  classical
  refine avoids_finset E (Finset.univ.image (lgB L0 i j p nb na) ∪
    Finset.univ.image (lgS2 L0 i j p nb na)) ?_ _ _ ?_
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h
      exact hB q
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h
      exact hS q
  · intro t ht
    apply lgPt_off_blocks
    · intro q hq
      exact ht (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq.symm⟩))
    · intro q hq
      exact ht (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq.symm⟩))

/-- An expression avoiding the second-stage block ignores it. -/
theorem lg_eval_s2_irrel (E : TerminalExpression Qc)
    (hS : ∀ q, AvoidsCoord E (lgS2 L0 i j p nb na q))
    (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w w' : Space (na + 1)) :
    E.eval (lgPt L0 i j p nb na xp e bi bj lg v w) =
      E.eval (lgPt L0 i j p nb na xp e bi bj lg v w') := by
  classical
  refine avoids_finset E (Finset.univ.image (lgS2 L0 i j p nb na)) ?_ _ _ ?_
  · intro s hs
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hs
    exact hS q
  · intro t ht
    apply lgPt_off_s2
    intro q hq
    exact ht (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq.symm⟩)

#print axioms lg_eval_blocks_irrel

end Hilbert16.TerminalAnnuli
