import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LBLetter
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
/-!
# Expressions not reading the explicit tie blocks

An argument bundle whose coordinate indices avoid a coordinate avoids it.
An expression avoiding every auxiliary and every second-stage coordinate of a
letter system takes the same value whatever these blocks are.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

section Bundle

variable {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm}
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (X : ArgsData Dm r k) (R : ℝ) (hR : 0 < R)

/-- The coordinate indices of an argument bundle avoid `s`. -/
structure ArgsData.Avoids (s : Fin Dm) : Prop where
  θL : X.θL.i ≠ s
  θR : X.θR.i ≠ s
  vL : X.vL.i ≠ s
  iA : X.iA ≠ s
  iχ : ∀ c, X.iχ c ≠ s
  iord : ∀ t, X.iord t ≠ s

variable {X} {s : Fin Dm} (h : X.Avoids s)
include h

theorem ArgsData.A0e_avoid : AvoidsCoord (X.A0e (Qc := Qc)) s :=
  avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate h.iA)

theorem ArgsData.lenE_avoid : AvoidsCoord (X.lenE (Qc := Qc)) s :=
  avoidsCoord_add (X.θR.expr_avoid h.θR)
    (avoidsCoord_mul (avoidsCoord_constant _ _) (X.θL.expr_avoid h.θL))

theorem ArgsData.driftE_avoid (l : Fin nR) : AvoidsCoord (X.driftE (Qc := Qc) D l) s :=
  avoidsCoord_mul (avoidsCoord_constant _ _)
    (avoidsCoord_mul (ArgsData.A0e_avoid h) (ArgsData.lenE_avoid h))

theorem ArgsData.bundle_avoid : BundleAvoids (X.bundle (Qc := Qc) D R hR) s where
  len := ArgsData.lenE_avoid h
  slope := avoidsCoord_mul (avoidsCoord_constant _ _)
    (avoidsCoord_mul (ArgsData.A0e_avoid h) (ArgsData.lenE_avoid h))
  left := fun l => avoidsCoord_mul (avoidsCoord_coordinate (h.iχ _))
    (avoidsCoord_affine (by simp [supp1_avoid h.θL, supp1_avoid h.vL]))
  right := fun l => avoidsCoord_mul (avoidsCoord_coordinate (h.iχ _))
    (avoidsCoord_mul (avoidsCoord_affine (by simp [supp1_avoid h.θR, supp1_avoid h.vL]))
      (avoidsCoord_analytic fun _ => ArgsData.driftE_avoid D h l))
  input := avoidsCoord_constant _ _
  param := fun t => by
    show AvoidsCoord (X.paramE t) s
    induction t using Fin.lastCases with
    | last => simpa [ArgsData.paramE] using ArgsData.A0e_avoid (Qc := Qc) h
    | cast t => simpa [ArgsData.paramE] using avoidsCoord_coordinate (P := Qc) (h.iord t)

end Bundle

section Blocks

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {r k : ℕ} (nb na : ℕ)
variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (lbDim L0 hu i j nb na (k := k) (r := r))}

/-- Avoiding finitely many coordinates, one at a time. -/
theorem avoids_finset {Dm c : ℕ} {Q : Fin c → PrimitiveCall Dm} (E : TerminalExpression Q)
    (S : Finset (Fin Dm)) (hS : ∀ s ∈ S, AvoidsCoord E s) (x y : Space Dm)
    (hxy : ∀ t, t ∉ S → x t = y t) : E.eval x = E.eval y := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
      have : x = y := funext fun t => hxy t (Finset.notMem_empty t)
      rw [this]
  | @insert s S hs ih =>
      have h1 : E.eval x = E.eval (Function.update x s (y s)) := by
        apply hS s (Finset.mem_insert_self s S)
        intro t ht
        rw [Function.update_of_ne ht]
      rw [h1]
      apply ih (fun s' hs' => hS s' (Finset.mem_insert_of_mem hs'))
      intro t ht
      by_cases hts : t = s
      · subst hts
        simp
      · rw [Function.update_of_ne hts]
        exact hxy t (by simp [hts, ht])

theorem lbPt_off_blocks (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space nb)
    (w w' : Space (na + 1)) (t : Fin (lbDim L0 hu i j nb na (k := k) (r := r)))
    (hB : ∀ q, t ≠ lbB L0 hu i j nb na q) (hS : ∀ q, t ≠ lbS2 L0 hu i j nb na q) :
    lbPt L0 hu i j nb na xp e bi bj lg v w t = lbPt L0 hu i j nb na xp e bi bj lg v' w' t := by
  revert hB hS
  refine Fin.addCases (m := shortPDim L0 hu (k := k) (r := r))
    (n := 4 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) (fun t1 => ?_) (fun t2 => ?_) t
  · intro _ _; simp [lbPt]
  · refine Fin.addCases (m := 4) (n := (((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))
      (fun t3 => ?_) (fun t4 => ?_) t2
    · intro _ _; simp [lbPt]
    · refine Fin.addCases (m := ((L0.aux i + L0.aux j) + 4) + nb) (n := na + 1)
        (fun t5 => ?_) (fun t6 => ?_) t4
      · refine Fin.addCases (m := (L0.aux i + L0.aux j) + 4) (n := nb)
          (fun t7 => ?_) (fun t8 => ?_) t5
        · intro _ _; simp [lbPt]
        · intro hB _; exact absurd rfl (hB t8)
      · intro _ hS; exact absurd rfl (hS t6)

theorem lbPt_off_s2 (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w w' : Space (na + 1)) (t : Fin (lbDim L0 hu i j nb na (k := k) (r := r)))
    (hS : ∀ q, t ≠ lbS2 L0 hu i j nb na q) :
    lbPt L0 hu i j nb na xp e bi bj lg v w t = lbPt L0 hu i j nb na xp e bi bj lg v w' t := by
  revert hS
  refine Fin.addCases (m := shortPDim L0 hu (k := k) (r := r))
    (n := 4 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) (fun t1 => ?_) (fun t2 => ?_) t
  · intro _; simp [lbPt]
  · refine Fin.addCases (m := 4) (n := (((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))
      (fun t3 => ?_) (fun t4 => ?_) t2
    · intro _; simp [lbPt]
    · refine Fin.addCases (m := ((L0.aux i + L0.aux j) + 4) + nb) (n := na + 1)
        (fun t5 => ?_) (fun t6 => ?_) t4
      · intro _; simp [lbPt]
      · intro hS; exact absurd rfl (hS t6)

/-- An expression avoiding both explicit blocks ignores them. -/
theorem eval_blocks_irrel (E : TerminalExpression Qc)
    (hB : ∀ q, AvoidsCoord E (lbB L0 hu i j nb na q)) (hS : ∀ q, AvoidsCoord E (lbS2 L0 hu i j nb na q))
    (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space nb)
    (w w' : Space (na + 1)) :
    E.eval (lbPt L0 hu i j nb na xp e bi bj lg v w) = E.eval (lbPt L0 hu i j nb na xp e bi bj lg v' w') := by
  classical
  refine avoids_finset E (Finset.univ.image (lbB L0 hu i j nb na) ∪
    Finset.univ.image (lbS2 L0 hu i j nb na)) ?_ _ _ ?_
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h
      exact hB q
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h
      exact hS q
  · intro t ht
    apply lbPt_off_blocks
    · intro q hq
      exact ht (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq.symm⟩))
    · intro q hq
      exact ht (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq.symm⟩))

/-- An expression avoiding the second-stage block ignores it. -/
theorem eval_s2_irrel (E : TerminalExpression Qc) (hS : ∀ q, AvoidsCoord E (lbS2 L0 hu i j nb na q))
    (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w w' : Space (na + 1)) :
    E.eval (lbPt L0 hu i j nb na xp e bi bj lg v w) = E.eval (lbPt L0 hu i j nb na xp e bi bj lg v w') := by
  classical
  refine avoids_finset E (Finset.univ.image (lbS2 L0 hu i j nb na)) ?_ _ _ ?_
  · intro s hs
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hs
    exact hS q
  · intro t ht
    apply lbPt_off_s2
    intro q hq
    exact ht (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq.symm⟩)

end Blocks

end Hilbert16.TerminalAnnuli
