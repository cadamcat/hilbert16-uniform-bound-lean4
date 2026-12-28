import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Coordinates of short-letter system points

A system point of a short letter is assembled from the letter parameter, the
endpoint pair, the two chart blocks, the four logarithmic tie values and the
output value. This file evaluates the named system coordinates at such a
point and records that every system point has this form.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ}

/-- The auxiliary block of a short-letter graph point. -/
def shortExtra (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ) :
    Space (((L0.aux i + L0.aux j) + 4) + 1) :=
  Fin.append (Fin.append (Fin.append bi bj) lg) (fun _ : Fin 1 => o)

/-- A short-letter system point from its blocks. -/
def shortPt (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ) :
    Space (shortDim L0 hu i j (k := k) (r := r)) :=
  Fin.append xp (Fin.append e (shortExtra L0 i j bi bj lg o))

variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ)

theorem tieIdx_eq (t : Fin 4) :
    tieIdx L0 hu i j (k := k) (r := r) t = Fin.natAdd (shortPDim L0 hu (k := k) (r := r))
      (Fin.natAdd 4 (Fin.castAdd 1 (Fin.natAdd (L0.aux i + L0.aux j) t))) := by
  ext
  simp [tieIdx]

theorem outIdx_eq :
    outIdx L0 hu i j (k := k) (r := r) = Fin.natAdd (shortPDim L0 hu (k := k) (r := r))
      (Fin.natAdd 4 (Fin.natAdd ((L0.aux i + L0.aux j) + 4) (0 : Fin 1))) := by
  ext
  simp [outIdx]

theorem cLIdx_eq (c : Fin (L0.aux i)) :
    cLIdx L0 hu i j (k := k) (r := r) c = Fin.natAdd (shortPDim L0 hu (k := k) (r := r))
      (Fin.natAdd 4 (Fin.castAdd 1 (Fin.castAdd 4 (Fin.castAdd (L0.aux j) c)))) := by
  ext
  simp [cLIdx]

theorem cRIdx_eq (c : Fin (L0.aux j)) :
    cRIdx L0 hu i j (k := k) (r := r) c = Fin.natAdd (shortPDim L0 hu (k := k) (r := r))
      (Fin.natAdd 4 (Fin.castAdd 1 (Fin.castAdd 4 (Fin.natAdd (L0.aux i) c)))) := by
  ext
  simp [cRIdx]

@[simp] theorem shortPt_tie (t : Fin 4) :
    shortPt L0 hu i j xp e bi bj lg o (tieIdx L0 hu i j t) = lg t := by
  rw [tieIdx_eq]
  simp [shortPt, shortExtra]

@[simp] theorem shortPt_out :
    shortPt L0 hu i j xp e bi bj lg o (outIdx L0 hu i j) = o := by
  rw [outIdx_eq]
  simp [shortPt, shortExtra]

@[simp] theorem shortPt_cL (c : Fin (L0.aux i)) :
    shortPt L0 hu i j xp e bi bj lg o (cLIdx L0 hu i j c) = bi c := by
  rw [cLIdx_eq]
  simp [shortPt, shortExtra]

@[simp] theorem shortPt_cR (c : Fin (L0.aux j)) :
    shortPt L0 hu i j xp e bi bj lg o (cRIdx L0 hu i j c) = bj c := by
  rw [cRIdx_eq]
  simp [shortPt, shortExtra]

@[simp] theorem shortPt_a0 :
    shortPt L0 hu i j xp e bi bj lg o (a0Idx L0 hu i j (k := k) (r := r)) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k))) := by
  simp [shortPt, a0Idx]

@[simp] theorem shortPt_chi (c : Fin r) :
    shortPt L0 hu i j xp e bi bj lg o (chiIdx L0 hu i j (k := k) (r := r) c) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.natAdd (k + 1) c)) := by
  simp [shortPt, chiIdx]

@[simp] theorem shortPt_ord (s : Fin k) :
    shortPt L0 hu i j xp e bi bj lg o (ordIdx L0 hu i j (k := k) (r := r) s) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.castSucc s))) := by
  simp [shortPt, ordIdx]

/-- Changing the output value is a coordinate update at the output index. -/
theorem shortPt_update (o' : ℝ) :
    shortPt L0 hu i j xp e bi bj lg o' =
      Function.update (shortPt L0 hu i j xp e bi bj lg o) (outIdx L0 hu i j) o' := by
  funext t
  by_cases ht : t = outIdx L0 hu i j
  · subst ht
    simp
  · rw [Function.update_of_ne ht]
    rw [outIdx_eq] at ht
    revert ht
    refine Fin.addCases (m := shortPDim L0 hu (k := k) (r := r))
      (n := 4 + (((L0.aux i + L0.aux j) + 4) + 1)) (fun t1 => ?_) (fun t2 => ?_) t
    · intro _
      simp [shortPt, shortExtra]
    · refine Fin.addCases (m := 4) (n := ((L0.aux i + L0.aux j) + 4) + 1)
        (fun t3 => ?_) (fun t4 => ?_) t2
      · intro _
        simp [shortPt, shortExtra]
      · refine Fin.addCases (m := (L0.aux i + L0.aux j) + 4) (n := 1)
          (fun t5 => ?_) (fun t6 => ?_) t4
        · intro _
          simp [shortPt, shortExtra]
        · intro ht
          exfalso
          apply ht
          rw [Subsingleton.elim t6 0]

/-- Every system point is a short-letter system point of its blocks. -/
theorem shortPt_eta (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (w : Space (((L0.aux i + L0.aux j) + 4) + 1)) :
    Fin.append xp (Fin.append e w) = shortPt L0 hu i j xp e
      (blk1 _ _ (blk1 _ _ (blk1 _ 1 w))) (blk2 _ _ (blk1 _ _ (blk1 _ 1 w)))
      (blk2 _ 4 (blk1 _ 1 w)) (blk2 _ 1 w 0) := by
  unfold shortPt shortExtra
  congr 2
  have h1 : (fun _ : Fin 1 => blk2 (((L0.aux i + L0.aux j) + 4)) 1 w 0) =
      blk2 (((L0.aux i + L0.aux j) + 4)) 1 w := by
    funext t
    rw [Subsingleton.elim t 0]
  rw [h1, blk_append_eq, blk_append_eq, blk_append_eq]

end Hilbert16.TerminalAnnuli
