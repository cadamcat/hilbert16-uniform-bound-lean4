import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompArgs
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.CompIn5
import Hilbert16.TerminalAnnuli.CompIn6
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.ShortAct
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Trimmed logarithmic letters: argument and output identities
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
variable (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (Δ : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => cCall L0 hu i j D M lib

variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)

/-- The auxiliary value at a graph point: the drift of the trimmed interval. -/
abbrev cVB : Space 1 := fun q => (cψB L0 hu i j D M lib Δ q).eval (cZ L0 hu i j xp e 0 0)

theorem cVB_eq : cVB L0 hu i j D M lib Δ xp e 0 =
    lA0 (C := shortAtlas L0 hu) (k := k) (r := r) (Fin.append xp e) *
      ((lΘR (C := shortAtlas L0 hu) (k := k) (r := r) j (Fin.append xp e) - Δ) -
        (lΘL (C := shortAtlas L0 hu) (k := k) (r := r) i (Fin.append xp e) + Δ)) := by
  obtain ⟨h0, -, h2, -⟩ := lgv_val L0 hu i j (k := k) (r := r) (Fin.append xp e)
  obtain ⟨-, ha, -⟩ := cZ_vals L0 hu i j (nL := nL) (nR := nR) xp e 0 0
  simp only [cVB, cψB, cLen, TerminalExpression.eval, cZ, lbPt_tie] at ha ⊢
  rw [h0, h2, ha]
  ring

theorem cArgs_vec (hfit : CompFit D M1 M2 Δ Bf Nf Rf Bb Nb Rb R') (hΔ : 0 < Δ)
    (hx : Fin.append xp e ∈ compBase (shortAtlas L0 hu) i j D M1 M2 Δ M) :
    (fun q => (cArgs L0 hu i j D M lib Δ Bf Nf Rf hRf R' hR' q).eval
      (cZ L0 hu i j xp e (cVB L0 hu i j D M lib Δ xp e) 0)) =
      compArgs (shortAtlas L0 hu) i j D M1 Δ (Fin.append xp e) := by
  have hF : fwdArgsAt (shortAtlas L0 hu) i D Δ (Fin.append xp e) ∈ M1.domain := hx.1.2.1
  have hT := cIF_actual L0 hu i j D M1 M lib Δ Bf Nf Rf hRf xp e hfit.fF hΔ hF
    (cVB L0 hu i j D M lib Δ xp e) 0
  obtain ⟨h0, h1, h2, -⟩ := lgv_val L0 hu i j (k := k) (r := r) (Fin.append xp e)
  obtain ⟨ho, ha, hc⟩ := cZ_vals L0 hu i j (nL := nL) (nR := nR) xp e (cVB L0 hu i j D M lib Δ xp e) 0
  have hv : cZ L0 hu i j xp e (cVB L0 hu i j D M lib Δ xp e) 0 (lbB L0 hu i j 1 (cNa nL nR k) 0) =
      lA0 (C := shortAtlas L0 hu) (k := k) (r := r) (Fin.append xp e) *
        ((lΘR (C := shortAtlas L0 hu) (k := k) (r := r) j (Fin.append xp e) - Δ) -
          (lΘL (C := shortAtlas L0 hu) (k := k) (r := r) i (Fin.append xp e) + Δ)) := by
    simp only [cZ, lbPt_b]
    exact cVB_eq L0 hu i j D M lib Δ xp e
  simp only [cZ] at ho ha hc hv hT ⊢
  have hcomp : compArgs (shortAtlas L0 hu) i j D M1 Δ (Fin.append xp e) =
      argsFrom D (lord (C := shortAtlas L0 hu) (r := r) (Fin.append xp e))
        (lA0 (C := shortAtlas L0 hu) (k := k) (r := r) (Fin.append xp e))
        (lchi (C := shortAtlas L0 hu) (k := k) (Fin.append xp e))
        (lΘL (C := shortAtlas L0 hu) (k := k) (r := r) i (Fin.append xp e) + Δ)
        (cv1 (shortAtlas L0 hu) i D M1 Δ (Fin.append xp e))
        (lΘR (C := shortAtlas L0 hu) (k := k) (r := r) j (Fin.append xp e) - Δ) := rfl
  rw [hcomp]
  funext q
  refine Fin.addCases (m := 1) (n := 1 + (nL + (nR + (1 + (k + 1))))) (fun q0 => ?_) (fun q1 => ?_) q
  · rw [Subsingleton.elim q0 0]
    simp only [cArgs, Fin.addCases_left, cLen, TerminalExpression.eval, lbPt_tie]
    show _ = mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_length, h0, h2]
    ring
  refine Fin.addCases (m := 1) (n := nL + (nR + (1 + (k + 1)))) (fun s0 => ?_) (fun q2 => ?_) q1
  · rw [Subsingleton.elim s0 0]
    simp only [cArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval]
    rw [hv]
    show _ = mixedSlope _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_slope]
    ring
  refine Fin.addCases (m := nL) (n := nR + (1 + (k + 1))) (fun l => ?_) (fun q3 => ?_) q2
  · simp only [cArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval, expOp_eval,
      Pi.add_apply, add_mul, Finset.sum_add_distrib, supp1_sum, lbPt_tie, lbPt_chi, lbPt_a0]
    rw [hT]
    show _ = mixedLeft _ _ _ (argsFrom _ _ _ _ _ _ _) l
    rw [argsFrom_left]
    simp only [logTrajProfiles, cv1, fwdPass, lchi_append, h0, h1]
    rw [← Real.exp_add]
    congr 1
    simp only [fwdArgsAt, lA0, leta_append]
    ring
  refine Fin.addCases (m := nR) (n := 1 + (k + 1)) (fun l => ?_) (fun q4 => ?_) q3
  · simp only [cArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval, expOp_eval,
      Pi.add_apply, add_mul, Finset.sum_add_distrib, supp1_sum, lbPt_tie, lbPt_chi, lbPt_a0, lbPt_b]
    rw [hT]
    show _ = mixedRight _ _ _ (argsFrom _ _ _ _ _ _ _) l
    rw [argsFrom_right]
    simp only [cv1, fwdPass, lchi_append, h0, h1, h2]
    rw [cVB_eq L0 hu i j D M lib Δ xp e, ← Real.exp_add]
    congr 1
    simp only [fwdArgsAt, lA0, leta_append]
    ring
  refine Fin.addCases (m := 1) (n := k + 1) (fun z0 => ?_) (fun s => ?_) q4
  · rw [Subsingleton.elim z0 0]
    simp only [cArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval]
    show _ = mixedInput _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_input]
  · simp only [cArgs, Fin.addCases_right]
    show _ = mixedParam _ _ _ (argsFrom _ _ _ _ _ _ _) s
    rw [argsFrom_param]
    induction s using Fin.lastCases with
    | last => simp only [Fin.lastCases_last, Fin.snoc_last, TerminalExpression.eval, ha]
    | cast t =>
        simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, TerminalExpression.eval]
        exact congrFun ho t

end Hilbert16.TerminalAnnuli
