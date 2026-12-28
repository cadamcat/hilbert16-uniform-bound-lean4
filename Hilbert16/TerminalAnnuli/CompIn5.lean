import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompArgs
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.CompIn4
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortAct
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
/-!
# Trimmed logarithmic letters: graph points

At a system point over a graph point, the two trim bundles take the values of
the forward and backward trim arguments, and the nested passage expressions
are the trim transfers.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (Δ : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => cCall L0 hu i j D M lib

variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4) (v : Space 1)
  (w : Space (cNa nL nR k + 1))

/-- The system point over a graph point with given explicit blocks. -/
abbrev cZ : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)) :=
  lbPt L0 hu i j 1 (cNa nL nR k) xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
    (lgv L0 hu i j (Fin.append xp e)) v w

theorem lord_append (t : Fin k) :
    lord (C := shortAtlas L0 hu) (r := r) (Fin.append xp e) t =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.castSucc t))) := by
  simp [lord, leta, blk1, blk2]

theorem cZ_vals :
    (fun t => cZ L0 hu i j xp e v w (lbOrd L0 hu i j 1 (cNa nL nR k) t)) =
      lord (C := shortAtlas L0 hu) (r := r) (Fin.append xp e) ∧
    cZ L0 hu i j xp e v w (lbA0 L0 hu i j 1 (cNa nL nR k)) =
      lA0 (C := shortAtlas L0 hu) (k := k) (r := r) (Fin.append xp e) ∧
    (fun c => cZ L0 hu i j xp e v w (lbChi L0 hu i j 1 (cNa nL nR k) c)) =
      lchi (C := shortAtlas L0 hu) (k := k) (Fin.append xp e) := by
  unfold cZ
  refine ⟨?_, ?_, ?_⟩
  · funext t
    rw [lbPt_ord, lord_append]
  · rw [lbPt_a0]
    simp only [lA0, leta_append]
  · funext c
    rw [lbPt_chi, lchi_append]

theorem cXf_room :
    bundleRoom ((cXf L0 hu i j (nL := nL) (nR := nR) Δ).bundle (Qc := Q) D Rf hRf)
      (cZ L0 hu i j xp e v w) = fwdArgsAt (shortAtlas L0 hu) i D Δ (Fin.append xp e) := by
  obtain ⟨h0, h1, -, -⟩ := lgv_val L0 hu i j (k := k) (r := r) (Fin.append xp e)
  obtain ⟨ho, ha, hc⟩ := cZ_vals L0 hu i j xp e v w
  rw [ArgsData.bundleRoom_eq]
  simp only [cXf, SForm.eval, cZ, lbPt_tie, one_mul, add_zero, fwdArgsAt]
  simp only [cZ] at ho ha hc
  rw [h0, h1, ho, ha, hc]

theorem cXb_room :
    bundleRoom ((cXb L0 hu i j (nL := nL) (nR := nR) Δ).bundle (Qc := Q) D.reverse Rb hRb)
      (cZ L0 hu i j xp e v w) = bwdArgsAt (shortAtlas L0 hu) j D Δ (Fin.append xp e) := by
  obtain ⟨-, -, h2, h3⟩ := lgv_val L0 hu i j (k := k) (r := r) (Fin.append xp e)
  obtain ⟨ho, ha, hc⟩ := cZ_vals L0 hu i j xp e v w
  rw [ArgsData.bundleRoom_eq]
  simp only [cXb, SForm.eval, cZ, lbPt_tie, one_mul, add_zero, neg_one_mul, bwdArgsAt]
  simp only [cZ] at ho ha hc
  rw [h2, h3, ho, ha, hc]

end Hilbert16.TerminalAnnuli
