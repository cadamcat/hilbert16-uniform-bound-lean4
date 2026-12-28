import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompArgs
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.CompIn2
import Hilbert16.TerminalAnnuli.CompIn5
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.ShortAdm
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepAct
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Trimmed logarithmic letters: admission of graph points

Under numerical fits of the two step boxes and the exponential radii, every
system point over a graph point of the admitted base lies in the further
admitted set, and the nested passage expressions are the trim transfers.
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

/-- Numerical fits of a trimmed letter. -/
structure CompFit : Prop where
  fF : GFit Bf Nf M1 (2 * Δ) Rf
  fB : GFit Bb Nb M2 (2 * Δ) Rb
  dF : ∀ l : Fin nR, (D.κ : ℝ) ≠ 0 →
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Δ)) ≤ Rf * |(D.κ : ℝ)|
  dB : ∀ l : Fin nL, (D.reverse.κ : ℝ) ≠ 0 →
    |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Δ)) ≤ Rb * |(D.reverse.κ : ℝ)|
  ball : ∀ l : Fin nL ⊕ Fin nR,
    |(D.β (D.σ l) : ℝ)| * (D.spec.stateRadius + |D.spec.stateCenter|) < R'

variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)

/-- The forward trim transfer at system points over graph points. -/
theorem cIF_actual (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ) (hx : fwdArgsAt (shortAtlas L0 hu) i D Δ (Fin.append xp e) ∈ M1.domain)
    (v : Space 1) (w : Space (cNa nL nR k + 1)) :
    (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf).eval (cZ L0 hu i j xp e v w) =
      M1.kernel.transfer (fwdArgsAt (shortAtlas L0 hu) i D Δ (Fin.append xp e)) := by
  have hroom := cXf_room L0 hu i j D M lib Δ Rf hRf xp e v w
  have hL : sLen D.spec (fwdArgsAt (shortAtlas L0 hu) i D Δ (Fin.append xp e)) = Δ := by
    show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) = _
    rw [argsFrom_length]; ring
  have hms : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  refine iterTransferX Bf _ Rf hRf Nf hF.N_pos M1 _ hx _ hroom ?_ ?_ hF.amp hF.param
    (le_trans hF.state (by linarith [Bf.wZ_pos]))
  · rw [hL]; exact lt_of_lt_of_le (by linarith) hF.len
  · rw [hL]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hms.le) hF.slope

/-- The backward trim transfer at system points over graph points. -/
theorem cIB_actual (hB : GFit Bb Nb M2 (2 * Δ) Rb) (hΔ : 0 < Δ) (hx : bwdArgsAt (shortAtlas L0 hu) j D Δ (Fin.append xp e) ∈ M2.domain)
    (v : Space 1) (w : Space (cNa nL nR k + 1)) :
    (cIB L0 hu i j D M lib Δ Bb Nb Rb hRb).eval (cZ L0 hu i j xp e v w) =
      M2.kernel.transfer (bwdArgsAt (shortAtlas L0 hu) j D Δ (Fin.append xp e)) := by
  have hroom := cXb_room L0 hu i j D M lib Δ Rb hRb xp e v w
  have hL : sLen D.reverse.spec (bwdArgsAt (shortAtlas L0 hu) j D Δ (Fin.append xp e)) = Δ := by
    show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) = _
    rw [argsFrom_length]; ring
  have hms : 0 < M2.maxSlope := by
    linarith [M2.maxSlope_large, D.reverse.spec.slopeLimit_nonnegative]
  refine iterTransferX Bb _ Rb hRb Nb hB.N_pos M2 _ hx _ hroom ?_ ?_ hB.amp hB.param
    (le_trans hB.state (by linarith [Bb.wZ_pos]))
  · rw [hL]; exact lt_of_lt_of_le (by linarith) hB.len
  · rw [hL]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hms.le) hB.slope

theorem transfer_abs_lt {S : MixedSpec} (M' : MixedRoom S) (x : MixedPoint S) (hx : x ∈ M'.domain) :
    |M'.kernel.transfer x| < S.stateRadius + |S.stateCenter| := by
  have h := M'.solution_center x hx 1 (right_mem_Icc.mpr zero_le_one)
  have h2 : M'.inRad + (S.stateRadius - M'.inRad) / 4 < S.stateRadius := by
    linarith [M'.inRad_small]
  show |M'.solution x 1| < _
  calc |M'.solution x 1| = |(M'.solution x 1 - S.stateCenter) + S.stateCenter| := by ring_nf
    _ ≤ |M'.solution x 1 - S.stateCenter| + |S.stateCenter| := abs_add_le _ _
    _ < S.stateRadius + |S.stateCenter| := by linarith

/-- Graph points over the admitted base lie in the further admitted set. -/
theorem cExt_actual (hR' : 0 < R') (hfit : CompFit D M1 M2 Δ Bf Nf Rf Bb Nb Rb R') (hΔ : 0 < Δ)
    (hx : Fin.append xp e ∈ compBase (shortAtlas L0 hu) i j D M1 M2 Δ M)
    (v : Space 1) (w : Space (cNa nL nR k + 1)) :
    cZ L0 hu i j xp e v w ∈ cExt (M := M) (lib := lib) L0 hu i j D Δ Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  have hF : fwdArgsAt (shortAtlas L0 hu) i D Δ (Fin.append xp e) ∈ M1.domain := hx.1.2.1
  have hB : bwdArgsAt (shortAtlas L0 hu) j D Δ (Fin.append xp e) ∈ M2.domain := hx.1.2.2
  set z := cZ L0 hu i j xp e v w
  refine ⟨?_, ?_, ?_⟩
  · -- forward tower
    have hroom := cXf_room L0 hu i j D M lib Δ Rf hRf xp e v w
    have hX : bundleRoom (cTf L0 hu i j D M lib Δ Rf hRf).G z ∈ M1.domain := by
      show bundleRoom ((cXf L0 hu i j (nL := nL) (nR := nR) Δ).bundle D Rf hRf) z ∈ _
      rw [hroom]; exact hF
    have hLen : sLen D.spec (bundleRoom (cTf L0 hu i j D M lib Δ Rf hRf).G z) < 2 * Δ := by
      show sLen D.spec (bundleRoom ((cXf L0 hu i j (nL := nL) (nR := nR) Δ).bundle D Rf hRf) z) < _
      rw [hroom]
      show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) < _
      rw [argsFrom_length]; linarith
    refine gV_actual _ Bf Nf M1 (2 * Δ) hfit.fF z hX hLen fun l => ?_
    have hX' := hX
    obtain ⟨hL0, hW0, hWs, -⟩ := hX'
    have eW : sSl D.spec (bundleRoom (cTf L0 hu i j D M lib Δ Rf hRf).G z) =
        (D.κ : ℝ) * (((cXf L0 hu i j (nL := nL) (nR := nR) Δ).A0e (Qc := Q)).eval z *
          ((cXf L0 hu i j (nL := nL) (nR := nR) Δ).lenE (Qc := Q)).eval z) := by
      rw [bundleSlope]; rfl
    have eL : sLen D.spec (bundleRoom (cTf L0 hu i j D M lib Δ Rf hRf).G z) =
        ((cXf L0 hu i j (nL := nL) (nR := nR) Δ).lenE (Qc := Q)).eval z := by
      rw [bundleLen]; rfl
    show |(D.β (D.σ (.inr l)) : ℝ) * (((cXf L0 hu i j (nL := nL) (nR := nR) Δ).A0e (Qc := Q)).eval z *
      ((cXf L0 hu i j (nL := nL) (nR := nR) Δ).lenE (Qc := Q)).eval z)| < Rf
    refine drift_abs_lt hRf eW hW0 hWs (lt_of_lt_of_le hLen le_rfl) hL0 ?_
    · exact fun hκ => le_trans (le_refl _) (hfit.dF l hκ)
  · -- backward tower
    have hroom := cXb_room L0 hu i j D M lib Δ Rb hRb xp e v w
    have hX : bundleRoom (cTb L0 hu i j D M lib Δ Rb hRb).G z ∈ M2.domain := by
      show bundleRoom ((cXb L0 hu i j (nL := nL) (nR := nR) Δ).bundle D.reverse Rb hRb) z ∈ _
      rw [hroom]; exact hB
    have hLen : sLen D.reverse.spec (bundleRoom (cTb L0 hu i j D M lib Δ Rb hRb).G z) < 2 * Δ := by
      show sLen D.reverse.spec (bundleRoom ((cXb L0 hu i j (nL := nL) (nR := nR) Δ).bundle D.reverse Rb hRb) z) < _
      rw [hroom]
      show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) < _
      rw [argsFrom_length]; linarith
    refine gV_actual _ Bb Nb M2 (2 * Δ) hfit.fB z hX hLen fun l => ?_
    have hX' := hX
    obtain ⟨hL0, hW0, hWs, -⟩ := hX'
    have eW : sSl D.reverse.spec (bundleRoom (cTb L0 hu i j D M lib Δ Rb hRb).G z) =
        (D.reverse.κ : ℝ) * (((cXb L0 hu i j (nL := nL) (nR := nR) Δ).A0e (Qc := Q)).eval z *
          ((cXb L0 hu i j (nL := nL) (nR := nR) Δ).lenE (Qc := Q)).eval z) := by
      rw [bundleSlope]; rfl
    show |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ) * (((cXb L0 hu i j (nL := nL) (nR := nR) Δ).A0e (Qc := Q)).eval z *
      ((cXb L0 hu i j (nL := nL) (nR := nR) Δ).lenE (Qc := Q)).eval z)| < Rb
    exact drift_abs_lt hRb eW hW0 hWs (lt_of_lt_of_le hLen le_rfl) hL0 (fun hκ => hfit.dB l hκ)
  · -- balls
    intro ι
    have hT := cIF_actual L0 hu i j D M1 M lib Δ Bf Nf Rf hRf xp e hfit.fF hΔ hF v w
    have hb := transfer_abs_lt M1 _ hF
    rcases ι with ⟨l, _ | _⟩ <;>
    · have hβ : |(D.β (D.σ l) : ℝ) * M1.kernel.transfer (fwdArgsAt (shortAtlas L0 hu) i D Δ
          (Fin.append xp e))| < R' := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _)) (hfit.ball l)
      simp only [cBall, posOne_eval, negOne_eval, TerminalExpression.eval]
      rw [hT]
      first
        | exact (ratePairs_of_abs hR' hβ).2
        | exact (ratePairs_of_abs hR' hβ).1

end Hilbert16.TerminalAnnuli
