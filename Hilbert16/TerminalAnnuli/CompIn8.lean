import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompArgs
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.CompIn2
import Hilbert16.TerminalAnnuli.CompIn3
import Hilbert16.TerminalAnnuli.CompIn4
import Hilbert16.TerminalAnnuli.CompIn5
import Hilbert16.TerminalAnnuli.CompIn6
import Hilbert16.TerminalAnnuli.CompIn7
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.LBData
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LBLetter
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.RoomMargins
import Hilbert16.TerminalAnnuli.ShortAct
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Terminal letter systems of trimmed logarithmic letters

The letter-specific inputs of a trimmed letter, its terminal letter system,
and the existence of such systems for trimmed letters with fitted large
rooms over any literal atlas.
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

theorem cOut_actual (hfit : CompFit D M1 M2 Δ Bf Nf Rf Bb Nb Rb R') (hΔ : 0 < Δ)
    (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (hx : Fin.append xp e ∈ compBase (shortAtlas L0 hu) i j D M1 M2 Δ M) :
    (cOut L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb).eval
      (cZ L0 hu i j xp e (cVB L0 hu i j D M lib Δ xp e) 0) =
      compOutput (shortAtlas L0 hu) i j D M1 M2 Δ (Fin.append xp e) := by
  have hF : fwdArgsAt (shortAtlas L0 hu) i D Δ (Fin.append xp e) ∈ M1.domain := hx.1.2.1
  have hB : bwdArgsAt (shortAtlas L0 hu) j D Δ (Fin.append xp e) ∈ M2.domain := hx.1.2.2
  have hTF := cIF_actual L0 hu i j D M1 M lib Δ Bf Nf Rf hRf xp e hfit.fF hΔ hF
    (cVB L0 hu i j D M lib Δ xp e) 0
  have hTB := cIB_actual L0 hu i j D M2 M lib Δ Bb Nb Rb hRb xp e hfit.fB hΔ hB
    (cVB L0 hu i j D M lib Δ xp e) 0
  obtain ⟨h0, h1, h2, h3⟩ := lgv_val L0 hu i j (k := k) (r := r) (Fin.append xp e)
  obtain ⟨-, ha, -⟩ := cZ_vals L0 hu i j (nL := nL) (nR := nR) xp e (cVB L0 hu i j D M lib Δ xp e) 0
  simp only [cZ] at ha hTF hTB
  simp only [cOut, cV1, cV2, TerminalExpression.eval, cZ, lbPt_tie, lbPt_b, hTF, hTB, ha]
  rw [cVB_eq L0 hu i j D M lib Δ xp e]
  simp only [compOutput, cv1, cv2, fwdPass, bwdPass, fwdArgsAt, bwdArgsAt, h1, h3]
  ring

/-- The letter-specific inputs of a trimmed letter. -/
def compInput (hfit : CompFit D M1 M2 Δ Bf Nf Rf Bb Nb Rb R') (hΔ : 0 < Δ) :
    LBInput L0 hu i j 1 (cNa nL nR k) (compPresentation (shortAtlas L0 hu) i j D M1 M2 Δ M) where
  cc := 1
  Qc := Q
  Ext := cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R'
  Ext_open := cExt_open L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hfit.fF.N_pos hfit.fB.N_pos
  ψB := cψB L0 hu i j D M lib Δ
  ψE := cψE L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR'
  ψB_reg := fun z _ q => cψB_reg L0 hu i j D M lib Δ z q
  ψ_reg := cψE_reg L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' hfit.fF.N_pos hfit.fB.N_pos
  ψB_inv := fun xp e bi bj lg v w v' w' q => cψB_inv L0 hu i j D M lib Δ xp e bi bj lg v v' w w' q
  ψ_inv := cψE_inv L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' hfit.fF.N_pos hfit.fB.N_pos
  Ext_inv := fun xp e bi bj lg v w v' w' h =>
    cExt_inv L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hfit.fF.N_pos hfit.fB.N_pos
      xp e bi bj lg v v' w w' h
  Adm := cAdm L0 hu i j D M lib
  Adm_open := cAdm_open L0 hu i j D M lib
  T0 := cT0 L0 hu i j D M lib
  T0_reg := fun z _ hA => cT0_reg L0 hu i j D M lib z hA
  T0_eval := fun xp e bi bj lg v w _ _ => cT0_eval L0 hu i j D M lib xp e bi bj lg v w
  kernel_adm := fun xp e bi bj lg v w hA => by
    have h := cAdm_args L0 hu i j D M lib _ hA
    simp only [cArgIdx, lbPt_s2] at h
    exact h
  mCount := Fintype.card (cExtIdx nL nR k Nf Nb)
  m := fun q => cExtM L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ((Fintype.equivFin _).symm q)
  m_reg := fun z hz q => cExtM_reg L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R'
    hfit.fF.N_pos hfit.fB.N_pos z hz _
  m_pos := fun z hz q => cExtM_pos L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' z hz _
  complete := fun zs b _ hlim hm => cExt_complete L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R'
    hfit.fF.N_pos hfit.fB.N_pos zs b hlim fun ι => by
      obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
      exact ⟨c, hc, fun n => by simpa using h n⟩
  aCount := Fintype.card (RoomIdx D.spec)
  am := fun q => roomM (Qc := Q) (cArgIdx L0 hu i j D) M ((Fintype.equivFin _).symm q)
  am_reg := fun z _ q => roomM_regular _ M z _
  am_pos := fun z hz q => hz _
  am_complete := fun zs b _ hlim hm ι => by
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact pos_of_limit ((roomM_cont _ M ι).continuousAt) hlim ⟨c, hc, fun n => by simpa using h n⟩
  base_charts := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [piL_eq]; exact hx.1.1.1
    · rw [piR_eq]; exact hx.1.1.2
  act_ext := fun xp e hx => cExt_actual L0 hu i j D M1 M2 M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' xp e
    hR' hfit hΔ hx 0 0
  act_adm := fun xp e hx => by
    show ∀ ι, _
    have hv := cArgs_vec L0 hu i j D M1 M2 M lib Δ Bf Nf Rf hRf Bb Nb Rb R' hR' xp e hfit hΔ hx
    rw [roomM_iff]
    have e1 : (fun q => lbPt L0 hu i j 1 (cNa nL nR k) xp e (bI L0 hu i (Fin.append xp e))
        (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e))
        (fun q => (cψB L0 hu i j D M lib Δ q).eval (cZ L0 hu i j xp e 0 0))
        (fun q => (cψE L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval
          (cZ L0 hu i j xp e (cVB L0 hu i j D M lib Δ xp e) 0)) (cArgIdx L0 hu i j D q)) =
        fun q => (cArgs L0 hu i j D M lib Δ Bf Nf Rf hRf R' hR' q).eval
          (cZ L0 hu i j xp e (cVB L0 hu i j D M lib Δ xp e) 0) := by
      funext q
      simp only [cArgIdx, lbPt_s2, cψE]
      erw [Fin.append_left]
    rw [e1, hv]
    exact hx.2.1
  arg_id := fun xp e hx q => by
    have hv := cArgs_vec L0 hu i j D M1 M2 M lib Δ Bf Nf Rf hRf Bb Nb Rb R' hR' xp e hfit hΔ hx
    simp only [cψE, Fin.append_left]
    exact congrFun hv q
  out_id := fun xp e hx => by
    simp only [cψE, Fin.append_right]
    exact cOut_actual L0 hu i j D M1 M2 M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hfit hΔ xp e hx

/-- The terminal letter system of a trimmed letter. -/
def compSystem (hfit : CompFit D M1 M2 Δ Bf Nf Rf Bb Nb Rb R') (hΔ : 0 < Δ) :
    TerminalLetterSystem (compPresentation (shortAtlas L0 hu) i j D M1 M2 Δ M) :=
  lbSystem L0 hu i j 1 (cNa nL nR k)
    (compInput L0 hu i j D M1 M2 M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' hfit hΔ)

#print axioms compSystem

end Hilbert16.TerminalAnnuli
