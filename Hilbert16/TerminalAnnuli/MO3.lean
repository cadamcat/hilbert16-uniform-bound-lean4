import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LGAvoid
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerMargins
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG3
import Hilbert16.TerminalAnnuli.MO1
import Hilbert16.TerminalAnnuli.MO2
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Mixed-trimmed one-rate letters: block invariance and the kernel row

The auxiliary ties read neither explicit block, the argument and output ties
and the margins do not read the second-stage block, and the kernel row is
regular on the one-rate admission set of the argument coordinates.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR oL oR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
  (M : LayerRoom LO.spec) (hthr : 0 < M.thr)
  (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)))
variable (Δ : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => moCall L0 hu i j N Z LO M hthr lib
local notation "NA" => oNa oL oR N.factor.ordinaryCount Z.S0.card

section Avoid

variable {s : Fin (moDim L0 hu i j N Z (oL := oL) (oR := oR))}
  (hT : ∀ t, moT L0 hu i j N Z (oL := oL) (oR := oR) t ≠ s)
  (hX : ∀ q, moX L0 hu i j N Z (oL := oL) (oR := oR) q ≠ s)
  (hB : ∀ q, moB L0 hu i j N Z (oL := oL) (oR := oR) q ≠ s)
  (hD : moDr L0 hu i j N Z (oL := oL) (oR := oR) ≠ s)

include hT hX hB in
theorem moXf_avoids : (moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).Avoids s :=
  ⟨hT 0, hT 0, hB 0, hB 2, fun _ => hX _, fun _ => hX _⟩

include hT hX hB in
theorem moXb_avoids : (moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).Avoids s :=
  ⟨hT 2, hT 2, hB 1, hB 2, fun _ => hX _, fun _ => hX _⟩

include hT hX hB in
theorem moIF_avoid (hNf : 0 < Nf) : AvoidsCoord (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf) s := by
  have hNr : (Nf : ℝ) ≠ 0 := by exact_mod_cast hNf.ne'
  exact iterExprX_avoid Bf (ArgsData.bundle_avoid (Qc := Q) D Rf hRf
    (moXf_avoids L0 hu i j N Z Δ hT hX hB)) Rf hRf Nf hNr Nf

include hT hX hB in
theorem moIB_avoid (hNb : 0 < Nb) : AvoidsCoord (moIB L0 hu i j N Z D LO M hthr lib Δ Bb Nb Rb hRb) s := by
  have hNr : (Nb : ℝ) ≠ 0 := by exact_mod_cast hNb.ne'
  exact iterExprX_avoid Bb (ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb
    (moXb_avoids L0 hu i j N Z Δ hT hX hB)) Rb hRb Nb hNr Nb

include hT in
theorem moLenE_avoid : AvoidsCoord (moLenE L0 hu i j N Z LO M hthr lib Δ) s :=
  avoidsCoord_add (avoidsCoord_coordinate (hT 2)) (avoidsCoord_add
    (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hT 0))) (avoidsCoord_constant _ _))

include hT hX hB in
theorem moAmp_avoid (hNf : 0 < Nf) (c : ℝ) (w : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hw : w s = 0) (β : ℝ) (q : Fin N.profiles.count) :
    AvoidsCoord (moAmp L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' c w β q) s :=
  avoidsCoord_mul (avoidsCoord_coordinate (hX _)) (avoidsCoord_mul (avoidsCoord_affine hw)
    (avoidsCoord_analytic fun _ => avoidsCoord_mul (avoidsCoord_constant _ _)
      (moIF_avoid L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf hT hX hB hNf)))

include hT hX hB hD in
theorem moψE_avoid (hNf : 0 < Nf) (hNb : 0 < Nb) (q : Fin (NA + 1)) :
    AvoidsCoord (moψE L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q) s := by
  have hF := moIF_avoid L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf hT hX hB hNf
  have hBw := moIB_avoid L0 hu i j N Z D LO M hthr lib Δ Bb Nb Rb hRb hT hX hB hNb
  have hL := moLenE_avoid L0 hu i j N Z LO M hthr lib Δ hT
  have hAL : ∀ q, AvoidsCoord (moAmpL L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' q) s :=
    fun q => moAmp_avoid L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' hT hX hB hNf _ _
      (by simp [supp1_avoid (hT 0), supp1_avoid (hB 0), supp1_avoid (hB 2)]) _ q
  have hAR : ∀ q, AvoidsCoord (moAmpR L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' q) s :=
    fun q => moAmp_avoid L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' hT hX hB hNf _ _
      (by simp [supp1_avoid (hT 2), supp1_avoid (hB 0), supp1_avoid (hB 2), supp1_avoid hD]) _ q
  refine Fin.addCases (fun q1 => ?_) (fun _ => ?_) q
  · simp only [moψE, Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_) (Fin.addCases (fun l => ?_)
      (Fin.addCases (fun _ => ?_) (fun t => ?_)))) q1
    · simp only [moArgs, Fin.addCases_left]
      exact avoidsCoord_mul (avoidsCoord_constant _ _) hL
    · simp only [moArgs, Fin.addCases_left, Fin.addCases_right]
      exact hAL _
    · simp only [moArgs, Fin.addCases_left, Fin.addCases_right]
      exact hAR _
    · simp only [moArgs, Fin.addCases_left, Fin.addCases_right]
      exact avoidsCoord_constant _ _
    · simp only [moArgs, Fin.addCases_right]
      induction t using Fin.lastCases with
      | last =>
        simp only [moParE, Fin.lastCases_last]
        exact avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate hD)
      | cast t =>
        simp only [moParE, Fin.lastCases_castSucc]
        refine Fin.addCases (fun u => ?_) (fun s' => ?_) t
        · simp only [Fin.addCases_left]
          induction u using Fin.lastCases with
          | last => simp only [Fin.lastCases_last]; exact avoidsCoord_coordinate (hB 2)
          | cast l => simp only [Fin.lastCases_castSucc]; exact avoidsCoord_coordinate (hX _)
        · simp only [Fin.addCases_right]
          exact hAL _
  · simp only [moψE, Fin.append_right, moOut, moV1, moV2]
    exact avoidsCoord_add (avoidsCoord_add (avoidsCoord_coordinate (hB 1)) (avoidsCoord_add
        (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB 2))) hBw))
      (avoidsCoord_add (avoidsCoord_mul (avoidsCoord_constant _ _)
        (avoidsCoord_add (avoidsCoord_coordinate (hB 0)) (avoidsCoord_add
          (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB 2))) hF)))
        (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate hD)))

include hT hX hB in
theorem moM_avoid (hNf : 0 < Nf) (hNb : 0 < Nb) (ι) :
    AvoidsCoord (moM L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι) s := by
  have hF := moIF_avoid L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf hT hX hB hNf
  have gF := ArgsData.bundle_avoid (Qc := Q) D Rf hRf (moXf_avoids L0 hu i j N Z Δ hT hX hB)
  have gB := ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb (moXb_avoids L0 hu i j N Z Δ hT hX hB)
  have dF : ∀ l, AvoidsCoord ((moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).driftE (Qc := Q) D l) s :=
    fun l => ArgsData.driftE_avoid D (moXf_avoids L0 hu i j N Z Δ hT hX hB) l
  have dB : ∀ l, AvoidsCoord ((moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).driftE (Qc := Q)
      D.reverse l) s := fun l => ArgsData.driftE_avoid D.reverse (moXb_avoids L0 hu i j N Z Δ hT hX hB) l
  rcases ι with (ι | ι | ι) | ((ι | m | m) | (ι | m | m) | ⟨l, _ | _⟩)
  · exact ballM_avoid _ _ _ (mgSArgs_avoid L0 hu i j N Z 1 NA Q hT hX 1) ι
  · exact ballM_avoid _ _ _ (mgSArgs_avoid L0 hu i j N Z 1 NA Q hT hX 3) ι
  · exact ballM_avoid _ _ _ (mgBArgs_avoid L0 hu i j N Z 1 NA Q hT hX) ι
  · exact uM_avoid (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf hNf gF dF ι
  · exact (inputs_avoid (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf hNf gF m).1
  · exact (inputs_avoid (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf hNf gF m).2
  · exact uM_avoid (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb hNb gB dB ι
  · exact (inputs_avoid (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb hNb gB m).1
  · exact (inputs_avoid (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb hNb gB m).2
  · exact avoidsCoord_add (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hF) (avoidsCoord_constant _ _))
  · exact avoidsCoord_add (avoidsCoord_constant _ _) (avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hF) (avoidsCoord_constant _ _)))

end Avoid

section Inv

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)

local notation "PT" => lgPt L0 i j (mbP L0 hu N Z) (3 + 1) NA

theorem moψB_inv (v v' : Space (3 + 1)) (w w' : Space (NA + 1)) (q : Fin (3 + 1)) :
    (moψB L0 hu i j N Z LO M hthr lib Δ q).eval (PT xp e bi bj lg v w) =
      (moψB L0 hu i j N Z LO M hthr lib Δ q).eval (PT xp e bi bj lg v' w') := by
  have gen : ∀ s : Fin (moDim L0 hu i j N Z (oL := oL) (oR := oR)),
      (∀ t, moT L0 hu i j N Z (oL := oL) (oR := oR) t ≠ s) →
      (∀ p, moX L0 hu i j N Z (oL := oL) (oR := oR) p ≠ s) →
      AvoidsCoord (moψB L0 hu i j N Z LO M hthr lib Δ q) s := by
    intro s hT hX
    refine Fin.addCases (fun q3 => ?_) (fun _ => ?_) q
    · simp only [moψB, Fin.append_left]
      exact mgψ3_avoid L0 hu i j N Z 1 NA Q hT hX q3
    · simp only [moψB, Fin.append_right]
      exact avoidsCoord_mul (mgψ3_avoid L0 hu i j N Z 1 NA Q hT hX 2)
        (moLenE_avoid L0 hu i j N Z LO M hthr lib Δ hT)
  refine lg_eval_blocks_irrel L0 i j _ (3 + 1) NA _ (fun q' => ?_) (fun q' => ?_) xp e bi bj lg v v' w w'
  · exact gen _ (fun t => lgTieI_ne_B L0 i j _ _ _ t q') (fun p => lgP_ne_B L0 i j _ _ _ p q')
  · exact gen _ (fun t => lgTieI_ne_S2 L0 i j _ _ _ t q') (fun p => lgP_ne_S2 L0 i j _ _ _ p q')

theorem moψE_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (v : Space (3 + 1)) (w w' : Space (NA + 1))
    (q : Fin (NA + 1)) :
    (moψE L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval (PT xp e bi bj lg v w) =
      (moψE L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval
        (PT xp e bi bj lg v w') :=
  lg_eval_s2_irrel L0 i j _ (3 + 1) NA _ (fun q' => moψE_avoid L0 hu i j N Z D LO M hthr lib Δ
    Bf Nf Rf hRf Bb Nb Rb hRb R' hR' (fun t => lgTieI_ne_S2 L0 i j _ _ _ t q')
    (fun p => lgP_ne_S2 L0 i j _ _ _ p q') (fun _ => lgB_ne_S2 L0 i j _ _ _ _ q')
    (lgB_ne_S2 L0 i j _ _ _ _ q') hNf hNb q) xp e bi bj lg v w w'

theorem moExt_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (v : Space (3 + 1)) (w w' : Space (NA + 1))
    (hz : PT xp e bi bj lg v w ∈ moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') :
    PT xp e bi bj lg v w' ∈ moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  rw [moExt_iff] at hz ⊢
  intro ι
  rw [← lg_eval_s2_irrel L0 i j _ (3 + 1) NA _ (fun q' => moM_avoid L0 hu i j N Z D LO M hthr lib Δ
    Bf Nf Rf hRf Bb Nb Rb hRb R' (fun t => lgTieI_ne_S2 L0 i j _ _ _ t q')
    (fun p => lgP_ne_S2 L0 i j _ _ _ p q') (fun _ => lgB_ne_S2 L0 i j _ _ _ _ q') hNf hNb ι)
    xp e bi bj lg v w w']
  exact hz ι

end Inv

section Kernel

/-- The argument coordinates. -/
def moArgIdx (q : Fin NA) : Fin (moDim L0 hu i j N Z (oL := oL) (oR := oR)) :=
  moS2 L0 hu i j N Z (Fin.castAdd 1 q)

/-- The kernel admission set. -/
def moAdm : Set (Space (moDim L0 hu i j N Z (oL := oL) (oR := oR))) :=
  {z | ∀ ι, 0 < (lroomM (Qc := Q) (moArgIdx L0 hu i j N Z) M ι).eval z}

theorem moAdm_open : IsOpen (moAdm L0 hu i j N Z LO M hthr lib) := by
  have e : moAdm L0 hu i j N Z LO M hthr lib =
      ⋂ ι, {z | 0 < (lroomM (Qc := Q) (moArgIdx L0 hu i j N Z) M ι).eval z} := by
    ext z; simp [moAdm]
  rw [e]
  exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (lroomM_cont _ M ι)

theorem moAdm_args (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ moAdm L0 hu i j N Z LO M hthr lib) :
    (fun q => z (moArgIdx L0 hu i j N Z q)) ∈ M.domain := by
  have h : ∀ ι, 0 < (lroomM (Qc := Q) (moArgIdx L0 hu i j N Z (oL := oL) (oR := oR)) M ι).eval z := hz
  exact (lroomM_iff (Qc := Q) _ M z).mp h

theorem moT0_reg (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ moAdm L0 hu i j N Z LO M hthr lib) : (moT0 L0 hu i j N Z LO M hthr lib).RegularAt z :=
  ⟨trivial, ⟨trivial, moAdm_args L0 hu i j N Z LO M hthr lib z hz⟩⟩

theorem moT0_eval (xp : Space (mbP L0 hu N Z)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space (3 + 1))
    (w : Space (NA + 1)) :
    (moT0 L0 hu i j N Z LO M hthr lib).eval (lgPt L0 i j (mbP L0 hu N Z) (3 + 1) NA xp e bi bj lg v w) =
      w (Fin.natAdd NA 0) - M.kernel.transfer (fun q => w (Fin.castAdd 1 q)) := by
  simp only [moT0, TerminalExpression.eval, lgPt_s2, independentJet]
  show _ + -1 * M.kernel.transfer (fun q => lgPt L0 i j (mbP L0 hu N Z) (3 + 1) NA xp e bi bj lg v w
    (moS2 L0 hu i j N Z (Fin.castAdd 1 q))) = _
  simp only [lgPt_s2]
  ring

end Kernel

end Hilbert16.TerminalAnnuli
