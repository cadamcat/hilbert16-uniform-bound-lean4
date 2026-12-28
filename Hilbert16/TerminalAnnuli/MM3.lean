import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.CompIn4
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LGAvoid
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG3
import Hilbert16.TerminalAnnuli.MM1
import Hilbert16.TerminalAnnuli.MM2
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.RoomMargins
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Trimmed mixed letters: block invariance and the kernel row

The auxiliary ties and the auxiliary admitted set read neither explicit
block, the argument and output ties and the margins do not read the
second-stage block, and the kernel row is regular on the mixed admission set
of the argument coordinates.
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
variable {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (ΔW κr : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => mmCall L0 hu i j N Z D M lib
local notation "NA" => cNa mL mR N.factor.ordinaryCount

section Avoid

variable {s : Fin (mmDim L0 hu i j N Z (mL := mL) (mR := mR))}
  (hT : ∀ t, mmT L0 hu i j N Z (mL := mL) (mR := mR) t ≠ s)
  (hX : ∀ q, mmX L0 hu i j N Z (mL := mL) (mR := mR) q ≠ s)
  (hB : ∀ q, mmB L0 hu i j N Z (mL := mL) (mR := mR) q ≠ s)
  (hB2 : ∀ q, mmB2 L0 hu i j N Z (mL := mL) (mR := mR) q ≠ s)

include hT hX in
theorem mmKP_avoid : AvoidsCoord (mmKP L0 hu i j N Z D M lib κr) s :=
  avoidsCoord_mul (avoidsCoord_constant _ _) (mgψ3_avoid L0 hu i j N Z 3 NA Q hT hX 2)

include hT hX in
theorem mmψB_avoid (q : Fin (3 + 3)) : AvoidsCoord (mmψB L0 hu i j N Z D M lib ΔW κr q) s := by
  have hK := mmKP_avoid L0 hu i j N Z D M lib κr hT hX
  have hτ : AvoidsCoord (mmTau L0 hu i j N Z D M lib ΔW κr) s :=
    avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_inv hK)
  refine Fin.addCases (fun q3 => ?_) (fun q' => ?_) q
  · simp only [mmψB, Fin.append_left]
    exact mgψ3_avoid L0 hu i j N Z 3 NA Q hT hX q3
  · simp only [mmψB, Fin.append_right]
    fin_cases q'
    · exact avoidsCoord_add (avoidsCoord_coordinate (hT 0)) hτ
    · exact avoidsCoord_add (avoidsCoord_coordinate (hT 2))
        (avoidsCoord_mul (avoidsCoord_constant _ _) hτ)
    · exact avoidsCoord_add (avoidsCoord_mul (mgψ3_avoid L0 hu i j N Z 3 NA Q hT hX 2)
        (avoidsCoord_add (avoidsCoord_coordinate (hT 2)) (avoidsCoord_mul (avoidsCoord_constant _ _)
          (avoidsCoord_coordinate (hT 0))))) (avoidsCoord_constant _ _)

include hT hX hB hB2 in
theorem mmXf_avoids : (mmXf L0 hu i j N Z (mL := mL) (mR := mR)).Avoids s :=
  ⟨hT 0, hB2 0, hB 0, hB 2, fun _ => hX _, fun _ => hX _⟩

include hT hX hB hB2 in
theorem mmXb_avoids : (mmXb L0 hu i j N Z (mL := mL) (mR := mR)).Avoids s :=
  ⟨hT 2, hB2 1, hB 1, hB 2, fun _ => hX _, fun _ => hX _⟩

include hT hX hB hB2 in
theorem mmIF_avoid (hNf : 0 < Nf) : AvoidsCoord (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf) s := by
  have hNr : (Nf : ℝ) ≠ 0 := by exact_mod_cast hNf.ne'
  exact iterExprX_avoid Bf (ArgsData.bundle_avoid (Qc := Q) D Rf hRf
    (mmXf_avoids L0 hu i j N Z hT hX hB hB2)) Rf hRf Nf hNr Nf

include hT hX hB hB2 in
theorem mmIB_avoid (hNb : 0 < Nb) : AvoidsCoord (mmIB L0 hu i j N Z D M lib Bb Nb Rb hRb) s := by
  have hNr : (Nb : ℝ) ≠ 0 := by exact_mod_cast hNb.ne'
  exact iterExprX_avoid Bb (ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb
    (mmXb_avoids L0 hu i j N Z hT hX hB hB2)) Rb hRb Nb hNr Nb

include hT hX hB hB2 in
theorem mmAmp_avoid (hNf : 0 < Nf) (c : ℝ) (w : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hw : w s = 0) (q : Fin N.profiles.count) :
    AvoidsCoord (mmAmp L0 hu i j N Z D M lib Bf Nf Rf hRf R' hR' c w q) s :=
  avoidsCoord_mul (avoidsCoord_coordinate (hX _)) (avoidsCoord_mul (avoidsCoord_affine hw)
    (avoidsCoord_analytic fun _ => avoidsCoord_mul (avoidsCoord_constant _ _)
      (mmIF_avoid L0 hu i j N Z D M lib Bf Nf Rf hRf hT hX hB hB2 hNf)))

include hT hX hB hB2 in
theorem mmψE_avoid (hNf : 0 < Nf) (hNb : 0 < Nb) (q : Fin (NA + 1)) :
    AvoidsCoord (mmψE L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q) s := by
  have hF := mmIF_avoid L0 hu i j N Z D M lib Bf Nf Rf hRf hT hX hB hB2 hNf
  have hBw := mmIB_avoid L0 hu i j N Z D M lib Bb Nb Rb hRb hT hX hB hB2 hNb
  refine Fin.addCases (fun q1 => ?_) (fun _ => ?_) q
  · simp only [mmψE, Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_)
      (Fin.addCases (fun l => ?_) (Fin.addCases (fun _ => ?_) (fun t => ?_))))) q1
    · simp only [mmArgs, Fin.addCases_left]
      exact avoidsCoord_add (avoidsCoord_coordinate (hB2 1))
        (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB2 0)))
    · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right]
      exact avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB2 2))
    · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right, mmAmpL]
      exact mmAmp_avoid L0 hu i j N Z D M lib Bf Nf Rf hRf R' hR' hT hX hB hB2 hNf _ _
        (by simp [supp1_avoid (hB2 0), supp1_avoid (hB 0)]) _
    · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right, mmAmpR]
      exact mmAmp_avoid L0 hu i j N Z D M lib Bf Nf Rf hRf R' hR' hT hX hB hB2 hNf _ _
        (by simp [supp1_avoid (hB2 1), supp1_avoid (hB 0), supp1_avoid (hB2 2)]) _
    · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right]
      exact avoidsCoord_constant _ _
    · simp only [mmArgs, Fin.addCases_right]
      induction t using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; exact avoidsCoord_coordinate (hB 2)
      | cast l => simp only [Fin.lastCases_castSucc]; exact avoidsCoord_coordinate (hX _)
  · simp only [mmψE, Fin.append_right, mmOut, mmV1, mmV2]
    exact avoidsCoord_add (avoidsCoord_add (avoidsCoord_coordinate (hB 1))
        (avoidsCoord_add (avoidsCoord_constant _ _) hBw))
      (avoidsCoord_add (avoidsCoord_mul (avoidsCoord_constant _ _)
        (avoidsCoord_add (avoidsCoord_coordinate (hB 0)) (avoidsCoord_add
          (avoidsCoord_constant _ _) hF)))
        (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB2 2))))

include hT hX hB hB2 in
theorem mmM_avoid (hNf : 0 < Nf) (hNb : 0 < Nb) (ι) :
    AvoidsCoord (mmM L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' ι) s := by
  have hF := mmIF_avoid L0 hu i j N Z D M lib Bf Nf Rf hRf hT hX hB hB2 hNf
  have gF := ArgsData.bundle_avoid (Qc := Q) D Rf hRf (mmXf_avoids L0 hu i j N Z hT hX hB hB2)
  have gB := ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb
    (mmXb_avoids L0 hu i j N Z hT hX hB hB2)
  have dF : ∀ l, AvoidsCoord ((mmXf L0 hu i j N Z (mL := mL) (mR := mR)).driftE (Qc := Q) D l) s :=
    fun l => ArgsData.driftE_avoid D (mmXf_avoids L0 hu i j N Z hT hX hB hB2) l
  have dB : ∀ l, AvoidsCoord ((mmXb L0 hu i j N Z (mL := mL) (mR := mR)).driftE (Qc := Q)
      D.reverse l) s := fun l =>
    ArgsData.driftE_avoid D.reverse (mmXb_avoids L0 hu i j N Z hT hX hB hB2) l
  rcases ι with ((ι | ι | ι) | _) | ((ι | m | m) | (ι | m | m) | ⟨l, _ | _⟩)
  · exact ballM_avoid _ _ _ (mgSArgs_avoid L0 hu i j N Z 3 NA Q hT hX 1) ι
  · exact ballM_avoid _ _ _ (mgSArgs_avoid L0 hu i j N Z 3 NA Q hT hX 3) ι
  · exact ballM_avoid _ _ _ (mgBArgs_avoid L0 hu i j N Z 3 NA Q hT hX) ι
  · exact mmKP_avoid L0 hu i j N Z D M lib κr hT hX
  · exact uM_avoid (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf hNf gF dF ι
  · exact (inputs_avoid (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf hNf gF m).1
  · exact (inputs_avoid (mmTf L0 hu i j N Z D M lib Rf hRf) Bf Nf hNf gF m).2
  · exact uM_avoid (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb hNb gB dB ι
  · exact (inputs_avoid (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb hNb gB m).1
  · exact (inputs_avoid (mmTb L0 hu i j N Z D M lib Rb hRb) Bb Nb hNb gB m).2
  · exact avoidsCoord_add (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hF) (avoidsCoord_constant _ _))
  · exact avoidsCoord_add (avoidsCoord_constant _ _) (avoidsCoord_mul (avoidsCoord_constant _ _)
      (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hF) (avoidsCoord_constant _ _)))

end Avoid

section Inv

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)

local notation "PT" => lgPt L0 i j (mbP L0 hu N Z) (3 + 3) NA

theorem mmψB_inv (v v' : Space (3 + 3)) (w w' : Space (NA + 1)) (q : Fin (3 + 3)) :
    (mmψB L0 hu i j N Z D M lib ΔW κr q).eval (PT xp e bi bj lg v w) =
      (mmψB L0 hu i j N Z D M lib ΔW κr q).eval (PT xp e bi bj lg v' w') :=
  lg_eval_blocks_irrel L0 i j _ (3 + 3) NA _
    (fun q' => mmψB_avoid L0 hu i j N Z D M lib ΔW κr (fun t => lgTieI_ne_B L0 i j _ _ _ t q')
      (fun p => lgP_ne_B L0 i j _ _ _ p q') q)
    (fun q' => mmψB_avoid L0 hu i j N Z D M lib ΔW κr (fun t => lgTieI_ne_S2 L0 i j _ _ _ t q')
      (fun p => lgP_ne_S2 L0 i j _ _ _ p q') q) xp e bi bj lg v v' w w'

theorem mmExtB_inv (v v' : Space (3 + 3)) (w w' : Space (NA + 1))
    (hz : PT xp e bi bj lg v w ∈ mmExtB L0 hu i j N Z D M lib κr) :
    PT xp e bi bj lg v' w' ∈ mmExtB L0 hu i j N Z D M lib κr := by
  refine ⟨mgExtB_inv L0 hu i j N Z 3 NA Q xp e bi bj lg v v' w w' hz.1, ?_⟩
  rw [← lg_eval_blocks_irrel L0 i j _ (3 + 3) NA _
    (fun q' => mmKP_avoid L0 hu i j N Z D M lib κr (fun t => lgTieI_ne_B L0 i j _ _ _ t q')
      (fun p => lgP_ne_B L0 i j _ _ _ p q'))
    (fun q' => mmKP_avoid L0 hu i j N Z D M lib κr (fun t => lgTieI_ne_S2 L0 i j _ _ _ t q')
      (fun p => lgP_ne_S2 L0 i j _ _ _ p q')) xp e bi bj lg v v' w w']
  exact hz.2

theorem mmψE_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (v : Space (3 + 3)) (w w' : Space (NA + 1))
    (q : Fin (NA + 1)) :
    (mmψE L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval
        (PT xp e bi bj lg v w) =
      (mmψE L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval
        (PT xp e bi bj lg v w') :=
  lg_eval_s2_irrel L0 i j _ (3 + 3) NA _ (fun q' => mmψE_avoid L0 hu i j N Z D M lib ΔW κr
    Bf Nf Rf hRf Bb Nb Rb hRb R' hR' (fun t => lgTieI_ne_S2 L0 i j _ _ _ t q')
    (fun p => lgP_ne_S2 L0 i j _ _ _ p q') (fun _ => lgB_ne_S2 L0 i j _ _ _ _ q')
    (fun _ => lgB_ne_S2 L0 i j _ _ _ _ q') hNf hNb q) xp e bi bj lg v w w'

theorem mmExt_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (v : Space (3 + 3)) (w w' : Space (NA + 1))
    (hz : PT xp e bi bj lg v w ∈ mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R') :
    PT xp e bi bj lg v w' ∈ mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  rw [mmExt_iff] at hz ⊢
  intro ι
  rw [← lg_eval_s2_irrel L0 i j _ (3 + 3) NA _ (fun q' => mmM_avoid L0 hu i j N Z D M lib κr
    Bf Nf Rf hRf Bb Nb Rb hRb R' (fun t => lgTieI_ne_S2 L0 i j _ _ _ t q')
    (fun p => lgP_ne_S2 L0 i j _ _ _ p q') (fun _ => lgB_ne_S2 L0 i j _ _ _ _ q')
    (fun _ => lgB_ne_S2 L0 i j _ _ _ _ q') hNf hNb ι) xp e bi bj lg v w w']
  exact hz ι

end Inv

section Kernel

/-- The argument coordinates. -/
def mmArgIdx (q : Fin (1 + (1 + (D.spec.left.count + (D.spec.right.count +
    (1 + D.spec.ordinaryDimension)))))) : Fin (mmDim L0 hu i j N Z (mL := mL) (mR := mR)) :=
  mmS2 L0 hu i j N Z (Fin.castAdd 1 q)

/-- The kernel admission set. -/
def mmAdm : Set (Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR))) :=
  {z | ∀ ι, 0 < (roomM (Qc := Q) (mmArgIdx L0 hu i j N Z D) M ι).eval z}

theorem mmAdm_open : IsOpen (mmAdm L0 hu i j N Z D M lib) := by
  have e : mmAdm L0 hu i j N Z D M lib =
      ⋂ ι, {z | 0 < (roomM (Qc := Q) (mmArgIdx L0 hu i j N Z D) M ι).eval z} := by
    ext z; simp [mmAdm]
  rw [e]
  exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (roomM_cont _ M ι)

theorem mmAdm_args (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mmAdm L0 hu i j N Z D M lib) :
    (fun q => z (mmArgIdx L0 hu i j N Z D q)) ∈ M.domain :=
  (roomM_iff (Qc := Q) (mmArgIdx L0 hu i j N Z D) M z).mp hz

theorem mmT0_reg (z : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)))
    (hz : z ∈ mmAdm L0 hu i j N Z D M lib) : (mmT0 L0 hu i j N Z D M lib).RegularAt z :=
  ⟨trivial, ⟨trivial, mmAdm_args L0 hu i j N Z D M lib z hz⟩⟩

theorem mmT0_eval (xp : Space (mbP L0 hu N Z)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space (3 + 3))
    (w : Space (NA + 1)) :
    (mmT0 L0 hu i j N Z D M lib).eval (lgPt L0 i j (mbP L0 hu N Z) (3 + 3) NA xp e bi bj lg v w) =
      w (Fin.natAdd NA 0) - M.kernel.transfer (fun q => w (Fin.castAdd 1 q)) := by
  simp only [mmT0, TerminalExpression.eval, lgPt_s2, independentJet]
  show _ + -1 * M.kernel.transfer (fun q => lgPt L0 i j (mbP L0 hu N Z) (3 + 3) NA xp e bi bj lg v w
    (mmS2 L0 hu i j N Z (Fin.castAdd 1 q))) = _
  simp only [lgPt_s2]
  ring

end Kernel

end Hilbert16.TerminalAnnuli
