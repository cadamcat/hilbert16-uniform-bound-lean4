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
import Hilbert16.TerminalAnnuli.LMAvoid
import Hilbert16.TerminalAnnuli.LMGraph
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
import Hilbert16.TerminalAnnuli.MH1
import Hilbert16.TerminalAnnuli.MH3
import Hilbert16.TerminalAnnuli.MN1
import Hilbert16.TerminalAnnuli.MN2
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.RoomMargins
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Chained mixed letters: block invariance and the kernel row

The auxiliary ties read neither explicit block, the third-stage ties read
only the first two auxiliary blocks, the fourth-stage ties read only the
first three blocks, and the last-stage ties and the margins read every block
but the second-stage block. The kernel row is regular on the one-rate
admission set of the argument coordinates.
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
variable {mL mR uL uR oL oR : ℕ}
variable (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (M : MixedRoom D.spec)
  (libM : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
variable (MU : LayerRoom LU.spec) (hthrU : 0 < MU.thr)
  (libU : RetestablePrimitiveLibrary (.layer LU.spec (MU.certificate hthrU)))
variable (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
variable (MO : LayerRoom LO.spec) (hthrO : 0 < MO.thr)
  (libO : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthrO)))
variable (Δ ΔW κr : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R1 : ℝ) (hR1 : 0 < R1) (R2 : ℝ) (hR2 : 0 < R2)
  (R3 : ℝ) (hR3 : 0 < R3)

local notation "Q" => mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
local notation "DIM" => mnDim L0 hu i j N Z mL mR uL uR oL oR
local notation "NU" => mnU L0 hu N Z uL uR
local notation "NM" => mnM N mL mR
local notation "NO" => mnO L0 hu N Z oL oR

section Avoid

variable {s : Fin (mnDim L0 hu i j N Z mL mR uL uR oL oR)}
  (hT : ∀ t, mnT L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
    (oL := oL) (oR := oR) t ≠ s)
  (hX : ∀ q, mnX L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
    (oL := oL) (oR := oR) q ≠ s)
  (hB : ∀ q, mnB L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
    (oL := oL) (oR := oR) q ≠ s)
  (hB2 : ∀ q, mnB2 L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
    (oL := oL) (oR := oR) q ≠ s)
  (hC : ∀ q, mnC L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
    (oL := oL) (oR := oR) q ≠ s)
  (hD : ∀ q, mnD L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
    (oL := oL) (oR := oR) q ≠ s)

include hT hX in
theorem mnKP_avoid : AvoidsCoord (mnKP (Qc := Q) L0 hu i j N Z κr) s :=
  avoidsCoord_mul (avoidsCoord_constant _ _) (mhψ3_avoid L0 hu i j N Z 3 NU NM NO
    (Qc := Q) hT hX 2)

include hT hX in
theorem mnψB_avoid (q : Fin (3 + 3)) : AvoidsCoord (mnψB (Qc := Q) L0 hu i j N Z
    Δ ΔW κr q) s := by
  have hK := mnKP_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    κr hT hX
  have hτ : AvoidsCoord (mnTau (Qc := Q) L0 hu i j N Z ΔW κr) s :=
    avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_inv hK)
  have hP := mhψ3_avoid L0 hu i j N Z 3 NU NM NO (Qc := Q) hT hX 2
  refine Fin.addCases (fun q3 => ?_) (fun q' => ?_) q
  · simp only [mnψB, Fin.append_left]
    exact mhψ3_avoid L0 hu i j N Z 3 NU NM NO (Qc := Q) hT hX q3
  · simp only [mnψB, Fin.append_right]
    fin_cases q'
    · exact avoidsCoord_add (avoidsCoord_coordinate (hT 0))
        (avoidsCoord_add (avoidsCoord_constant _ _) hτ)
    · exact avoidsCoord_add (avoidsCoord_coordinate (hT 2))
        (avoidsCoord_add (avoidsCoord_constant _ _)
          (avoidsCoord_mul (avoidsCoord_constant _ _) hτ))
    · exact avoidsCoord_add (avoidsCoord_mul hP
        (avoidsCoord_add (avoidsCoord_coordinate (hT 2)) (avoidsCoord_add
          (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hT 0)))
          (avoidsCoord_constant _ _)))) (avoidsCoord_constant _ _)

include hT hX hB in
theorem mnXf_avoids : (mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL)
    (uR := uR) (oL := oL) (oR := oR) Δ).Avoids s :=
  ⟨hT 0, hT 0, hB 0, hB 2, fun _ => hX _, fun _ => hX _⟩

include hT hX hB in
theorem mnXb_avoids : (mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL)
    (uR := uR) (oL := oL) (oR := oR) Δ).Avoids s :=
  ⟨hT 2, hT 2, hB 1, hB 2, fun _ => hX _, fun _ => hX _⟩

include hT hX hB in
theorem mnIF_avoid (hNf : 0 < Nf) : AvoidsCoord (mnIF (Qc := Q) L0 hu i j N Z
    Δ D Bf Nf Rf hRf) s := by
  have hNr : (Nf : ℝ) ≠ 0 := by exact_mod_cast hNf.ne'
  exact iterExprX_avoid Bf (ArgsData.bundle_avoid (Qc := Q) D Rf hRf
    (mnXf_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) Δ hT hX hB))
    Rf hRf Nf hNr Nf

include hT hX hB in
theorem mnIB_avoid (hNb : 0 < Nb) : AvoidsCoord (mnIB (Qc := Q) L0 hu i j N Z
    Δ D Bb Nb Rb hRb) s := by
  have hNr : (Nb : ℝ) ≠ 0 := by exact_mod_cast hNb.ne'
  exact iterExprX_avoid Bb (ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb
    (mnXb_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) Δ hT hX hB))
    Rb hRb Nb hNr Nb

/-- One plus or minus an expression avoids whatever the expression avoids. -/
theorem posOne_avoid {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm} {t : Fin Dm}
    {E : TerminalExpression Qc} (h : AvoidsCoord E t) :
    AvoidsCoord (posOne E) t :=
  avoidsCoord_add (avoidsCoord_constant _ _) h

theorem negOne_avoid {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm} {t : Fin Dm}
    {E : TerminalExpression Qc} (h : AvoidsCoord E t) :
    AvoidsCoord (negOne E) t :=
  avoidsCoord_add (avoidsCoord_constant _ _)
    (avoidsCoord_mul (avoidsCoord_constant _ _) h)

include hX in
theorem mnAmp_avoid (R : ℝ) (hR : 0 < R) {X : TerminalExpression Q}
    (hXav : AvoidsCoord X s) (c : ℝ) (w : Space DIM) (hw : w s = 0) (β : ℝ)
    (q : Fin N.profiles.count) :
    AvoidsCoord (mnAmp (Qc := Q) L0 hu i j N Z R hR X c w β q) s :=
  avoidsCoord_mul (avoidsCoord_coordinate (hX _)) (avoidsCoord_mul (avoidsCoord_affine hw)
    (avoidsCoord_analytic fun _ => avoidsCoord_mul (avoidsCoord_constant _ _) hXav))

include hT hX hB in
theorem mnBallU_avoid (hNf : 0 < Nf) (ι) :
    AvoidsCoord (mnBallU L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R1 ι) s := by
  have hF := mnIF_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hNf
  rcases ι with ⟨l, _ | _⟩
  · simp only [mnBallU]
    exact posOne_avoid (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hF)
      (avoidsCoord_constant _ _))
  · simp only [mnBallU]
    exact negOne_avoid (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hF)
      (avoidsCoord_constant _ _))

include hT hX hB hC in
theorem mnXD_avoid (hNf : 0 < Nf) : AvoidsCoord (mnXD (Qc := Q) L0 hu i j N Z
    Δ D Bf Nf Rf hRf) s :=
  avoidsCoord_add (mnIF_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hNf) (avoidsCoord_primitive (fun k => hC k))

include hT hX hB hC hD in
theorem mnXE_avoid (hNf : 0 < Nf) : AvoidsCoord (mnXE (Qc := Q) L0 hu i j N Z
    Δ D Bf Nf Rf hRf) s :=
  avoidsCoord_add (mnIF_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hNf)
    (avoidsCoord_add (avoidsCoord_primitive (fun k => hC k))
      (avoidsCoord_primitive (fun k => hD k)))

include hT hX hB hC in
theorem mnBallM_avoid (hNf : 0 < Nf) (ι) :
    AvoidsCoord (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R2 ι) s := by
  have hXD := mnXD_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hC hNf
  rcases ι with ⟨l, _ | _⟩
  · simp only [mnBallM]
    exact posOne_avoid (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hXD)
      (avoidsCoord_constant _ _))
  · simp only [mnBallM]
    exact negOne_avoid (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hXD)
      (avoidsCoord_constant _ _))

include hT hX hB hC hD in
theorem mnBallO_avoid (hNf : 0 < Nf) (ι) :
    AvoidsCoord (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R3 ι) s := by
  have hXE := mnXE_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hC hD hNf
  rcases ι with ⟨l, _ | _⟩
  · simp only [mnBallO]
    exact posOne_avoid (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hXE)
      (avoidsCoord_constant _ _))
  · simp only [mnBallO]
    exact negOne_avoid (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) hXE)
      (avoidsCoord_constant _ _))

include hT hX hB hB2 in
theorem mnψC_avoid (hNf : 0 < Nf) (q : Fin NU) :
    AvoidsCoord (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q) s := by
  have hF := mnIF_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hNf
  have hAUL : ∀ q, AvoidsCoord (mnAmpUL (Qc := Q) L0 hu i j N Z Δ D LU Bf Nf Rf hRf
      R1 hR1 q) s := fun q => mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO hX R1 hR1 hF
      (mnA L0 hu N q * Δ)
      (wT L0 hu i j N Z 0 (mnA L0 hu N q) + wB L0 hu i j N Z 0 (mnBU L0 hu N Z LU q) +
        wB L0 hu i j N Z 2 (mnBU L0 hu N Z LU q * Δ))
      (by simp [Pi.add_apply, wT, wB, supp1_avoid (hT 0), supp1_avoid (hB 0),
        supp1_avoid (hB 2)])
      (mnBU L0 hu N Z LU q) q
  have hAUR : ∀ q, AvoidsCoord (mnAmpUR (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf
      R1 hR1 q) s := fun q => mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO hX R1 hR1 hF
      (mnBU L0 hu N Z LU q * (ΔW / κr))
      (wB2 L0 hu i j N Z 0 (mnA L0 hu N q) + wB L0 hu i j N Z 0 (mnBU L0 hu N Z LU q) +
        wB L0 hu i j N Z 2 (mnBU L0 hu N Z LU q * Δ))
      (by simp [Pi.add_apply, wT, wB, wB2, supp1_avoid (hB2 0), supp1_avoid (hB 0),
        supp1_avoid (hB 2)])
      (mnBU L0 hu N Z LU q) q
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_) (Fin.addCases (fun l => ?_)
    (Fin.addCases (fun _ => ?_) (fun t => ?_)))) q
  · simp only [mnψC, Fin.addCases_left]
    exact avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_add
      (avoidsCoord_coordinate (hB2 0)) (avoidsCoord_add
        (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hT 0)))
        (avoidsCoord_constant _ _)))
  · simp only [mnψC, Fin.addCases_left, Fin.addCases_right]
    exact hAUL _
  · simp only [mnψC, Fin.addCases_left, Fin.addCases_right]
    exact hAUR _
  · simp only [mnψC, Fin.addCases_left, Fin.addCases_right]
    exact avoidsCoord_constant _ _
  · simp only [mnψC, Fin.addCases_right]
    induction t using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact avoidsCoord_constant _ _
    | cast t =>
      simp only [Fin.lastCases_castSucc]
      induction t using Fin.addCases with
      | left u =>
        simp only [Fin.addCases_left]
        induction u using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact avoidsCoord_coordinate (hB 2)
        | cast v => simp only [Fin.lastCases_castSucc]; exact avoidsCoord_coordinate (hX _)
      | right s' =>
        simp only [Fin.addCases_right]
        exact hAUL _

include hT hX hB hB2 hC in
theorem mnψD_avoid (hNf : 0 < Nf) (q : Fin NM) :
    AvoidsCoord (mnψD (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 q) s := by
  have hXD := mnXD_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hC hNf
  have hAML : ∀ l, AvoidsCoord (mnAmpML (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf
      R2 hR2 l) s := fun l => mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO hX R2 hR2 hXD
      ((D.β (D.σ (.inl l)) : ℝ) * (ΔW / κr))
      (wB2 L0 hu i j N Z 0 (D.a (D.σ (.inl l)) : ℝ) +
        wB L0 hu i j N Z 0 (D.β (D.σ (.inl l)) : ℝ) +
        wB L0 hu i j N Z 2 ((D.β (D.σ (.inl l)) : ℝ) * Δ))
      (by simp [Pi.add_apply, wB, wB2, supp1_avoid (hB2 0), supp1_avoid (hB 0),
        supp1_avoid (hB 2)])
      (D.β (D.σ (.inl l)) : ℝ) (D.σ (.inl l))
  have hAMR : ∀ l, AvoidsCoord (mnAmpMR (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf
      R2 hR2 l) s := fun l => mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO hX R2 hR2 hXD
      ((D.β (D.σ (.inr l)) : ℝ) * (ΔW / κr))
      (wB2 L0 hu i j N Z 1 (D.a (D.σ (.inr l)) : ℝ) +
        wB L0 hu i j N Z 0 (D.β (D.σ (.inr l)) : ℝ) +
        wB L0 hu i j N Z 2 ((D.β (D.σ (.inr l)) : ℝ) * Δ) +
        wB2 L0 hu i j N Z 2 (D.β (D.σ (.inr l)) : ℝ))
      (by simp [Pi.add_apply, wB, wB2, supp1_avoid (hB2 1), supp1_avoid (hB 0),
        supp1_avoid (hB 2), supp1_avoid (hB2 2)])
      (D.β (D.σ (.inr l)) : ℝ) (D.σ (.inr l))
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_)
    (Fin.addCases (fun l => ?_) (Fin.addCases (fun _ => ?_) (fun t => ?_))))) q
  · simp only [mnψD, Fin.addCases_left]
    exact avoidsCoord_add (avoidsCoord_coordinate (hB2 1))
      (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB2 0)))
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    exact avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB2 2))
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    exact hAML _
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    exact hAMR _
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    exact avoidsCoord_constant _ _
  · simp only [mnψD, Fin.addCases_right]
    induction t using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact avoidsCoord_coordinate (hB 2)
    | cast t =>
      simp only [Fin.lastCases_castSucc]; exact avoidsCoord_coordinate (hX _)

include hT hX hB hB2 hC hD in
theorem mnOut_avoid (hNf : 0 < Nf) (hNb : 0 < Nb) :
    AvoidsCoord (mnOut (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf Bb Nb Rb hRb) s := by
  have hF := mnIF_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hNf
  have hBw := mnIB_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bb Nb Rb hRb hT hX hB hNb
  have hG1 : AvoidsCoord (mnG1 (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf) s :=
    avoidsCoord_add (avoidsCoord_coordinate (hB 0)) (avoidsCoord_add
      (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB 2))) hF)
  have hG4 : AvoidsCoord (mnG4 (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf) s :=
    avoidsCoord_add hG1 (avoidsCoord_add (avoidsCoord_constant _ _)
      (avoidsCoord_add (avoidsCoord_primitive (fun k => hC k))
        (avoidsCoord_add (avoidsCoord_coordinate (hB2 2))
          (avoidsCoord_primitive (fun k => hD k)))))
  simp only [mnOut, mnV2, mnG4, mnG1]
  exact avoidsCoord_add
    (avoidsCoord_add (avoidsCoord_coordinate (hB 1)) (avoidsCoord_add
      (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB 2))) hBw))
    (avoidsCoord_add (avoidsCoord_mul (avoidsCoord_constant _ _) hG4)
      (avoidsCoord_constant _ _))

include hT hX hB hB2 hC hD in
theorem mnArgs_avoid (hNf : 0 < Nf) (q : Fin NO) :
    AvoidsCoord (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3 q) s := by
  have hXE := mnXE_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hC hD hNf
  have hAOL : ∀ q, AvoidsCoord (mnAmpOL (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf
      R3 hR3 q) s := fun q => mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO hX R3 hR3 hXE
      (mnBO L0 hu N Z LO q * (ΔW / κr))
      (wB2 L0 hu i j N Z 1 (mnA L0 hu N q) + wB L0 hu i j N Z 0 (mnBO L0 hu N Z LO q) +
        wB L0 hu i j N Z 2 (mnBO L0 hu N Z LO q * Δ) +
        wB2 L0 hu i j N Z 2 (mnBO L0 hu N Z LO q))
      (by simp [Pi.add_apply, wB, wB2, supp1_avoid (hB2 1), supp1_avoid (hB 0),
        supp1_avoid (hB 2), supp1_avoid (hB2 2)])
      (mnBO L0 hu N Z LO q) q
  have hAOR : ∀ q, AvoidsCoord (mnAmpOR (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf
      R3 hR3 q) s := fun q => mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO hX R3 hR3 hXE
      (-(mnA L0 hu N q * Δ) + 2 * (mnBO L0 hu N Z LO q * (ΔW / κr)))
      (wT L0 hu i j N Z 2 (mnA L0 hu N q) + wB L0 hu i j N Z 0 (mnBO L0 hu N Z LO q) +
        wB L0 hu i j N Z 2 (mnBO L0 hu N Z LO q * Δ) +
        wB2 L0 hu i j N Z 2 (mnBO L0 hu N Z LO q))
      (by simp [Pi.add_apply, wT, wB, wB2, supp1_avoid (hT 2), supp1_avoid (hB 0),
        supp1_avoid (hB 2), supp1_avoid (hB2 2)])
      (mnBO L0 hu N Z LO q) q
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_) (Fin.addCases (fun l => ?_)
    (Fin.addCases (fun _ => ?_) (fun t => ?_)))) q
  · simp only [mnArgs, Fin.addCases_left]
    exact avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_add
      (avoidsCoord_coordinate (hT 2)) (avoidsCoord_add
        (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB2 1)))
        (avoidsCoord_constant _ _)))
  · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
    exact hAOL _
  · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
    exact hAOR _
  · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
    exact avoidsCoord_constant _ _
  · simp only [mnArgs, Fin.addCases_right]
    induction t using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact avoidsCoord_constant _ _
    | cast t =>
      simp only [Fin.lastCases_castSucc]
      induction t using Fin.addCases with
      | left u =>
        simp only [Fin.addCases_left]
        induction u using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact avoidsCoord_coordinate (hB 2)
        | cast v => simp only [Fin.lastCases_castSucc]; exact avoidsCoord_coordinate (hX _)
      | right s' =>
        simp only [Fin.addCases_right]
        exact hAOL _

include hT hX hB hB2 hC hD in
theorem mnψE_avoid (hNf : 0 < Nf) (hNb : 0 < Nb) (q : Fin (NO + 1)) :
    AvoidsCoord (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb
      R3 hR3 q) s := by
  refine Fin.addCases (fun q1 => ?_) (fun _ => ?_) q
  · simp only [mnψE, Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_) (Fin.addCases (fun l => ?_)
      (Fin.addCases (fun _ => ?_) (fun t => ?_)))) q1
    · simp only [mnArgs, Fin.addCases_left]
      exact avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_add
        (avoidsCoord_coordinate (hT 2)) (avoidsCoord_add
          (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate (hB2 1)))
          (avoidsCoord_constant _ _)))
    · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
      exact mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO hX R3 hR3
        (mnXE_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
          Δ Bf Nf Rf hRf hT hX hB hC hD hNf)
        (mnBO L0 hu N Z LO _ * (ΔW / κr))
        (wB2 L0 hu i j N Z 1 (mnA L0 hu N _) + wB L0 hu i j N Z 0 (mnBO L0 hu N Z LO _) +
          wB L0 hu i j N Z 2 (mnBO L0 hu N Z LO _ * Δ) +
          wB2 L0 hu i j N Z 2 (mnBO L0 hu N Z LO _))
        (by simp [Pi.add_apply, wB, wB2, supp1_avoid (hB2 1), supp1_avoid (hB 0),
          supp1_avoid (hB 2), supp1_avoid (hB2 2)])
        (mnBO L0 hu N Z LO _) _
    · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
      exact mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO hX R3 hR3
        (mnXE_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
          Δ Bf Nf Rf hRf hT hX hB hC hD hNf)
        (-(mnA L0 hu N _ * Δ) + 2 * (mnBO L0 hu N Z LO _ * (ΔW / κr)))
        (wT L0 hu i j N Z 2 (mnA L0 hu N _) + wB L0 hu i j N Z 0 (mnBO L0 hu N Z LO _) +
          wB L0 hu i j N Z 2 (mnBO L0 hu N Z LO _ * Δ) +
          wB2 L0 hu i j N Z 2 (mnBO L0 hu N Z LO _))
        (by simp [Pi.add_apply, wT, wB, wB2, supp1_avoid (hT 2), supp1_avoid (hB 0),
          supp1_avoid (hB 2), supp1_avoid (hB2 2)])
        (mnBO L0 hu N Z LO _) _
    · simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
      exact avoidsCoord_constant _ _
    · simp only [mnArgs, Fin.addCases_right]
      induction t using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; exact avoidsCoord_constant _ _
      | cast t =>
        simp only [Fin.lastCases_castSucc]
        induction t using Fin.addCases with
        | left u =>
          simp only [Fin.addCases_left]
          induction u using Fin.lastCases with
          | last => simp only [Fin.lastCases_last]; exact avoidsCoord_coordinate (hB 2)
          | cast v => simp only [Fin.lastCases_castSucc]; exact avoidsCoord_coordinate (hX _)
        | right s' =>
          simp only [Fin.addCases_right]
          exact mnAmp_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO hX R3 hR3
            (mnXE_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
              Δ Bf Nf Rf hRf hT hX hB hC hD hNf)
            (mnBO L0 hu N Z LO _ * (ΔW / κr))
            (wB2 L0 hu i j N Z 1 (mnA L0 hu N _) + wB L0 hu i j N Z 0 (mnBO L0 hu N Z LO _) +
              wB L0 hu i j N Z 2 (mnBO L0 hu N Z LO _ * Δ) +
              wB2 L0 hu i j N Z 2 (mnBO L0 hu N Z LO _))
            (by simp [Pi.add_apply, wB, wB2, supp1_avoid (hB2 1), supp1_avoid (hB 0),
              supp1_avoid (hB 2), supp1_avoid (hB2 2)])
            (mnBO L0 hu N Z LO _) _
  · simp only [mnψE, Fin.append_right, mnOut, mnV2, mnG4, mnG1]
    exact mnOut_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb hT hX hB hB2 hC hD hNf hNb

include hC in
theorem mnLroom_avoid (ι) :
    AvoidsCoord (lroomM (Qc := Q) (mnC L0 hu i j N Z) MU ι) s := by
  rcases ι with _ | ⟨l, _ | _⟩ | ⟨l, _ | _⟩ | (_ | _) | ⟨t, _ | _⟩ <;>
    simp only [lroomM, lrQ, lrE, lrH, lrZ, lrP, lrPair] <;>
    (repeat (first
      | exact avoidsCoord_coordinate (hC _)
      | exact avoidsCoord_constant _ _
      | apply avoidsCoord_add
      | apply avoidsCoord_mul))

include hD in
theorem mnRoom_avoid (ι) :
    AvoidsCoord (roomM (Qc := Q) (mnD L0 hu i j N Z) M ι) s := by
  rcases ι with _ | _ | _ | l | l | l | l | l | l | l | l | _ | _ | t | t <;>
    simp only [roomM, rL, rW, rE, rH, rZ, rP, rRate] <;>
    (repeat (first
      | exact avoidsCoord_coordinate (hD _)
      | exact avoidsCoord_constant _ _
      | apply avoidsCoord_add
      | apply avoidsCoord_mul))

include hT hX hB hB2 hC hD in
theorem mnM_avoid (hNf : 0 < Nf) (hNb : 0 < Nb) (ι) :
    AvoidsCoord (mnMargin L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ι) s := by
  have hF := mnIF_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ Bf Nf Rf hRf hT hX hB hNf
  have gF := ArgsData.bundle_avoid (Qc := Q) D Rf hRf
    (mnXf_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) Δ hT hX hB)
  have gB := ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb
    (mnXb_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) Δ hT hX hB)
  have dF : ∀ l, AvoidsCoord ((mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL)
      (uR := uR) (oL := oL) (oR := oR) Δ).driftE (Qc := Q) D l) s :=
    fun l => ArgsData.driftE_avoid D
      (mnXf_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) Δ hT hX hB) l
  have dB : ∀ l, AvoidsCoord ((mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL)
      (uR := uR) (oL := oL) (oR := oR) Δ).driftE (Qc := Q) D.reverse l) s := fun l =>
    ArgsData.driftE_avoid D.reverse
      (mnXb_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) Δ hT hX hB) l
  have hU : ∀ ι, AvoidsCoord (mnBallU L0 hu i j N Z D M libM LU MU hthrU libU LO MO
      hthrO libO Δ Bf Nf Rf hRf R1 ι) s :=
    fun ι => mnBallU_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R1 hT hX hB hNf ι
  have hM : ∀ ι, AvoidsCoord (mnBallM L0 hu i j N Z D M libM LU MU hthrU libU LO MO
      hthrO libO Δ Bf Nf Rf hRf R2 ι) s :=
    fun ι => mnBallM_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R2 hT hX hB hC hNf ι
  have hO : ∀ ι, AvoidsCoord (mnBallO L0 hu i j N Z D M libM LU MU hthrU libU LO MO
      hthrO libO Δ Bf Nf Rf hRf R3 ι) s :=
    fun ι => mnBallO_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ Bf Nf Rf hRf R3 hT hX hB hC hD hNf ι
  rcases ι with ((((ι | ι | ι) | _) | ((ι | m | m) | ((ι | m | m) | ι))) |
      ((ι | ι) | (ι | ι)))
  · exact ballM_avoid _ _ _ (fun c => mhSArgs_avoid L0 hu i j N Z 3 NU NM NO
      (Qc := Q) hT hX 1 c) ι
  · exact ballM_avoid _ _ _ (fun c => mhSArgs_avoid L0 hu i j N Z 3 NU NM NO
      (Qc := Q) hT hX 3 c) ι
  · exact ballM_avoid _ _ _ (mhBArgs_avoid L0 hu i j N Z 3 NU NM NO (Qc := Q) hT hX) ι
  · exact mnKP_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      κr hT hX
  · exact uM_avoid (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf hNf gF dF ι
  · exact (inputs_avoid (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf hNf gF m).1
  · exact (inputs_avoid (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf hNf gF m).2
  · exact uM_avoid (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb hNb gB dB ι
  · exact (inputs_avoid (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb hNb gB m).1
  · exact (inputs_avoid (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb hNb gB m).2
  · exact hU ι
  · exact mnLroom_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      hC ι
  · exact hM ι
  · exact mnRoom_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      hD ι
  · exact hO ι

end Avoid

section Inv

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)

local notation "PT" => lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO

theorem mnψB_inv (vb vb' : Space (3 + 3)) (vc vc' : Space NU) (vd vd' : Space NM)
    (w w' : Space (NO + 1)) (q : Fin (3 + 3)) :
    (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval (PT xp e bi bj lg vb vc vd w) =
      (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval (PT xp e bi bj lg vb' vc' vd' w') :=
  lm_eval_bcds_irrel L0 i j _ (3 + 3) NU NM NO xp e bi bj lg
    (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q)
    (fun q' => mnψB_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr (fun t => lmTieI_ne_B L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_B L0 i j _ _ _ _ _ p q') q)
    (fun q' => mnψB_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr (fun t => lmTieI_ne_C L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_C L0 i j _ _ _ _ _ p q') q)
    (fun q' => mnψB_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr (fun t => lmTieI_ne_D L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_D L0 i j _ _ _ _ _ p q') q)
    (fun q' => mnψB_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q') q)
    vb vb' vc vc' vd vd' w w'

theorem mnExtB_inv (vb vb' : Space (3 + 3)) (vc vc' : Space NU) (vd vd' : Space NM)
    (w w' : Space (NO + 1))
    (hz : PT xp e bi bj lg vb vc vd w ∈ mnExtB L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO κr) :
    PT xp e bi bj lg vb' vc' vd' w' ∈ mnExtB L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO κr := by
  refine ⟨mhExtB_inv L0 hu i j N Z 3 NU NM NO (Qc := Q) xp e bi bj lg
    vb vb' vc vc' vd vd' w w' hz.1, ?_⟩
  have gen : ∀ (E : TerminalExpression Q),
      (∀ s, (∀ t, mnT L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
        (oL := oL) (oR := oR) t ≠ s) →
        (∀ p, mnX L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) p ≠ s) → AvoidsCoord E s) →
      E.eval (PT xp e bi bj lg vb vc vd w) =
        E.eval (PT xp e bi bj lg vb' vc' vd' w') :=
    fun E hE => lm_eval_bcds_irrel L0 i j _ (3 + 3) NU NM NO xp e bi bj lg E
      (fun q => hE _ (fun t => lmTieI_ne_B L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_B L0 i j _ _ _ _ _ p q))
      (fun q => hE _ (fun t => lmTieI_ne_C L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_C L0 i j _ _ _ _ _ p q))
      (fun q => hE _ (fun t => lmTieI_ne_D L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_D L0 i j _ _ _ _ _ p q))
      (fun q => hE _ (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q)) vb vb' vc vc' vd vd' w w'
  rw [← gen _ (fun s hT hX => mnKP_avoid L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO κr hT hX)]
  exact hz.2

theorem mnψC_inv (hNf : 0 < Nf) (vb : Space (3 + 3)) (vc vc' : Space NU)
    (vd vd' : Space NM) (w w' : Space (NO + 1)) (q : Fin NU) :
    (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
        (PT xp e bi bj lg vb vc vd w) =
      (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
        (PT xp e bi bj lg vb vc' vd' w') :=
  lm_eval_cds_irrel L0 i j _ (3 + 3) NU NM NO xp e bi bj lg
    (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q)
    (fun q' => mnψC_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1
      (fun t => lmTieI_ne_C L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_C L0 i j _ _ _ _ _ p q')
      (fun b => lmB_ne_C L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q')
      (fun b => lmB_ne_C L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q') hNf q)
    (fun q' => mnψC_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1
      (fun t => lmTieI_ne_D L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_D L0 i j _ _ _ _ _ p q')
      (fun b => lmB_ne_D L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q')
      (fun b => lmB_ne_D L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q') hNf q)
    (fun q' => mnψC_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R1 hR1
      (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q')
      (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q')
      (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q') hNf q)
    vb vc vc' vd vd' w w'

theorem mnExtC_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (vb : Space (3 + 3))
    (vc vc' : Space NU) (vd vd' : Space NM) (w w' : Space (NO + 1))
    (hz : PT xp e bi bj lg vb vc vd w ∈ mnExtC L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1) :
    PT xp e bi bj lg vb vc' vd' w' ∈ mnExtC L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 := by
  have gen : ∀ (E : TerminalExpression Q),
      (∀ s, (∀ t, mnT L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
        (oL := oL) (oR := oR) t ≠ s) →
        (∀ p, mnX L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) p ≠ s) →
        (∀ q, mnB L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) q ≠ s) → AvoidsCoord E s) →
      E.eval (PT xp e bi bj lg vb vc vd w) =
        E.eval (PT xp e bi bj lg vb vc' vd' w') :=
    fun E hE => lm_eval_cds_irrel L0 i j _ (3 + 3) NU NM NO xp e bi bj lg E
      (fun q => hE _ (fun t => lmTieI_ne_C L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_C L0 i j _ _ _ _ _ p q)
        (fun b => lmB_ne_C L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q))
      (fun q => hE _ (fun t => lmTieI_ne_D L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_D L0 i j _ _ _ _ _ p q)
        (fun b => lmB_ne_D L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q))
      (fun q => hE _ (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q)
        (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q))
      vb vc vc' vd vd' w w'
  obtain ⟨hB, hf, hbw, hballU⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mnExtB_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      κr xp e bi bj lg vb vb vc vc' vd vd' w w' hB
  · obtain ⟨hfU, hfI⟩ := hf
    refine ⟨?_, ?_⟩
    · intro ι
      have h := hfU ι
      rw [← gen _ (fun s hT hX hB => uM_avoid
        (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf hNf
        (ArgsData.bundle_avoid (Qc := Q) D Rf hRf
          (mnXf_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
            Δ hT hX hB))
        (fun l => ArgsData.driftE_avoid D
          (mnXf_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
            Δ hT hX hB) l) ι)]
      exact h
    · intro m hm
      obtain ⟨h0, h1⟩ := hfI m hm
      refine ⟨?_, ?_⟩
      · rw [← gen _ (fun s hT hX hB => (inputs_avoid
          (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf hNf
          (ArgsData.bundle_avoid (Qc := Q) D Rf hRf
            (mnXf_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
              Δ hT hX hB)) m).1)]
        exact h0
      · rw [← gen _ (fun s hT hX hB => (inputs_avoid
          (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf) Bf Nf hNf
          (ArgsData.bundle_avoid (Qc := Q) D Rf hRf
            (mnXf_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
              Δ hT hX hB)) m).2)]
        exact h1
  · obtain ⟨hbU, hbI⟩ := hbw
    refine ⟨?_, ?_⟩
    · intro ι
      have h := hbU ι
      rw [← gen _ (fun s hT hX hB => uM_avoid
        (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb hNb
        (ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb
          (mnXb_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
            Δ hT hX hB))
        (fun l => ArgsData.driftE_avoid D.reverse
          (mnXb_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
            Δ hT hX hB) l) ι)]
      exact h
    · intro m hm
      obtain ⟨h0, h1⟩ := hbI m hm
      refine ⟨?_, ?_⟩
      · rw [← gen _ (fun s hT hX hB => (inputs_avoid
          (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb hNb
          (ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb
            (mnXb_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
              Δ hT hX hB)) m).1)]
        exact h0
      · rw [← gen _ (fun s hT hX hB => (inputs_avoid
          (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb) Bb Nb hNb
          (ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb
            (mnXb_avoids L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
              Δ hT hX hB)) m).2)]
        exact h1
  · intro ι
    have h := hballU ι
    rw [← gen _ (fun s hT hX hB => mnBallU_avoid L0 hu i j N Z D M libM LU MU
      hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R1 hT hX hB hNf ι)]
    exact h

theorem mnψD_inv (hNf : 0 < Nf) (vb : Space (3 + 3)) (vc : Space NU)
    (vd vd' : Space NM) (w w' : Space (NO + 1)) (q : Fin NM) :
    (mnψD (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 q).eval
        (PT xp e bi bj lg vb vc vd w) =
      (mnψD (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 q).eval
        (PT xp e bi bj lg vb vc vd' w') :=
  lm_eval_ds_irrel L0 i j _ (3 + 3) NU NM NO xp e bi bj lg
    (mnψD (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 q)
    (fun q' => mnψD_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R2 hR2
      (fun t => lmTieI_ne_D L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_D L0 i j _ _ _ _ _ p q')
      (fun b => lmB_ne_D L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q')
      (fun b => lmB_ne_D L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q')
      (fun c => lmC_ne_D L0 i j _ _ _ _ _ c q') hNf q)
    (fun q' => mnψD_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf R2 hR2
      (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q')
      (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q')
      (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q')
      (fun c => lmC_ne_S2 L0 i j _ _ _ _ _ c q') hNf q)
    vb vc vd vd' w w'

theorem mnExtD_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (vb : Space (3 + 3)) (vc : Space NU)
    (vd vd' : Space NM) (w w' : Space (NO + 1))
    (hz : PT xp e bi bj lg vb vc vd w ∈ mnExtD L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2) :
    PT xp e bi bj lg vb vc vd' w' ∈ mnExtD L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 := by
  have gen : ∀ (E : TerminalExpression Q),
      (∀ s, (∀ t, mnT L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
        (oL := oL) (oR := oR) t ≠ s) →
        (∀ p, mnX L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) p ≠ s) →
        (∀ q, mnB L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) q ≠ s) →
        (∀ q, mnB2 L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) q ≠ s) →
        (∀ q, mnC L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) q ≠ s) → AvoidsCoord E s) →
      E.eval (PT xp e bi bj lg vb vc vd w) =
        E.eval (PT xp e bi bj lg vb vc vd' w') :=
    fun E hE => lm_eval_ds_irrel L0 i j _ (3 + 3) NU NM NO xp e bi bj lg E
      (fun q => hE _ (fun t => lmTieI_ne_D L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_D L0 i j _ _ _ _ _ p q)
        (fun b => lmB_ne_D L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q)
        (fun b => lmB_ne_D L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q)
        (fun c => lmC_ne_D L0 i j _ _ _ _ _ c q))
      (fun q => hE _ (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q)
        (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q)
        (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q)
        (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q)
        (fun c => lmC_ne_S2 L0 i j _ _ _ _ _ c q))
      vb vc vd vd' w w'
  obtain ⟨hC, hU, hballM⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · exact mnExtC_inv L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 xp e bi bj lg hNf hNb vb vc vc vd vd' w w' hC
  · intro ι
    have h := hU ι
    rw [← gen _ (fun s hT hX hB hB2 hC => mnLroom_avoid L0 hu i j N Z D M libM LU MU
      hthrU libU LO MO hthrO libO hC ι)]
    exact h
  · intro ι
    have h := hballM ι
    rw [← gen _ (fun s hT hX hB hB2 hC => mnBallM_avoid L0 hu i j N Z D M libM LU MU
      hthrU libU LO MO hthrO libO Δ Bf Nf Rf hRf R2 hT hX hB hC hNf ι)]
    exact h

theorem mnψE_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (vb : Space (3 + 3)) (vc : Space NU) (vd : Space NM)
    (w w' : Space (NO + 1)) (q : Fin (NO + 1)) :
    (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb
      R3 hR3 q).eval (PT xp e bi bj lg vb vc vd w) =
      (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb
        R3 hR3 q).eval (PT xp e bi bj lg vb vc vd w') :=
  lm_eval_s_irrel L0 i j _ (3 + 3) NU NM NO xp e bi bj lg
    (mnψE (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf Bb Nb Rb hRb
      R3 hR3 q)
    (fun q' => mnψE_avoid L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb R3 hR3
      (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q')
      (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q')
      (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q')
      (fun c => lmC_ne_S2 L0 i j _ _ _ _ _ c q')
      (fun d => lmD_ne_S2 L0 i j _ _ _ _ _ d q') hNf hNb q)
    vb vc vd w w'

theorem mnExt_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (vb : Space (3 + 3)) (vc : Space NU)
    (vd : Space NM) (w w' : Space (NO + 1))
    (hz : PT xp e bi bj lg vb vc vd w ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3) :
    PT xp e bi bj lg vb vc vd w' ∈ mnExt L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 := by
  rw [mnExt_iff L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 hNf hNb _] at hz ⊢
  intro ι
  have eE : (mnMargin L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr
      Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ι).eval (PT xp e bi bj lg vb vc vd w) =
      (mnMargin L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr
        Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3 ι).eval (PT xp e bi bj lg vb vc vd w') :=
    lm_eval_s_irrel L0 i j _ (3 + 3) NU NM NO xp e bi bj lg _ (fun q' => mnM_avoid
      L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ κr Bf Nf Rf hRf Bb Nb Rb hRb R1 R2 R3
      (fun t => lmTieI_ne_S2 L0 i j _ _ _ _ _ t q')
      (fun p => lmP_ne_S2 L0 i j _ _ _ _ _ p q')
      (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.castAdd 3 b) q')
      (fun b => lmB_ne_S2 L0 i j _ _ _ _ _ (Fin.natAdd 3 b) q')
      (fun c => lmC_ne_S2 L0 i j _ _ _ _ _ c q')
      (fun d => lmD_ne_S2 L0 i j _ _ _ _ _ d q') hNf hNb ι)
      vb vc vd w w'
  rw [← eE]
  exact hz ι

end Inv

section Kernel

/-- The argument coordinates. -/
def mnArgIdx (q : Fin NO) : Fin DIM :=
  mnS L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR)
    (Fin.castAdd 1 q)

/-- The kernel admission set. -/
def mnAdm : Set (Space DIM) :=
  {z | ∀ ι, 0 < (lroomM (Qc := Q) (mnArgIdx L0 hu i j N Z) MO ι).eval z}

theorem mnAdm_open : IsOpen (mnAdm L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO) := by
  have e : mnAdm L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO =
      ⋂ ι, {z | 0 < (lroomM (Qc := Q) (mnArgIdx L0 hu i j N Z) MO ι).eval z} := by
    ext z; simp [mnAdm]
  rw [e]
  exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (lroomM_cont _ MO ι)

theorem mnAdm_args (z : Space DIM)
    (hz : z ∈ mnAdm L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO) :
    (fun q => z (mnArgIdx L0 hu i j N Z q)) ∈
      MO.domain :=
  (lroomM_iff (Qc := Q) _ MO z).mp hz

theorem mnT0_reg (z : Space DIM)
    (hz : z ∈ mnAdm L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO) :
    (mnT0 (Qc := Q) L0 hu i j N Z).RegularAt z :=
  ⟨trivial, ⟨trivial, mnAdm_args L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    z hz⟩⟩

theorem mnT0_eval (xp : Space (mbP L0 hu N Z)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (vb : Space (3 + 3)) (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) :
    (mnT0 (Qc := Q) L0 hu i j N Z).eval
      (lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e bi bj lg vb vc vd w) =
      w (Fin.natAdd NO 0) - MO.kernel.transfer (fun q => w (Fin.castAdd 1 q)) := by
  simp only [mnT0, TerminalExpression.eval, lmPt_s2, independentJet]
  show _ + -1 * MO.kernel.transfer (fun q => lmPt L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO
    xp e bi bj lg vb vc vd w
    (mnS L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
      (oL := oL) (oR := oR) (Fin.castAdd 1 q))) = _
  simp only [lmPt_s2]
  ring

end Kernel

end Hilbert16.TerminalAnnuli
