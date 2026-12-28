import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MN1
import Hilbert16.TerminalAnnuli.MN4
import Hilbert16.TerminalAnnuli.MO4
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Chained mixed letters: kernel arguments and output at base points

Over an admitted base point the third-stage ties are the left one-rate
library arguments of the letter, the fourth-stage ties its middle mixed
library arguments, the last-stage argument ties its one-rate kernel
arguments, and the output tie its output displacement.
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
variable {M1 : MixedRoom D.spec} {M2 : MixedRoom D.reverse.spec}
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
variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

local notation "Q" => mnCall L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
local notation "NU" => mnU L0 hu N Z uL uR
local notation "NM" => mnM N mL mR
local notation "NO" => mnO L0 hu N Z oL oR
local notation "XX" => Fin.append xp e
local notation "AQ" => l3aq (shortAtlas L0 hu) N

/-- The third-stage ties are the left one-rate library arguments. -/
theorem mnψC_vec (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) :
    (fun q => (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w)) =
      gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX := by
  have hT : gPhat Z.G i Z.T Z.L AQ XX * gTrim Z.G i Z.T Z.L AQ ΔW κr XX = ΔW / κr := by
    unfold gTrim
    exact mn_phat_trim ΔW κr hk
  obtain ⟨h0, -, h2, h3, -, -⟩ := mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO Δ ΔW κr xp e
  obtain ⟨ho, hc⟩ := mnZ_reads L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e vc vd w
  have hL := mnAmpUL_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e hF hΔ hxF vc vd w
  have hR := mnAmpUR_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf R1 hR1 xp e hF hΔ hxF hk vc vd w
  apply layer_ext (e := uL) (h := uR) (p := layerParDim N.factor.ordinaryCount Z.S0.card)
  · show (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1
      (Fin.castAdd _ 0)).eval _ = _
    simp only [gNLArgs]
    erw [layerArgsFrom_rate]
    simp only [mnψC, Fin.addCases_left, TerminalExpression.eval, mnZ, mhPt, lmPt_tie,
      lmPt_b, mn_n0]
    erw [h3, mb_lg0]
    ring
  · funext l
    show (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1
      (Fin.natAdd 1 (Fin.castAdd _ l))).eval _ = _
    simp only [gNLArgs]
    erw [layerArgsFrom_left]
    simp only [mnψC, Fin.addCases_left, Fin.addCases_right]
    exact hL _
  · funext l
    show (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ l)))).eval _ = _
    simp only [gNLArgs]
    erw [layerArgsFrom_right]
    simp only [mnψC, Fin.addCases_left, Fin.addCases_right]
    rw [hR]
  · show (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0))))).eval _ = _
    simp only [gNLArgs]
    erw [layerArgsFrom_input]
    simp only [mnψC, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval]
  · funext s
    show (mnψC (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 s))))).eval _ = _
    simp only [gNLArgs]
    erw [layerArgsFrom_param]
    simp only [mnψC, Fin.addCases_right]
    induction s using Fin.lastCases with
    | last =>
      rw [layerPar_W]
      simp only [Fin.lastCases_last, TerminalExpression.eval]
      linear_combination (-(LU.I.κ : ℝ)) * hT
    | cast t =>
      refine Fin.addCases (fun u => ?_) (fun s' => ?_) t
      · induction u using Fin.lastCases with
        | last =>
          rw [layerPar_p]
          simp only [Fin.lastCases_castSucc, Fin.addCases_left, Fin.lastCases_last,
            TerminalExpression.eval, mnZ, mhPt, lmPt_b, mn_c2]
          exact h2
        | cast l =>
          rw [layerPar_ord]
          simp only [Fin.lastCases_castSucc, Fin.addCases_left, TerminalExpression.eval]
          exact congrFun ho l
      · rw [layerPar_s]
        simp only [Fin.lastCases_castSucc, Fin.addCases_right]
        exact hL _

/-- B-point evaluations read the tie block. -/
theorem mnB_at (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) (q : Fin 3) :
    mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc vd w (mnB L0 hu i j N Z q) =
      mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (Fin.castAdd 3 q) :=
  lmPt_b L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
    (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX)
    (mbLg L0 hu i j N Z xp e)
    (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e)
    vc vd w (Fin.castAdd 3 q)

/-- B2-point evaluations read the tie block. -/
theorem mnB2_at (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) (q : Fin 3) :
    mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc vd w (mnB2 L0 hu i j N Z q) =
      mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (Fin.natAdd 3 q) :=
  lmPt_b L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
    (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX)
    (mbLg L0 hu i j N Z xp e)
    (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e)
    vc vd w (Fin.natAdd 3 q)

/-- C-point evaluations read the C-block. -/
theorem mnC_at (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) (q : Fin NU) :
    mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc vd w (mnC L0 hu i j N Z q) = vc q :=
  lmPt_c L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
    (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX)
    (mbLg L0 hu i j N Z xp e)
    (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e)
    vc vd w q

/-- The middle transfer at the graph C-block is the library transfer. -/
theorem mnPrimU_actual (hxU : gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX ∈ MU.domain)
    (vd : Space NM) (w : Space (NO + 1)) :
    (TerminalExpression.primitive (P := Q) 0 []).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w) =
      MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) := by
  simp only [TerminalExpression.eval, independentJet]
  show MU.kernel.transfer (fun q => mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w
    (mnC L0 hu i j N Z q)) = _
  congr 1
  funext q
  exact mnC_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
    (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w q

/-- The middle transfer expression at the graph C-block. -/
theorem mnXD_actual (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain)
    (hxU : gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX ∈ MU.domain)
    (vd : Space NM) (w : Space (NO + 1)) :
    (mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w) =
      M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) +
        MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) := by
  have eIF := mnIF_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w
  have eP := mnPrimU_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e hxU vd w
  simp only [mnXD]
  show (mnIF (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval _ +
    (TerminalExpression.primitive (P := Q) 0 []).eval _ = _
  rw [eIF, eP]

/-- The fourth-stage ties are the middle mixed library arguments. -/
theorem mnψD_vec (hNf : 0 < Nf) (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (vd : Space NM) (w : Space (NO + 1)) :
    (fun q => (mnψD (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w)) =
      gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX := by
  have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.1.1.2.1
  have hxU : gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX ∈ MU.domain := hx.1.1.2
  have hT : gPhat Z.G i Z.T Z.L AQ XX * gTrim Z.G i Z.T Z.L AQ ΔW κr XX = ΔW / κr := by
    unfold gTrim
    exact mn_phat_trim ΔW κr hk
  obtain ⟨h0, -, h2, h3, h4, -⟩ := mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO Δ ΔW κr xp e
  have h5 := mnVA_drift L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e hk
  obtain ⟨ho, -⟩ := mnZ_reads L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w
  have hL := mnAmpML_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf R2 hR2 xp e hNf hΔ hxF (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w
  have hR := mnAmpMR_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf R2 hR2 xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w
  have eXD := mnXD_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF hxU vd w
  have eIF := mnIF_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w
  have eG1 := mnG1_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w
  have hcomp : gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX =
      argsFrom D (gord (G := Z.G) XX) (gPhat Z.G i Z.T Z.L AQ XX) (gchi (G := Z.G) XX)
        (gΘL (G := Z.G) i XX + Δ + gTrim Z.G i Z.T Z.L AQ ΔW κr XX)
        (gnv3 Z.G i Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX)
        (gΘR (G := Z.G) j XX - Δ - gTrim Z.G i Z.T Z.L AQ ΔW κr XX) := rfl
  rw [hcomp]
  funext q
  refine Fin.addCases (m := 1) (n := 1 + (mL + (mR + (1 + (N.factor.ordinaryCount + 1)))))
    (fun q0 => ?_) (fun q1 => ?_) q
  · rw [Subsingleton.elim q0 0]
    have e1 := mnB2_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w 1
    have e0 := mnB2_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w 0
    simp only [mnψD, Fin.addCases_left, TerminalExpression.eval]
    rw [e1, e0, mn_n1, mn_n0]
    show _ = mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_length]
    erw [h3, h4]
    ring
  refine Fin.addCases (m := 1) (n := mL + (mR + (1 + (N.factor.ordinaryCount + 1))))
    (fun s0 => ?_) (fun q2 => ?_) q1
  · rw [Subsingleton.elim s0 0]
    have e2 := mnB2_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w 2
    simp only [mnψD, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval]
    rw [e2, mn_n2]
    show _ = mixedSlope _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_slope]
    erw [h5]
    ring
  refine Fin.addCases (m := mL) (n := mR + (1 + (N.factor.ordinaryCount + 1)))
    (fun l => ?_) (fun q3 => ?_) q2
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    rw [hL l]
    show _ = mixedLeft _ _ _ (argsFrom _ _ _ _ _ _ _) l
    rw [argsFrom_left]
    simp only [logTrajProfiles, gnv3]
    rw [h3, eXD, ← eIF, ← eG1]
    congr 1
    congr 1
    linear_combination (-((D.β (D.σ (.inl l)) : ℝ))) * hT
  refine Fin.addCases (m := mR) (n := 1 + (N.factor.ordinaryCount + 1))
    (fun l => ?_) (fun q4 => ?_) q3
  · simp only [mnψD, Fin.addCases_left, Fin.addCases_right]
    rw [hR l]
    show _ = mixedRight _ _ _ (argsFrom _ _ _ _ _ _ _) l
    rw [argsFrom_right]
    simp only [logTrajProfiles, gnv3]
    rw [h4, h5, eXD, ← eIF, ← eG1]
    congr 1
    congr 1
    linear_combination (-((D.β (D.σ (.inr l)) : ℝ))) * hT
  refine Fin.addCases (m := 1) (n := N.factor.ordinaryCount + 1) (fun z0 => ?_) (fun s => ?_) q4
  · rw [Subsingleton.elim z0 0]
    simp only [mnψD, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval]
    show _ = mixedInput _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_input]
  · simp only [mnψD, Fin.addCases_right]
    show _ = mixedParam _ _ _ (argsFrom _ _ _ _ _ _ _) s
    rw [argsFrom_param]
    induction s using Fin.lastCases with
    | last =>
      have eB := mnB_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
        Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) vd w 2
      simp only [Fin.lastCases_last, Fin.snoc_last, TerminalExpression.eval, mnψD,
        Fin.addCases_right, mnCB]
      rw [eB, mn_c2]
      exact h2
    | cast t =>
      simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, TerminalExpression.eval]
      exact congrFun ho t

/-- D-point evaluations read the D-block. -/
theorem mnD_at (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) (q : Fin NM) :
    mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc vd w (mnD L0 hu i j N Z q) = vd q :=
  lmPt_d L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
    (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX)
    (mbLg L0 hu i j N Z xp e)
    (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e)
    vc vd w q

/-- S-point evaluations read the S-block. -/
theorem mnS_at (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) (q : Fin (NO + 1)) :
    mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc vd w (mnS L0 hu i j N Z q) = w q :=
  lmPt_s2 L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
    (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX)
    (mbLg L0 hu i j N Z xp e)
    (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e)
    vc vd w q

/-- T-point evaluations read the tie block. -/
theorem mnT_at (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) (t : Fin 4) :
    mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc vd w (mnT L0 hu i j N Z t) = mbLg L0 hu i j N Z xp e t :=
  lmPt_tie L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO xp e
    (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX)
    (mbLg L0 hu i j N Z xp e)
    (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e)
    vc vd w t

/-- The mixed transfer at the graph D-block is the library transfer. -/
theorem mnPrimM_actual
    (hxM : gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX ∈ M.domain)
    (w : Space (NO + 1)) :
    (TerminalExpression.primitive (P := Q) 1 []).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w) =
      M.kernel.transfer (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) := by
  simp only [TerminalExpression.eval, independentJet]
  show M.kernel.transfer (fun q => mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
    (mnD L0 hu i j N Z q)) = _
  congr 1
  funext q
  exact mnD_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
    (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w q

/-- The last transfer expression at the graph blocks. -/
theorem mnXE_actual (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain)
    (hxU : gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX ∈ MU.domain)
    (hxM : gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX ∈ M.domain)
    (w : Space (NO + 1)) :
    (mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w) =
      M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) +
        (MU.kernel.transfer (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX) +
          M.kernel.transfer (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX)) := by
  have eIF := mnIF_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have eP0 := mnPrimU_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e hxU (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have eP1 := mnPrimM_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e hxM w
  simp only [mnXE]
  show (mnIF (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval _ +
    ((TerminalExpression.primitive (P := Q) 0 []).eval _ +
      (TerminalExpression.primitive (P := Q) 1 []).eval _) = _
  rw [eIF, eP0, eP1]

/-- The last-stage argument ties are the one-rate kernel arguments. -/
theorem mnArgs_vec (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (w : Space (NO + 1)) :
    (fun q => (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w)) =
      gNMain Z.G i j Z.T Z.L AQ D M1 Δ LU MU M LO ΔW κr XX := by
  have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.1.1.2.1
  have hxU : gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX ∈ MU.domain := hx.1.1.2
  have hxM : gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX ∈ M.domain := hx.1.2
  have hT : gPhat Z.G i Z.T Z.L AQ XX * gTrim Z.G i Z.T Z.L AQ ΔW κr XX = ΔW / κr := by
    unfold gTrim
    exact mn_phat_trim ΔW κr hk
  obtain ⟨h0, -, h2, -, h4, h5r⟩ := mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO Δ ΔW κr xp e
  obtain ⟨ho, hc⟩ := mnZ_reads L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have hL := mnAmpOL_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf R3 hR3 xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have hR := mnAmpOR_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf R3 hR3 xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have eXE := mnXE_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF hxU hxM w
  have eIF := mnIF_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have eG1 := mnG1_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have eT2 := mnT_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w 2
  have eB21 := mnB2_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w 1
  have h5d := mnVA_drift L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e hk
  apply layer_ext (e := oL) (h := oR) (p := layerParDim N.factor.ordinaryCount Z.S0.card)
  · show (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3
      (Fin.castAdd _ 0)).eval _ = _
    simp only [gNMain]
    erw [layerArgsFrom_rate]
    simp only [mnArgs, Fin.addCases_left, TerminalExpression.eval]
    rw [eT2, eB21, mn_n1, mb_lg2, h4]
    ring
  · funext l
    show (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3
      (Fin.natAdd 1 (Fin.castAdd _ l))).eval _ = _
    simp only [gNMain]
    erw [layerArgsFrom_left]
    simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
    rw [hL]
    simp only [gnv4, gnv3]
    rw [h4, h5d, eXE, ← eIF, ← eG1]
    congr 1
    congr 1
    linear_combination (-(mnBO L0 hu N Z LO (LO.I.τ (.inl l)))) * hT
  · funext l
    show (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ l)))).eval _ = _
    simp only [gNMain]
    erw [layerArgsFrom_right]
    simp only [mnArgs, Fin.addCases_left, Fin.addCases_right]
    rw [hR]
    simp only [gnv4, gnv3]
    rw [h5r, eXE, ← eIF, ← eG1]
    congr 1
    congr 1
    ring
  · show (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0))))).eval _ = _
    simp only [gNMain]
    erw [layerArgsFrom_input]
    simp only [mnArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval]
  · funext s
    show (mnArgs (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 s))))).eval _ = _
    simp only [gNMain]
    erw [layerArgsFrom_param]
    simp only [mnArgs, Fin.addCases_right]
    induction s using Fin.lastCases with
    | last =>
      rw [layerPar_W]
      simp only [Fin.lastCases_last, TerminalExpression.eval]
      linear_combination (-(LO.I.κ : ℝ)) * hT
    | cast t =>
      refine Fin.addCases (fun u => ?_) (fun s' => ?_) t
      · induction u using Fin.lastCases with
        | last =>
          rw [layerPar_p]
          have eB := mnB_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
            Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
            (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w 2
          simp only [Fin.lastCases_castSucc, Fin.addCases_left, Fin.lastCases_last,
            TerminalExpression.eval, mnCB]
          rw [eB, mn_c2]
          exact h2
        | cast l =>
          rw [layerPar_ord]
          simp only [Fin.lastCases_castSucc, Fin.addCases_left, TerminalExpression.eval]
          exact congrFun ho l
      · rw [layerPar_s]
        simp only [Fin.lastCases_castSucc, Fin.addCases_right]
        rw [hL (LO.I.τ (.inr (.inr s')))]
        simp only [gnv4, gnv3]
        rw [h4, h5d, eXE, ← eIF, ← eG1]
        congr 1
        congr 1
        linear_combination (-(mnBO L0 hu N Z LO (LO.I.τ (.inr (.inr s'))))) * hT

/-- The state after the middle passage at the graph blocks. -/
theorem mnG4_val (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (w : Space (NO + 1)) :
    (mnG4 (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w) =
      gnv4 Z.G i j Z.T Z.L AQ D M1 Δ LU MU M ΔW κr XX := by
  have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.1.1.2.1
  have hxU : gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX ∈ MU.domain := hx.1.1.2
  have hxM : gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX ∈ M.domain := hx.1.2
  have hT : gPhat Z.G i Z.T Z.L AQ XX * gTrim Z.G i Z.T Z.L AQ ΔW κr XX = ΔW / κr := by
    unfold gTrim
    exact mn_phat_trim ΔW κr hk
  have h5d := mnVA_drift L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e hk
  have eG1 := mnG1_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hxF (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have eP0 := mnPrimU_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e hxU (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have eP1 := mnPrimM_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e hxM w
  have eB2 := mnB2_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w 2
  have eB0v := mnB_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w 0
  have eB2v := mnB_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w 2
  show ((mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
      (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w (mnB L0 hu i j N Z 0) +
      (Δ * mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w (mnB L0 hu i j N Z 2) +
        (mnIF (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
          (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
            (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
            (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w))) +
      (ΔW / κr + ((TerminalExpression.primitive (P := Q) 0 []).eval
          (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
            (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
            (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w) +
        (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
            (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
            (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w (mnB2 L0 hu i j N Z 2) +
          (TerminalExpression.primitive (P := Q) 1 []).eval
            (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
              (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
              (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w))))) =
    gnv4 Z.G i j Z.T Z.L AQ D M1 Δ LU MU M ΔW κr XX
  rw [eB0v, eB2v, mn_c0, mn_c2, eP0, eB2, mn_n2, eP1, h5d]
  simp only [gnv4, gnv3]
  linear_combination eG1 - hT

/-- The output tie is the output displacement. -/
theorem mnOut_val (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hB : GFit Bb Nb M2 (2 * Δ) Rb)
    (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (w : Space (NO + 1)) :
    (mnOut (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf Bb Nb Rb hRb).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w) =
      gNOutput Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M ΔW κr XX := by
  have hxF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.1.1.2.1
  have hxB : gOBwd Z.G i j Z.T Z.L AQ D Δ XX ∈ M2.domain := hx.1.1.1.2.2
  have hT : gPhat Z.G i Z.T Z.L AQ XX * gTrim Z.G i Z.T Z.L AQ ΔW κr XX = ΔW / κr := by
    unfold gTrim
    exact mn_phat_trim ΔW κr hk
  have eV2 := mnV2_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bb Nb Rb hRb xp e hB hΔ hxB (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w
  have eG4 := mnG4_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Bf Nf Rf hRf xp e hF hΔ hx hk w
  have eB1 := mnB_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w 1
  have eB2 := mnB_at L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
    (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w 2
  show ((mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
      (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w (mnB L0 hu i j N Z 1) +
      ((-Δ) * mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
        (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
        (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w (mnB L0 hu i j N Z 2) +
        (mnIB (Qc := Q) L0 hu i j N Z Δ D Bb Nb Rb hRb).eval
          (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
            (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
            (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w))) +
      ((-1) * (mnG4 (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf).eval
          (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
            (gNLArgs Z.G i Z.T Z.L AQ D M1 Δ LU ΔW κr XX)
            (gNMArgs Z.G i j Z.T Z.L AQ D M1 Δ LU MU ΔW κr XX) w) +
        (-(ΔW / κr)))) =
    gNOutput Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M ΔW κr XX
  rw [eB1, eB2, mn_c1, mn_c2]
  simp only [gNOutput]
  linear_combination eV2 - eG4 + hT
