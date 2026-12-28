import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompIn6
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MH1
import Hilbert16.TerminalAnnuli.MH2
import Hilbert16.TerminalAnnuli.MH3
import Hilbert16.TerminalAnnuli.MN1
import Hilbert16.TerminalAnnuli.MN2
import Hilbert16.TerminalAnnuli.MN3
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.ShortAdm
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepAct
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Chained mixed letters: system points over admitted base points

Over an admitted base point the auxiliary ties are the straightened states,
the straightened slope, the trimmed clocks and the drift of the middle
interval; the trim bundles are the trim arguments, their nested passages the
trim transfers; the left, middle and last passage arguments are the library
arguments of the letter; and the system point with the computed later blocks
lies in the admitted set.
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
variable (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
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

/-- Fitted passage data of a chained mixed letter with trim clock length
below `2 * Δ`. -/
structure MnFit : Prop where
  fF : GFit Bf Nf M1 (2 * Δ) Rf
  fB : GFit Bb Nb M2 (2 * Δ) Rb
  dF : ∀ l : Fin mR, (D.κ : ℝ) ≠ 0 →
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Δ)) ≤ Rf * |(D.κ : ℝ)|
  dB : ∀ l : Fin mL, (D.reverse.κ : ℝ) ≠ 0 →
    |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Δ)) ≤
      Rb * |(D.reverse.κ : ℝ)|
  ballU : ∀ q : Fin N.profiles.count,
    |((LU.I.β q : ℚ) : ℝ)| * (D.spec.stateRadius + |D.spec.stateCenter|) < R1
  ballM : ∀ q : Fin N.profiles.count,
    |(D.β q : ℝ)| * ((D.spec.stateRadius + |D.spec.stateCenter|) +
      (|LU.spec.base.stateCenter| + LU.spec.base.stateBound)) < R2
  ballO : ∀ q : Fin N.profiles.count,
    |((LO.I.β q : ℚ) : ℝ)| * ((D.spec.stateRadius + |D.spec.stateCenter|) +
      (|LU.spec.base.stateCenter| + LU.spec.base.stateBound) +
        (D.spec.stateRadius + |D.spec.stateCenter|)) < R3

variable {M1 : MixedRoom D.spec} {M2 : MixedRoom D.reverse.spec}


variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

local notation "XX" => Fin.append xp e
local notation "AQ" => l3aq (shortAtlas L0 hu) N

/-- The slope times the trim clock length. -/
theorem mn_phat_trim {p : ℝ} (hk : κr * p ≠ 0) : p * (ΔW / (κr * p)) = ΔW / κr := by
  have hp : p ≠ 0 := right_ne_zero_of_mul hk
  have hκ : κr ≠ 0 := left_ne_zero_of_mul hk
  field_simp

/-- The auxiliary tie values over a base point. -/
abbrev mnVA : Space (3 + 3) := fun q => (mnψB (Qc := Q) L0 hu i j N Z Δ ΔW κr q).eval
  (mhPt L0 hu i j N Z 3 NU NM NO xp e (lgBI L0 i (mbι L0 hu N Z) XX)
    (lgBJ L0 j (mbι L0 hu N Z) XX) 0 0 0 0)

/-- The system point over a base point with given later blocks. -/
abbrev mnZ (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) : Space DIM :=
  mhPt L0 hu i j N Z 3 NU NM NO xp e (lgBI L0 i (mbι L0 hu N Z) XX)
    (lgBJ L0 j (mbι L0 hu N Z) XX) (mnVA L0 hu i j N Z D M libM LU MU hthrU libU
      LO MO hthrO libO Δ ΔW κr xp e) vc vd w

theorem mnKP_val (vb : Space (3 + 3)) (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) :
    (mnKP (Qc := Q) L0 hu i j N Z κr).eval (mhPt L0 hu i j N Z 3 NU NM NO xp e
      (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX) vb vc vd w) =
      κr * gPhat Z.G i Z.T Z.L AQ XX := by
  simp only [mnKP, TerminalExpression.eval]
  rw [mhPhat_eq (Qc := Q) L0 hu i j N Z 3 NU NM NO xp e _ _ vb vc vd w]

/-- The auxiliary tie values over a base point. -/
theorem mnVA_vals :
    mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 0 =
      gΥL (G := Z.G) i XX ∧
    mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 1 =
      gΥR (G := Z.G) j XX ∧
    mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 2 =
      gPhat Z.G i Z.T Z.L AQ XX ∧
    mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 3 =
      gΘL (G := Z.G) i XX + Δ + gTrim Z.G i Z.T Z.L AQ ΔW κr XX ∧
    mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 4 =
      gΘR (G := Z.G) j XX - Δ - gTrim Z.G i Z.T Z.L AQ ΔW κr XX ∧
    mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 5 =
      gPhat Z.G i Z.T Z.L AQ XX * ((gΘR (G := Z.G) j XX - gΘL (G := Z.G) i XX) - 2 * Δ) -
        2 * (ΔW / κr) := by
  have hP := mhPhat_eq (Qc := Q) L0 hu i j N Z 3 NU NM NO xp e
    (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX) 0 0 0 0
  have hK := mnKP_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    κr xp e 0 0 0 0
  refine ⟨mhSt_left (Qc := Q) L0 hu i j N Z 3 NU NM NO xp e _ _ 0 0 0 0,
    mhSt_right (Qc := Q) L0 hu i j N Z 3 NU NM NO xp e _ _ 0 0 0 0, hP, ?_, ?_, ?_⟩
  · show (mnThbPsi (Qc := Q) L0 hu i j N Z Δ ΔW κr).eval _ = _
    simp only [mnThbPsi, mnTau, TerminalExpression.eval]
    rw [hK]
    simp only [mhPt, lmPt_tie]
    rw [mb_lg0]
    unfold gTrim
    ring
  · show (mnThcPsi (Qc := Q) L0 hu i j N Z Δ ΔW κr).eval _ = _
    simp only [mnThcPsi, mnTau, TerminalExpression.eval]
    rw [hK]
    simp only [mhPt, lmPt_tie]
    rw [mb_lg2]
    unfold gTrim
    ring
  · show (mnDrPsi (Qc := Q) L0 hu i j N Z Δ ΔW κr).eval _ = _
    simp only [mnDrPsi, TerminalExpression.eval]
    rw [hP]
    simp only [mhPt, lmPt_tie]
    rw [mb_lg0, mb_lg2]
    ring

theorem mnVA_drift (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0) :
    mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 5 =
      gPhat Z.G i Z.T Z.L AQ XX *
        (((gΘR (G := Z.G) j XX - Δ - gTrim Z.G i Z.T Z.L AQ ΔW κr XX) -
          (gΘL (G := Z.G) i XX + Δ + gTrim Z.G i Z.T Z.L AQ ΔW κr XX))) := by
  rw [(mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e).2.2.2.2.2]
  have h := mn_phat_trim ΔW κr hk
  unfold gTrim
  linear_combination (2 : ℝ) * h

theorem mnZ_reads (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) :
    (fun t => mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc vd w (mnX L0 hu i j N Z (mbLO L0 hu N Z t))) = gord (G := Z.G) XX ∧
    (fun c => mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e
      vc vd w (mnX L0 hu i j N Z (mbLC L0 hu N Z c))) = gchi (G := Z.G) XX := by
  refine ⟨funext fun t => ?_, funext fun c => ?_⟩
  · simp only [mnZ, mhPt, lmPt_p]; rw [mb_gord]
  · simp only [mnZ, mhPt, lmPt_p]; rw [mb_gchi]

theorem mnXf_room (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) :
    bundleRoom ((mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
      (oL := oL) (oR := oR) Δ).bundle (Qc := Q) D Rf hRf)
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gOFwd Z.G i Z.T Z.L AQ D Δ XX := by
  obtain ⟨h0, -, h2, -, -, -⟩ := mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO Δ ΔW κr xp e
  obtain ⟨ho, hc⟩ := mnZ_reads L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e vc vd w
  rw [ArgsData.bundleRoom_eq]
  simp only [mnXf, SForm.eval, one_mul, add_zero]
  simp only [mnZ, mhPt, lmPt_tie, lmPt_p, lmPt_b] at ho hc ⊢
  rw [ho, hc]
  erw [h0, h2, mb_lg0]
  rfl

theorem mnXb_room (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) :
    bundleRoom ((mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
      (oL := oL) (oR := oR) Δ).bundle (Qc := Q) D.reverse Rb hRb)
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gOBwd Z.G i j Z.T Z.L AQ D Δ XX := by
  obtain ⟨-, h1, h2, -, -, -⟩ := mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO Δ ΔW κr xp e
  obtain ⟨ho, hc⟩ := mnZ_reads L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr xp e vc vd w
  rw [ArgsData.bundleRoom_eq]
  simp only [mnXb, SForm.eval, one_mul, add_zero, neg_one_mul]
  simp only [mnZ, mhPt, lmPt_tie, lmPt_p, lmPt_b] at ho hc ⊢
  rw [ho, hc]
  erw [h1, h2, mb_lg2]
  simp only [gOBwd]

/-- A layer transfer is bounded by its state center and bound. -/
theorem mnMU_transfer_bound {x : LayerPoint LU.spec} (hx : x ∈ MU.domain) :
    |MU.kernel.transfer x| ≤ |LU.spec.base.stateCenter| + LU.spec.base.stateBound := by
  have h := MU.solution_center x hx 1 (right_mem_Icc.mpr zero_le_one)
  rw [MU.kernel_transfer]
  -- h : |MU.solution x 1 - stateCenter| < stateBound
  calc |MU.solution x 1| = |(MU.solution x 1 - LU.spec.base.stateCenter) + LU.spec.base.stateCenter| := by
        ring_nf
    _ ≤ |MU.solution x 1 - LU.spec.base.stateCenter| + |LU.spec.base.stateCenter| := abs_add_le _ _
    _ ≤ |LU.spec.base.stateCenter| + LU.spec.base.stateBound := by
        have hb := MU.inRad_lt_bound
        linarith [h]

theorem mnIF_actual (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain) (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) :
    (mnIF (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) := by
  have hroom := mnXf_room L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Rf hRf xp e vc vd w
  have hL : sLen D.spec (gOFwd Z.G i Z.T Z.L AQ D Δ XX) = Δ := by
    show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) = _
    rw [argsFrom_length]; ring
  have hms : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  refine iterTransferX Bf _ Rf hRf Nf hF.N_pos M1 _ hx _ hroom ?_ ?_ hF.amp hF.param
    (le_trans hF.state (by linarith [Bf.wZ_pos]))
  · rw [hL]; exact lt_of_lt_of_le (by linarith) hF.len
  · rw [hL]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hms.le) hF.slope

theorem mnIB_actual (hB : GFit Bb Nb M2 (2 * Δ) Rb) (hΔ : 0 < Δ)
    (hx : gOBwd Z.G i j Z.T Z.L AQ D Δ XX ∈ M2.domain) (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) :
    (mnIB (Qc := Q) L0 hu i j N Z Δ D Bb Nb Rb hRb).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      M2.kernel.transfer (gOBwd Z.G i j Z.T Z.L AQ D Δ XX) := by
  have hroom := mnXb_room L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
    Δ ΔW κr Rb hRb xp e vc vd w
  have hL : sLen D.reverse.spec (gOBwd Z.G i j Z.T Z.L AQ D Δ XX) = Δ := by
    show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) = _
    rw [argsFrom_length]; ring
  have hms : 0 < M2.maxSlope := by
    linarith [M2.maxSlope_large, D.reverse.spec.slopeLimit_nonnegative]
  refine iterTransferX Bb _ Rb hRb Nb hB.N_pos M2 _ hx _ hroom ?_ ?_ hB.amp hB.param
    (le_trans hB.state (by linarith [Bb.wZ_pos]))
  · rw [hL]; exact lt_of_lt_of_le (by linarith) hB.len
  · rw [hL]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hms.le) hB.slope

theorem mnG1_val (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain) (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) :
    (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 0) +
      Δ * (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 2) +
      (mnIF (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
        (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gov1 Z.G i Z.T Z.L AQ D M1 Δ XX := by
  obtain ⟨h0, -, h2, -, -, -⟩ := mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO Δ ΔW κr xp e
  rw [mnIF_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr Bf Nf Rf hRf
    xp e hF hΔ hx vc vd w, h0, h2]
  simp only [gov1, fwdPass, gOFwd]
  ring

theorem mnV2_val (hB : GFit Bb Nb M2 (2 * Δ) Rb) (hΔ : 0 < Δ)
    (hx : gOBwd Z.G i j Z.T Z.L AQ D Δ XX ∈ M2.domain) (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) :
    (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 1) +
      (-Δ) * (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 2) +
      (mnIB (Qc := Q) L0 hu i j N Z Δ D Bb Nb Rb hRb).eval
        (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gov2 Z.G i j Z.T Z.L AQ D M2 Δ XX := by
  obtain ⟨-, h1, h2, -, -, -⟩ := mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU
    LO MO hthrO libO Δ ΔW κr xp e
  rw [mnIB_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr Bb Nb Rb hRb
    xp e hB hΔ hx vc vd w, h1, h2]
  simp only [gov2, bwdPass, gOBwd]
  ring

theorem mn_c0 : (Fin.castAdd 3 (0 : Fin 3) : Fin (3 + 3)) = 0 := rfl
theorem mn_c1 : (Fin.castAdd 3 (1 : Fin 3) : Fin (3 + 3)) = 1 := rfl
theorem mn_c2 : (Fin.castAdd 3 (2 : Fin 3) : Fin (3 + 3)) = 2 := rfl
theorem mn_n0 : (Fin.natAdd 3 (0 : Fin 3) : Fin (3 + 3)) = 3 := rfl
theorem mn_n1 : (Fin.natAdd 3 (1 : Fin 3) : Fin (3 + 3)) = 4 := rfl
theorem mn_n2 : (Fin.natAdd 3 (2 : Fin 3) : Fin (3 + 3)) = 5 := rfl

theorem mnAmpUL_val (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain) (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) (q : Fin N.profiles.count) :
    (mnAmpUL (Qc := Q) L0 hu i j N Z Δ D LU Bf Nf Rf hRf R1 hR1 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gchi (G := Z.G) XX q * Real.exp ((mnA L0 hu N q) * (gΘL (G := Z.G) i XX + Δ) +
        ((LU.I.β q : ℚ) : ℝ) * gov1 Z.G i Z.T Z.L AQ D M1 Δ XX) := by
  rw [← mnG1_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr Bf Nf Rf hRf
    xp e hF hΔ hx vc vd w]
  simp only [mnAmpUL, mnAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [mnZ, mhPt, lmPt_tie, lmPt_p, lmPt_b, mn_c0, mn_c1, mn_c2, wT, wB, supp1_sum,
    mnA, mnBU]
  rw [mb_gchi, ← Real.exp_add]
  erw [mb_lg0]
  congr 2
  ring

theorem mnAmpUR_val (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0) (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) (q : Fin N.profiles.count) :
    (mnAmpUR (Qc := Q) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gchi (G := Z.G) XX q * Real.exp ((mnA L0 hu N q) * (gΘL (G := Z.G) i XX + Δ +
        gTrim Z.G i Z.T Z.L AQ ΔW κr XX) +
        ((LU.I.β q : ℚ) : ℝ) * gov1 Z.G i Z.T Z.L AQ D M1 Δ XX +
        ((LU.I.β q : ℚ) : ℝ) * (gPhat Z.G i Z.T Z.L AQ XX *
          ((gΘL (G := Z.G) i XX + Δ + gTrim Z.G i Z.T Z.L AQ ΔW κr XX) -
            (gΘL (G := Z.G) i XX + Δ)))) := by
  have hT : gPhat Z.G i Z.T Z.L AQ XX * gTrim Z.G i Z.T Z.L AQ ΔW κr XX = ΔW / κr := by
    unfold gTrim
    exact mn_phat_trim ΔW κr hk
  have hT : gPhat Z.G i Z.T Z.L AQ XX * gTrim Z.G i Z.T Z.L AQ ΔW κr XX = ΔW / κr := by
    unfold gTrim
    exact mn_phat_trim ΔW κr hk
  obtain ⟨-, -, -, h3, -, -⟩ := mnVA_vals L0 hu i j N Z D M libM LU MU hthrU libU LO MO
    hthrO libO Δ ΔW κr xp e
  have eTrim : ((LU.I.β q : ℚ) : ℝ) * gTrim Z.G i Z.T Z.L AQ ΔW κr XX *
      gPhat Z.G i Z.T Z.L AQ XX =
      ((LU.I.β q : ℚ) : ℝ) * (ΔW / κr) := by
    rw [show ((LU.I.β q : ℚ) : ℝ) * gTrim Z.G i Z.T Z.L AQ ΔW κr XX *
        gPhat Z.G i Z.T Z.L AQ XX =
        ((LU.I.β q : ℚ) : ℝ) * (gPhat Z.G i Z.T Z.L AQ XX *
          gTrim Z.G i Z.T Z.L AQ ΔW κr XX) by ring, hT]
  rw [← mnG1_val L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr Bf Nf Rf hRf
    xp e hF hΔ hx vc vd w]
  simp only [mnAmpUR, mnAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [mnZ, mhPt, lmPt_tie, lmPt_p, lmPt_b, mn_c0, mn_c1, mn_c2, mn_n0, wT, wB, wB2,
    supp1_sum, mnA, mnBU]
  simp only [mnXC]
  rw [mb_gchi, ← Real.exp_add, h3]
  congr 2
  linear_combination -eTrim

theorem mnAmpML_val (hNf : 0 < Nf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain) (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) (l : Fin mL) :
    (mnAmpML (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 l).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gchi (G := Z.G) XX (D.σ (.inl l)) *
        Real.exp (((D.β (D.σ (.inl l)) : ℝ)) * (ΔW / κr) +
          ((D.a (D.σ (.inl l)) : ℝ)) *
            (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 3) +
          ((D.β (D.σ (.inl l)) : ℝ)) *
            (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 0 +
              Δ * mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 2) +
          ((D.β (D.σ (.inl l)) : ℝ)) *
            ((mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
              (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w))) := by
  simp only [mnAmpML, mnAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [mnZ, mhPt, lmPt_tie, lmPt_p, lmPt_b, mn_c0, mn_c1, mn_c2, mn_n0, wB, wB2,
    supp1_sum, mnA, mnBU]
  rw [mb_gchi, ← Real.exp_add]
  congr 1
  ring

theorem mnAmpMR_val (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) (l : Fin mR) :
    (mnAmpMR (Qc := Q) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 l).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gchi (G := Z.G) XX (D.σ (.inr l)) *
        Real.exp (((D.β (D.σ (.inr l)) : ℝ)) * (ΔW / κr) +
          ((D.a (D.σ (.inr l)) : ℝ)) *
            (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 4) +
              ((D.β (D.σ (.inr l)) : ℝ)) *
            (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 0 +
              Δ * mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 2 +
              mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 5) +
          ((D.β (D.σ (.inr l)) : ℝ)) *
            ((mnXD (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
              (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w))) := by
  simp only [mnAmpMR, mnAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [mnZ, mhPt, lmPt_tie, lmPt_p, lmPt_b, mn_c0, mn_c1, mn_c2, mn_n0, mn_n1, mn_n2, wB, wB2,
    supp1_sum, mnA, mnBU]
  rw [mb_gchi, ← Real.exp_add]
  congr 1
  ring

theorem mnAmpOL_val (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) (q : Fin N.profiles.count) :
    (mnAmpOL (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gchi (G := Z.G) XX q *
        Real.exp ((mnBO L0 hu N Z LO q) * (ΔW / κr) +
          (mnA L0 hu N q) *
            (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 4) +
          (mnBO L0 hu N Z LO q) *
            (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 0 +
              Δ * mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 2 +
              mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 5) +
          (mnBO L0 hu N Z LO q) *
            ((mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
              (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w))) := by
  simp only [mnAmpOL, mnAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [mnZ, mhPt, lmPt_tie, lmPt_p, lmPt_b, mn_c0, mn_c1, mn_c2, mn_n0, mn_n1, mn_n2, wB, wB2,
    supp1_sum, mnA, mnBO]
  rw [mb_gchi, ← Real.exp_add]
  congr 1
  ring

theorem mnAmpOR_val (vc : Space NU) (vd : Space NM)
    (w : Space (NO + 1)) (q : Fin N.profiles.count) :
    (mnAmpOR (Qc := Q) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3 q).eval
      (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w) =
      gchi (G := Z.G) XX q *
        Real.exp ((-(mnA L0 hu N q * Δ) + 2 * (mnBO L0 hu N Z LO q * (ΔW / κr))) +
          (mnA L0 hu N q) * (gΘR (G := Z.G) j XX) +
          (mnBO L0 hu N Z LO q) *
            (mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 0 +
              Δ * mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 2 +
              mnVA L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e 5) +
          (mnBO L0 hu N Z LO q) *
            ((mnXE (Qc := Q) L0 hu i j N Z Δ D Bf Nf Rf hRf).eval
              (mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w))) := by
  simp only [mnAmpOR, mnAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [mnZ, mhPt, lmPt_tie, lmPt_p, lmPt_b, mn_c0, mn_c1, mn_c2, mn_n2, wT, wB, wB2,
    supp1_sum, mnA, mnBO]
  rw [mb_gchi, ← Real.exp_add]
  erw [mb_lg2]
  congr 1
  ring

/-- Graph points over the admitted base lie in the first-stage admitted set:
operation balls, positive slope, both trim towers and the forward trim
amplitude balls. The later blocks are arbitrary since no tie of this stage
reads them. -/
theorem mnExtC_actual (hfit : MnFit L0 hu N Z D M1 M2 LU LO Δ Bf Nf Rf Bb Nb Rb R1 R2 R3)
    (hR1 : 0 < R1) (hΔ : 0 < Δ)
    (hx : XX ∈ gNBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LU MU M LO MO ΔW κr)
    (vc : Space NU) (vd : Space NM) (w : Space (NO + 1)) :
    mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w ∈
      mnExtC L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ κr Bf Nf Rf hRf
        Bb Nb Rb hRb R1 := by
  have hU : XX ∈ gUBase Z.G i j Z.T Z.L AQ := hx.1.1.1.1.1
  have hkp : 0 < κr * gPhat Z.G i Z.T Z.L AQ XX := hx.1.1.1.1.2
  have hF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.1.1.2.1
  have hB : gOBwd Z.G i j Z.T Z.L AQ D Δ XX ∈ M2.domain := hx.1.1.1.2.2
  set z := mnZ L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO Δ ΔW κr xp e vc vd w
  refine ⟨⟨mhPt_extB L0 hu i j N Z 3 NU NM NO (Qc := Q) xp e _ _ _ _ _ _ hU, ?_⟩, ?_, ?_, ?_⟩
  · rw [mnKP_val]; exact hkp
  · have hroom := mnXf_room L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Rf hRf xp e vc vd w
    have hX : bundleRoom (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf).G z ∈ M1.domain := by
      show bundleRoom ((mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
        (oL := oL) (oR := oR) Δ).bundle D Rf hRf) z ∈ _
      rw [hroom]; exact hF
    have hLen : sLen D.spec (bundleRoom (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf).G z) < 2 * Δ := by
      show sLen D.spec (bundleRoom ((mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL)
        (uR := uR) (oL := oL) (oR := oR) Δ).bundle D Rf hRf) z) < _
      rw [hroom]
      show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) < _
      rw [argsFrom_length]; linarith
    refine gV_actual _ Bf Nf M1 (2 * Δ) hfit.fF z hX hLen fun l => ?_
    have hX' := hX
    obtain ⟨hL0, hW0, hWs, -⟩ := hX'
    have eW : sSl D.spec (bundleRoom (mnTf (Qc := Q) L0 hu i j N Z Δ D Rf hRf).G z) =
        (D.κ : ℝ) * (((mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) Δ).A0e (Qc := Q)).eval z *
          ((mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
            (oL := oL) (oR := oR) Δ).lenE (Qc := Q)).eval z) := by
      rw [bundleSlope]; rfl
    show |(D.β (D.σ (.inr l)) : ℝ) * (((mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL)
      (uR := uR) (oL := oL) (oR := oR) Δ).A0e (Qc := Q)).eval z *
      ((mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
        (oL := oL) (oR := oR) Δ).lenE (Qc := Q)).eval z)| < Rf
    exact drift_abs_lt hRf eW hW0 hWs (lt_of_lt_of_le hLen le_rfl) hL0 (fun hκ => hfit.dF l hκ)
  · have hroom := mnXb_room L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Rb hRb xp e vc vd w
    have hX : bundleRoom (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb).G z ∈ M2.domain := by
      show bundleRoom ((mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
        (oL := oL) (oR := oR) Δ).bundle D.reverse Rb hRb) z ∈ _
      rw [hroom]; exact hB
    have hLen : sLen D.reverse.spec
        (bundleRoom (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb).G z) < 2 * Δ := by
      show sLen D.reverse.spec (bundleRoom ((mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL)
        (uR := uR) (oL := oL) (oR := oR) Δ).bundle D.reverse Rb hRb) z) < _
      rw [hroom]
      show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) < _
      rw [argsFrom_length]; linarith
    refine gV_actual _ Bb Nb M2 (2 * Δ) hfit.fB z hX hLen fun l => ?_
    have hX' := hX
    obtain ⟨hL0, hW0, hWs, -⟩ := hX'
    have eW : sSl D.reverse.spec (bundleRoom (mnTb (Qc := Q) L0 hu i j N Z Δ D Rb hRb).G z) =
        (D.reverse.κ : ℝ) * (((mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) Δ).A0e (Qc := Q)).eval z *
          ((mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
            (oL := oL) (oR := oR) Δ).lenE (Qc := Q)).eval z) := by
      rw [bundleSlope]; rfl
    show |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ) *
      (((mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
        (oL := oL) (oR := oR) Δ).A0e (Qc := Q)).eval z *
        ((mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR)
          (oL := oL) (oR := oR) Δ).lenE (Qc := Q)).eval z)| < Rb
    exact drift_abs_lt hRb eW hW0 hWs (lt_of_lt_of_le hLen le_rfl) hL0 (fun hκ => hfit.dB l hκ)
  · intro ι
    have hT := mnIF_actual L0 hu i j N Z D M libM LU MU hthrU libU LO MO hthrO libO
      Δ ΔW κr Bf Nf Rf hRf xp e hfit.fF hΔ hF vc vd w
    have hb := transfer_abs_lt M1 _ hF
    rcases ι with ⟨q, _ | _⟩ <;>
    · have hβ : |((LU.I.β q : ℚ) : ℝ) * M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX)| < R1 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _)) (hfit.ballU q)
      simp only [mnBallU, posOne_eval, negOne_eval, TerminalExpression.eval]
      rw [hT]
      first
        | exact (ratePairs_of_abs hR1 hβ).2
        | exact (ratePairs_of_abs hR1 hβ).1
