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
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.CompIn6
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG2
import Hilbert16.TerminalAnnuli.MG3
import Hilbert16.TerminalAnnuli.MM1
import Hilbert16.TerminalAnnuli.MM2
import Hilbert16.TerminalAnnuli.MM3
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.ShortAdm
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepAct
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Trimmed mixed letters: system points over admitted base points

Over an admitted base point the auxiliary ties are the straightened states,
the straightened slope, the trimmed clocks and the drift of the trimmed
interval; the trim bundles are the trim arguments, their nested passages the
trim transfers, and the system point with the graph values lies in the
admitted set.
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
variable (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (ΔW κr Tmax : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => mmCall L0 hu i j N Z D M lib
local notation "NA" => cNa mL mR N.factor.ordinaryCount

/-- Fitted passage data of a trimmed mixed letter with trim clock lengths
below `Tmax`. -/
structure MmFit : Prop where
  fF : GFit Bf Nf M1 (2 * Tmax) Rf
  fB : GFit Bb Nb M2 (2 * Tmax) Rb
  dF : ∀ l : Fin mR, (D.κ : ℝ) ≠ 0 →
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Tmax)) ≤ Rf * |(D.κ : ℝ)|
  dB : ∀ l : Fin mL, (D.reverse.κ : ℝ) ≠ 0 →
    |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Tmax)) ≤
      Rb * |(D.reverse.κ : ℝ)|
  ball : ∀ q : Fin N.profiles.count,
    |(D.β q : ℝ)| * (D.spec.stateRadius + |D.spec.stateCenter|) < R'

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

local notation "XX" => Fin.append xp e
local notation "AQ" => l3aq (shortAtlas L0 hu) N

/-- The slope times the trim clock length. -/
theorem mm_phat_trim {p : ℝ} (hk : κr * p ≠ 0) : p * (ΔW / (κr * p)) = ΔW / κr := by
  have hp : p ≠ 0 := right_ne_zero_of_mul hk
  have hκ : κr ≠ 0 := left_ne_zero_of_mul hk
  field_simp

/-- The auxiliary tie values over a base point. -/
abbrev mmVA : Space (3 + 3) := fun q => (mmψB L0 hu i j N Z D M lib ΔW κr q).eval
  (mgPt L0 hu i j N Z 3 NA xp e (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX) 0 0)

/-- The system point over a base point with given second-stage block. -/
abbrev mmZ (w : Space (NA + 1)) : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR)) :=
  mgPt L0 hu i j N Z 3 NA xp e (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX)
    (mmVA L0 hu i j N Z D M lib ΔW κr xp e) w

theorem mmKP_val (v : Space (3 + 3)) (w : Space (NA + 1)) :
    (mmKP L0 hu i j N Z D M lib κr).eval (mgPt L0 hu i j N Z 3 NA xp e
      (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX) v w) =
      κr * gPhat Z.G i Z.T Z.L AQ XX := by
  simp only [mmKP, TerminalExpression.eval]
  rw [mgPhat_eq (Qc := Q) L0 hu i j N Z 3 NA xp e _ _ v w]

theorem mmVA_vals :
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 0 = gΥL (G := Z.G) i XX ∧
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 1 = gΥR (G := Z.G) j XX ∧
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 2 = gPhat Z.G i Z.T Z.L AQ XX ∧
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 3 =
      gΘL (G := Z.G) i XX + gTrim Z.G i Z.T Z.L AQ ΔW κr XX ∧
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 4 =
      gΘR (G := Z.G) j XX - gTrim Z.G i Z.T Z.L AQ ΔW κr XX ∧
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 5 =
      gPhat Z.G i Z.T Z.L AQ XX * (gΘR (G := Z.G) j XX - gΘL (G := Z.G) i XX) -
        2 * (ΔW / κr) := by
  have hP := mgPhat_eq (Qc := Q) L0 hu i j N Z 3 NA xp e (lgBI L0 i (mbι L0 hu N Z) XX)
    (lgBJ L0 j (mbι L0 hu N Z) XX) 0 0
  have hK := mmKP_val L0 hu i j N Z D M lib κr xp e 0 0
  refine ⟨mgSt_left (Qc := Q) L0 hu i j N Z 3 NA xp e _ _ 0 0,
    mgSt_right (Qc := Q) L0 hu i j N Z 3 NA xp e _ _ 0 0, hP, ?_, ?_, ?_⟩
  · show (mmTh1Psi L0 hu i j N Z D M lib ΔW κr).eval _ = _
    simp only [mmTh1Psi, mmTau, TerminalExpression.eval]
    rw [hK]
    simp only [mgPt, lgPt_tie]
    rw [mb_lg0]
    unfold gTrim
    ring
  · show (mmTh2Psi L0 hu i j N Z D M lib ΔW κr).eval _ = _
    simp only [mmTh2Psi, mmTau, TerminalExpression.eval]
    rw [hK]
    simp only [mgPt, lgPt_tie]
    rw [mb_lg2]
    unfold gTrim
    ring
  · show (mmDrPsi L0 hu i j N Z D M lib ΔW κr).eval _ = _
    simp only [mmDrPsi, TerminalExpression.eval]
    rw [hP]
    simp only [mgPt, lgPt_tie]
    rw [mb_lg0, mb_lg2]
    ring

theorem mmVA_drift (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0) :
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 5 = gPhat Z.G i Z.T Z.L AQ XX *
      ((gΘR (G := Z.G) j XX - gTrim Z.G i Z.T Z.L AQ ΔW κr XX) -
        (gΘL (G := Z.G) i XX + gTrim Z.G i Z.T Z.L AQ ΔW κr XX)) := by
  rw [(mmVA_vals L0 hu i j N Z D M lib ΔW κr xp e).2.2.2.2.2]
  have h := mm_phat_trim ΔW κr hk
  unfold gTrim
  linear_combination (2 : ℝ) * h

theorem mmZ_reads (w : Space (NA + 1)) :
    (fun t => mmZ L0 hu i j N Z D M lib ΔW κr xp e w
      (mmX L0 hu i j N Z (mL := mL) (mR := mR) (mbLO L0 hu N Z t))) = gord (G := Z.G) XX ∧
    (fun c => mmZ L0 hu i j N Z D M lib ΔW κr xp e w
      (mmX L0 hu i j N Z (mL := mL) (mR := mR) (mbLC L0 hu N Z c))) = gchi (G := Z.G) XX := by
  refine ⟨funext fun t => ?_, funext fun c => ?_⟩
  · simp only [mmZ, mgPt, lgPt_p]; rw [mb_gord]
  · simp only [mmZ, mgPt, lgPt_p]; rw [mb_gchi]

theorem mmXf_room (w : Space (NA + 1)) :
    bundleRoom ((mmXf L0 hu i j N Z (mL := mL) (mR := mR)).bundle (Qc := Q) D Rf hRf)
      (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) = gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX := by
  obtain ⟨h0, -, h2, h3, -, -⟩ := mmVA_vals L0 hu i j N Z D M lib ΔW κr xp e
  obtain ⟨ho, hc⟩ := mmZ_reads L0 hu i j N Z D M lib ΔW κr xp e w
  rw [ArgsData.bundleRoom_eq]
  simp only [mmXf, SForm.eval, one_mul, add_zero]
  simp only [mmZ, mgPt, lgPt_tie, lgPt_b] at ho hc ⊢
  rw [ho, hc]
  erw [h0, h2, h3, mb_lg0]
  rfl

theorem mmXb_room (w : Space (NA + 1)) :
    bundleRoom ((mmXb L0 hu i j N Z (mL := mL) (mR := mR)).bundle (Qc := Q) D.reverse Rb hRb)
      (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) = gMBwdArgs Z.G i j Z.T Z.L AQ D ΔW κr XX := by
  obtain ⟨-, h1, h2, -, h4, -⟩ := mmVA_vals L0 hu i j N Z D M lib ΔW κr xp e
  obtain ⟨ho, hc⟩ := mmZ_reads L0 hu i j N Z D M lib ΔW κr xp e w
  rw [ArgsData.bundleRoom_eq]
  simp only [mmXb, SForm.eval, one_mul, add_zero, neg_one_mul]
  simp only [mmZ, mgPt, lgPt_tie, lgPt_b] at ho hc ⊢
  rw [ho, hc]
  erw [h1, h2, h4, mb_lg2]
  simp only [gMBwdArgs]
  congr 1
  ring

variable {M1 M2 M}

theorem mmIF_actual (hF : GFit Bf Nf M1 (2 * Tmax) Rf)
    (hτ0 : 0 < gTrim Z.G i Z.T Z.L AQ ΔW κr XX) (hτ : gTrim Z.G i Z.T Z.L AQ ΔW κr XX < Tmax)
    (hx : gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX ∈ M1.domain) (w : Space (NA + 1)) :
    (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf).eval (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) =
      M1.kernel.transfer (gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX) := by
  have hroom := mmXf_room L0 hu i j N Z D M lib ΔW κr Rf hRf xp e w
  have hL : sLen D.spec (gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX) =
      gTrim Z.G i Z.T Z.L AQ ΔW κr XX := by
    show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) = _
    rw [argsFrom_length]; ring
  have hms : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  refine iterTransferX Bf _ Rf hRf Nf hF.N_pos M1 _ hx _ hroom ?_ ?_ hF.amp hF.param
    (le_trans hF.state (by linarith [Bf.wZ_pos]))
  · rw [hL]; exact lt_of_lt_of_le (by linarith) hF.len
  · rw [hL]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hms.le) hF.slope

theorem mmIB_actual (hB : GFit Bb Nb M2 (2 * Tmax) Rb)
    (hτ0 : 0 < gTrim Z.G i Z.T Z.L AQ ΔW κr XX) (hτ : gTrim Z.G i Z.T Z.L AQ ΔW κr XX < Tmax)
    (hx : gMBwdArgs Z.G i j Z.T Z.L AQ D ΔW κr XX ∈ M2.domain) (w : Space (NA + 1)) :
    (mmIB L0 hu i j N Z D M lib Bb Nb Rb hRb).eval (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) =
      M2.kernel.transfer (gMBwdArgs Z.G i j Z.T Z.L AQ D ΔW κr XX) := by
  have hroom := mmXb_room L0 hu i j N Z D M lib ΔW κr Rb hRb xp e w
  have hL : sLen D.reverse.spec (gMBwdArgs Z.G i j Z.T Z.L AQ D ΔW κr XX) =
      gTrim Z.G i Z.T Z.L AQ ΔW κr XX := by
    show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) = _
    rw [argsFrom_length]; ring
  have hms : 0 < M2.maxSlope := by
    linarith [M2.maxSlope_large, D.reverse.spec.slopeLimit_nonnegative]
  refine iterTransferX Bb _ Rb hRb Nb hB.N_pos M2 _ hx _ hroom ?_ ?_ hB.amp hB.param
    (le_trans hB.state (by linarith [Bb.wZ_pos]))
  · rw [hL]; exact lt_of_lt_of_le (by linarith) hB.len
  · rw [hL]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hms.le) hB.slope

/-- On the admitted base the trim clock length is positive and below `Tmax`. -/
theorem mm_trim_bounds (hΔW : 0 < ΔW) (hx : XX ∈ gMBase Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr M Tmax) :
    0 < gTrim Z.G i Z.T Z.L AQ ΔW κr XX ∧ gTrim Z.G i Z.T Z.L AQ ΔW κr XX < Tmax :=
  ⟨div_pos hΔW hx.1.1.2, hx.2.2.2⟩

include hR' in
/-- Graph points over the admitted base lie in the admitted set. -/
theorem mmExt_actual (hfit : MmFit N D M1 M2 Tmax Bf Nf Rf Bb Nb Rb R') (hΔW : 0 < ΔW)
    (hx : XX ∈ gMBase Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr M Tmax) (w : Space (NA + 1)) :
    mmZ L0 hu i j N Z D M lib ΔW κr xp e w ∈
      mmExt L0 hu i j N Z D M lib κr Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  have hU : XX ∈ gUBase Z.G i j Z.T Z.L AQ := hx.1.1.1
  have hF : gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX ∈ M1.domain := hx.1.2.1
  have hB : gMBwdArgs Z.G i j Z.T Z.L AQ D ΔW κr XX ∈ M2.domain := hx.1.2.2
  obtain ⟨hτ0, hτ⟩ := mm_trim_bounds L0 hu i j N Z D ΔW κr Tmax xp e hΔW hx
  set z := mmZ L0 hu i j N Z D M lib ΔW κr xp e w
  refine ⟨⟨mgPt_extB L0 hu i j N Z 3 NA Q xp e _ _ _ w hU, ?_⟩, ?_, ?_, ?_⟩
  · rw [mmKP_val]; exact hx.1.1.2
  · have hroom := mmXf_room L0 hu i j N Z D M lib ΔW κr Rf hRf xp e w
    have hX : bundleRoom (mmTf L0 hu i j N Z D M lib Rf hRf).G z ∈ M1.domain := by
      show bundleRoom ((mmXf L0 hu i j N Z (mL := mL) (mR := mR)).bundle D Rf hRf) z ∈ _
      rw [hroom]; exact hF
    have hLen : sLen D.spec (bundleRoom (mmTf L0 hu i j N Z D M lib Rf hRf).G z) < 2 * Tmax := by
      show sLen D.spec (bundleRoom ((mmXf L0 hu i j N Z (mL := mL) (mR := mR)).bundle D Rf hRf) z) < _
      rw [hroom]
      show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) < _
      rw [argsFrom_length]; linarith
    refine gV_actual _ Bf Nf M1 (2 * Tmax) hfit.fF z hX hLen fun l => ?_
    have hX' := hX
    obtain ⟨hL0, hW0, hWs, -⟩ := hX'
    have eW : sSl D.spec (bundleRoom (mmTf L0 hu i j N Z D M lib Rf hRf).G z) =
        (D.κ : ℝ) * (((mmXf L0 hu i j N Z (mL := mL) (mR := mR)).A0e (Qc := Q)).eval z *
          ((mmXf L0 hu i j N Z (mL := mL) (mR := mR)).lenE (Qc := Q)).eval z) := by
      rw [bundleSlope]; rfl
    show |(D.β (D.σ (.inr l)) : ℝ) * (((mmXf L0 hu i j N Z (mL := mL) (mR := mR)).A0e (Qc := Q)).eval z *
      ((mmXf L0 hu i j N Z (mL := mL) (mR := mR)).lenE (Qc := Q)).eval z)| < Rf
    exact drift_abs_lt hRf eW hW0 hWs (lt_of_lt_of_le hLen le_rfl) hL0 (fun hκ => hfit.dF l hκ)
  · have hroom := mmXb_room L0 hu i j N Z D M lib ΔW κr Rb hRb xp e w
    have hX : bundleRoom (mmTb L0 hu i j N Z D M lib Rb hRb).G z ∈ M2.domain := by
      show bundleRoom ((mmXb L0 hu i j N Z (mL := mL) (mR := mR)).bundle D.reverse Rb hRb) z ∈ _
      rw [hroom]; exact hB
    have hLen : sLen D.reverse.spec
        (bundleRoom (mmTb L0 hu i j N Z D M lib Rb hRb).G z) < 2 * Tmax := by
      show sLen D.reverse.spec (bundleRoom ((mmXb L0 hu i j N Z (mL := mL) (mR := mR)).bundle
        D.reverse Rb hRb) z) < _
      rw [hroom]
      show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) < _
      rw [argsFrom_length]; linarith
    refine gV_actual _ Bb Nb M2 (2 * Tmax) hfit.fB z hX hLen fun l => ?_
    have hX' := hX
    obtain ⟨hL0, hW0, hWs, -⟩ := hX'
    have eW : sSl D.reverse.spec (bundleRoom (mmTb L0 hu i j N Z D M lib Rb hRb).G z) =
        (D.reverse.κ : ℝ) * (((mmXb L0 hu i j N Z (mL := mL) (mR := mR)).A0e (Qc := Q)).eval z *
          ((mmXb L0 hu i j N Z (mL := mL) (mR := mR)).lenE (Qc := Q)).eval z) := by
      rw [bundleSlope]; rfl
    show |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ) *
      (((mmXb L0 hu i j N Z (mL := mL) (mR := mR)).A0e (Qc := Q)).eval z *
        ((mmXb L0 hu i j N Z (mL := mL) (mR := mR)).lenE (Qc := Q)).eval z)| < Rb
    exact drift_abs_lt hRb eW hW0 hWs (lt_of_lt_of_le hLen le_rfl) hL0 (fun hκ => hfit.dB l hκ)
  · intro ι
    have hT := mmIF_actual L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf xp e hfit.fF hτ0 hτ hF w
    have hb := transfer_abs_lt M1 _ hF
    rcases ι with ⟨q, _ | _⟩ <;>
    · have hβ : |(D.β q : ℝ) * M1.kernel.transfer (gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX)| < R' := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _)) (hfit.ball q)
      simp only [mmBall, posOne_eval, negOne_eval, TerminalExpression.eval]
      rw [hT]
      first
        | exact (ratePairs_of_abs hR' hβ).2
        | exact (ratePairs_of_abs hR' hβ).1

#print axioms mmExt_actual

end Hilbert16.TerminalAnnuli
