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
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG2
import Hilbert16.TerminalAnnuli.MG3
import Hilbert16.TerminalAnnuli.MO1
import Hilbert16.TerminalAnnuli.MO2
import Hilbert16.TerminalAnnuli.MO3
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
# Mixed-trimmed one-rate letters: system points over admitted base points

Over an admitted base point, the system point with the graph values lies in
the admitted set; the trim bundles are the trim arguments and their nested
passages the trim transfers; the kernel-argument ties are the one-rate
kernel arguments of the letter and the output tie its output.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

/-- Layer points with equal blocks are equal. -/
theorem layer_ext {e h p : ℕ} (x y : Space (1 + (e + (h + (1 + p)))))
    (h1 : layerRate e h p x = layerRate e h p y) (h2 : layerLeft e h p x = layerLeft e h p y)
    (h3 : layerRight e h p x = layerRight e h p y) (h4 : layerInput e h p x = layerInput e h p y)
    (h5 : layerParam e h p x = layerParam e h p y) : x = y :=
  (layerEquiv e h p).injective (by rw [layerEquiv_apply, layerEquiv_apply, h1, h2, h3, h4, h5])

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR oL oR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
variable (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
  (M : LayerRoom LO.spec) (hthr : 0 < M.thr)
  (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)))
variable (Δ : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => moCall L0 hu i j N Z LO M hthr lib
local notation "NA" => oNa oL oR N.factor.ordinaryCount Z.S0.card

/-- Fitted passage data of a mixed-trimmed one-rate letter. -/
structure MoFit : Prop where
  fF : GFit Bf Nf M1 (2 * Δ) Rf
  fB : GFit Bb Nb M2 (2 * Δ) Rb
  dF : ∀ l : Fin mR, (D.κ : ℝ) ≠ 0 →
    |(D.β (D.σ (.inr l)) : ℝ)| * (M1.maxSlope * (2 * Δ)) ≤ Rf * |(D.κ : ℝ)|
  dB : ∀ l : Fin mL, (D.reverse.κ : ℝ) ≠ 0 →
    |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ)| * (M2.maxSlope * (2 * Δ)) ≤ Rb * |(D.reverse.κ : ℝ)|
  ball : ∀ q : Fin N.profiles.count,
    |((LO.I.β q : ℚ) : ℝ)| * (D.spec.stateRadius + |D.spec.stateCenter|) < R'

variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

local notation "XX" => Fin.append xp e
local notation "AQ" => l3aq (shortAtlas L0 hu) N

/-- The auxiliary tie values over a base point. -/
abbrev moVA : Space (3 + 1) := fun q => (moψB L0 hu i j N Z LO M hthr lib Δ q).eval
  (mgPt L0 hu i j N Z 1 NA xp e (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX) 0 0)

/-- The system point over a base point with given second-stage block. -/
abbrev moZ (w : Space (NA + 1)) : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)) :=
  mgPt L0 hu i j N Z 1 NA xp e (lgBI L0 i (mbι L0 hu N Z) XX) (lgBJ L0 j (mbι L0 hu N Z) XX)
    (moVA L0 hu i j N Z LO M hthr lib Δ xp e) w

theorem moVA_vals :
    moVA L0 hu i j N Z LO M hthr lib Δ xp e 0 = gΥL (G := Z.G) i XX ∧
    moVA L0 hu i j N Z LO M hthr lib Δ xp e 1 = gΥR (G := Z.G) j XX ∧
    moVA L0 hu i j N Z LO M hthr lib Δ xp e 2 = gPhat Z.G i Z.T Z.L AQ XX ∧
    moVA L0 hu i j N Z LO M hthr lib Δ xp e 3 = gPhat Z.G i Z.T Z.L AQ XX *
      ((gΘR (G := Z.G) j XX - Δ) - (gΘL (G := Z.G) i XX + Δ)) := by
  refine ⟨mgSt_left (Qc := Q) L0 hu i j N Z 1 NA xp e _ _ 0 0,
    mgSt_right (Qc := Q) L0 hu i j N Z 1 NA xp e _ _ 0 0,
    mgPhat_eq (Qc := Q) L0 hu i j N Z 1 NA xp e _ _ 0 0, ?_⟩
  show (moψB L0 hu i j N Z LO M hthr lib Δ (Fin.natAdd 3 0)).eval _ = _
  simp only [moψB, Fin.append_right, moDrPsi, TerminalExpression.eval]
  rw [mgPhat_eq (Qc := Q) L0 hu i j N Z 1 NA xp e _ _ 0 0]
  simp only [moLenE, TerminalExpression.eval, mgPt, lgPt_tie]
  rw [mb_lg0, mb_lg2]
  ring

theorem moZ_reads (w : Space (NA + 1)) :
    (fun t => moZ L0 hu i j N Z LO M hthr lib Δ xp e w (moX L0 hu i j N Z (mbLO L0 hu N Z t))) =
      gord (G := Z.G) XX ∧
    (fun c => moZ L0 hu i j N Z LO M hthr lib Δ xp e w (moX L0 hu i j N Z (mbLC L0 hu N Z c))) =
      gchi (G := Z.G) XX := by
  refine ⟨funext fun t => ?_, funext fun c => ?_⟩
  · simp only [moZ, mgPt, lgPt_p]; rw [mb_gord]
  · simp only [moZ, mgPt, lgPt_p]; rw [mb_gchi]

theorem moXf_room (w : Space (NA + 1)) :
    bundleRoom ((moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).bundle (Qc := Q) D Rf hRf)
      (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) = gOFwd Z.G i Z.T Z.L AQ D Δ XX := by
  obtain ⟨h0, -, h2, -⟩ := moVA_vals L0 hu i j N Z LO M hthr lib Δ xp e
  obtain ⟨ho, hc⟩ := moZ_reads L0 hu i j N Z LO M hthr lib Δ xp e w
  rw [ArgsData.bundleRoom_eq]
  simp only [moXf, SForm.eval, one_mul, add_zero]
  simp only [moZ, mgPt, lgPt_tie, lgPt_b] at ho hc ⊢
  rw [ho, hc]
  erw [h0, h2, mb_lg0]
  rfl

theorem moXb_room (w : Space (NA + 1)) :
    bundleRoom ((moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).bundle (Qc := Q) D.reverse Rb hRb)
      (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) = gOBwd Z.G i j Z.T Z.L AQ D Δ XX := by
  obtain ⟨-, h1, h2, -⟩ := moVA_vals L0 hu i j N Z LO M hthr lib Δ xp e
  obtain ⟨ho, hc⟩ := moZ_reads L0 hu i j N Z LO M hthr lib Δ xp e w
  rw [ArgsData.bundleRoom_eq]
  simp only [moXb, SForm.eval, one_mul, add_zero, neg_one_mul]
  simp only [moZ, mgPt, lgPt_tie, lgPt_b] at ho hc ⊢
  rw [ho, hc]
  erw [h1, h2, mb_lg2]
  rfl

variable {M1 M2 LO M}

theorem moIF_actual (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain) (w : Space (NA + 1)) :
    (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf).eval (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) =
      M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX) := by
  have hroom := moXf_room L0 hu i j N Z D LO M hthr lib Δ Rf hRf xp e w
  have hL : sLen D.spec (gOFwd Z.G i Z.T Z.L AQ D Δ XX) = Δ := by
    show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) = _
    rw [argsFrom_length]; ring
  have hms : 0 < M1.maxSlope := by linarith [M1.maxSlope_large, D.spec.slopeLimit_nonnegative]
  refine iterTransferX Bf _ Rf hRf Nf hF.N_pos M1 _ hx _ hroom ?_ ?_ hF.amp hF.param
    (le_trans hF.state (by linarith [Bf.wZ_pos]))
  · rw [hL]; exact lt_of_lt_of_le (by linarith) hF.len
  · rw [hL]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hms.le) hF.slope

theorem moIB_actual (hB : GFit Bb Nb M2 (2 * Δ) Rb) (hΔ : 0 < Δ)
    (hx : gOBwd Z.G i j Z.T Z.L AQ D Δ XX ∈ M2.domain) (w : Space (NA + 1)) :
    (moIB L0 hu i j N Z D LO M hthr lib Δ Bb Nb Rb hRb).eval (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) =
      M2.kernel.transfer (gOBwd Z.G i j Z.T Z.L AQ D Δ XX) := by
  have hroom := moXb_room L0 hu i j N Z D LO M hthr lib Δ Rb hRb xp e w
  have hL : sLen D.reverse.spec (gOBwd Z.G i j Z.T Z.L AQ D Δ XX) = Δ := by
    show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) = _
    rw [argsFrom_length]; ring
  have hms : 0 < M2.maxSlope := by
    linarith [M2.maxSlope_large, D.reverse.spec.slopeLimit_nonnegative]
  refine iterTransferX Bb _ Rb hRb Nb hB.N_pos M2 _ hx _ hroom ?_ ?_ hB.amp hB.param
    (le_trans hB.state (by linarith [Bb.wZ_pos]))
  · rw [hL]; exact lt_of_lt_of_le (by linarith) hB.len
  · rw [hL]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hms.le) hB.slope

include hR' in
/-- Graph points over the admitted base lie in the admitted set. -/
theorem moExt_actual (hfit : MoFit L0 hu N Z D M1 M2 LO Δ Bf Nf Rf Bb Nb Rb R') (hΔ : 0 < Δ)
    (hx : XX ∈ gOBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LO M) (w : Space (NA + 1)) :
    moZ L0 hu i j N Z LO M hthr lib Δ xp e w ∈
      moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  have hU : XX ∈ gUBase Z.G i j Z.T Z.L AQ := hx.1.1
  have hF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.2.1
  have hB : gOBwd Z.G i j Z.T Z.L AQ D Δ XX ∈ M2.domain := hx.1.2.2
  set z := moZ L0 hu i j N Z LO M hthr lib Δ xp e w
  refine ⟨mgPt_extB L0 hu i j N Z 1 NA Q xp e _ _ _ w hU, ?_, ?_, ?_⟩
  · have hroom := moXf_room L0 hu i j N Z D LO M hthr lib Δ Rf hRf xp e w
    have hX : bundleRoom (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf).G z ∈ M1.domain := by
      show bundleRoom ((moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).bundle D Rf hRf) z ∈ _
      rw [hroom]; exact hF
    have hLen : sLen D.spec (bundleRoom (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf).G z) < 2 * Δ := by
      show sLen D.spec (bundleRoom ((moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).bundle D Rf hRf) z) < _
      rw [hroom]
      show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) < _
      rw [argsFrom_length]; linarith
    refine gV_actual _ Bf Nf M1 (2 * Δ) hfit.fF z hX hLen fun l => ?_
    have hX' := hX
    obtain ⟨hL0, hW0, hWs, -⟩ := hX'
    have eW : sSl D.spec (bundleRoom (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf).G z) =
        (D.κ : ℝ) * (((moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).A0e (Qc := Q)).eval z *
          ((moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).lenE (Qc := Q)).eval z) := by
      rw [bundleSlope]; rfl
    show |(D.β (D.σ (.inr l)) : ℝ) * (((moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).A0e (Qc := Q)).eval z *
      ((moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).lenE (Qc := Q)).eval z)| < Rf
    exact drift_abs_lt hRf eW hW0 hWs (lt_of_lt_of_le hLen le_rfl) hL0 (fun hκ => hfit.dF l hκ)
  · have hroom := moXb_room L0 hu i j N Z D LO M hthr lib Δ Rb hRb xp e w
    have hX : bundleRoom (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb).G z ∈ M2.domain := by
      show bundleRoom ((moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).bundle D.reverse Rb hRb) z ∈ _
      rw [hroom]; exact hB
    have hLen : sLen D.reverse.spec
        (bundleRoom (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb).G z) < 2 * Δ := by
      show sLen D.reverse.spec (bundleRoom ((moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).bundle
        D.reverse Rb hRb) z) < _
      rw [hroom]
      show mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _) < _
      rw [argsFrom_length]; linarith
    refine gV_actual _ Bb Nb M2 (2 * Δ) hfit.fB z hX hLen fun l => ?_
    have hX' := hX
    obtain ⟨hL0, hW0, hWs, -⟩ := hX'
    have eW : sSl D.reverse.spec (bundleRoom (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb).G z) =
        (D.reverse.κ : ℝ) * (((moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).A0e (Qc := Q)).eval z *
          ((moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).lenE (Qc := Q)).eval z) := by
      rw [bundleSlope]; rfl
    show |(D.reverse.β (D.reverse.σ (.inr l)) : ℝ) *
      (((moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).A0e (Qc := Q)).eval z *
        ((moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).lenE (Qc := Q)).eval z)| < Rb
    exact drift_abs_lt hRb eW hW0 hWs (lt_of_lt_of_le hLen le_rfl) hL0 (fun hκ => hfit.dB l hκ)
  · intro ι
    have hT := moIF_actual L0 hu i j N Z D hthr lib Δ Bf Nf Rf hRf xp e hfit.fF hΔ hF w
    have hb := transfer_abs_lt M1 _ hF
    rcases ι with ⟨q, _ | _⟩ <;>
    · have hβ : |moBe L0 hu N Z LO q * M1.kernel.transfer (gOFwd Z.G i Z.T Z.L AQ D Δ XX)| < R' := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _)) (hfit.ball q)
      simp only [moBall, posOne_eval, negOne_eval, TerminalExpression.eval]
      rw [hT]
      first
        | exact (ratePairs_of_abs hR' hβ).2
        | exact (ratePairs_of_abs hR' hβ).1

#print axioms moExt_actual

end Hilbert16.TerminalAnnuli
