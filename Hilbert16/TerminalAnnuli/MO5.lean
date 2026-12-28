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
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LayerArgsFrom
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
import Hilbert16.TerminalAnnuli.MO1
import Hilbert16.TerminalAnnuli.MO4
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MxB2
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Mixed-trimmed one-rate letters: kernel arguments and output at base points

Over an admitted base point the kernel-argument ties are the one-rate kernel
arguments of the letter on the trimmed interval, and the output tie is its
trimmed straightened displacement.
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
variable {M1 : MixedRoom D.spec} {M2 : MixedRoom D.reverse.spec}
variable {LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount}
  {M : LayerRoom LO.spec} (hthr : 0 < M.thr)
  (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)))
variable (Δ : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')
variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

theorem mo_c0 : (Fin.castAdd 1 (0 : Fin 3) : Fin (3 + 1)) = 0 := rfl
theorem mo_c1 : (Fin.castAdd 1 (1 : Fin 3) : Fin (3 + 1)) = 1 := rfl
theorem mo_c2 : (Fin.castAdd 1 (2 : Fin 3) : Fin (3 + 1)) = 2 := rfl
theorem mo_c3 : (Fin.natAdd 3 (0 : Fin 1) : Fin (3 + 1)) = 3 := rfl

local notation "Q" => moCall L0 hu i j N Z LO M hthr lib
local notation "NA" => oNa oL oR N.factor.ordinaryCount Z.S0.card
local notation "XX" => Fin.append xp e
local notation "AQ" => l3aq (shortAtlas L0 hu) N

theorem moV1_val (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain) (w : Space (NA + 1)) :
    (moVA L0 hu i j N Z LO M hthr lib Δ xp e 0) + Δ * (moVA L0 hu i j N Z LO M hthr lib Δ xp e 2) +
      (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf).eval (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) =
      gov1 Z.G i Z.T Z.L AQ D M1 Δ XX := by
  obtain ⟨h0, -, h2, -⟩ := moVA_vals L0 hu i j N Z LO M hthr lib Δ xp e
  rw [moIF_actual L0 hu i j N Z D hthr lib Δ Bf Nf Rf hRf xp e hF hΔ hx w, h0, h2]
  simp only [gov1, fwdPass, gOFwd]
  ring

theorem moV2_val (hB : GFit Bb Nb M2 (2 * Δ) Rb) (hΔ : 0 < Δ)
    (hx : gOBwd Z.G i j Z.T Z.L AQ D Δ XX ∈ M2.domain) (w : Space (NA + 1)) :
    (moVA L0 hu i j N Z LO M hthr lib Δ xp e 1) + (-Δ) * (moVA L0 hu i j N Z LO M hthr lib Δ xp e 2) +
      (moIB L0 hu i j N Z D LO M hthr lib Δ Bb Nb Rb hRb).eval (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) =
      gov2 Z.G i j Z.T Z.L AQ D M2 Δ XX := by
  obtain ⟨-, h1, h2, -⟩ := moVA_vals L0 hu i j N Z LO M hthr lib Δ xp e
  rw [moIB_actual L0 hu i j N Z D hthr lib Δ Bb Nb Rb hRb xp e hB hΔ hx w, h1, h2]
  simp only [gov2, bwdPass, gOBwd]
  ring

theorem moAmpL_val (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain) (w : Space (NA + 1)) (q : Fin N.profiles.count) :
    (moAmpL L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' q).eval
        (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) =
      gchi (G := Z.G) XX q * Real.exp ((AQ q : ℝ) * (gΘL (G := Z.G) i XX + Δ) +
        ((LO.I.β q : ℚ) : ℝ) * gov1 Z.G i Z.T Z.L AQ D M1 Δ XX) := by
  rw [← moV1_val L0 hu i j N Z D hthr lib Δ Bf Nf Rf hRf xp e hF hΔ hx w]
  simp only [moAmpL, moAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [moZ, mgPt, lgPt_tie, lgPt_b, lgPt_p, mo_c0, mo_c1, mo_c2, mo_c3]
  rw [mb_gchi, ← Real.exp_add]
  erw [mb_lg0]
  congr 2
  simp only [moA, moBe]
  ring

theorem moAmpR_val (hF : GFit Bf Nf M1 (2 * Δ) Rf) (hΔ : 0 < Δ)
    (hx : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain) (w : Space (NA + 1)) (q : Fin N.profiles.count) :
    (moAmpR L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' q).eval
        (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) =
      gchi (G := Z.G) XX q * Real.exp ((AQ q : ℝ) * (gΘR (G := Z.G) j XX - Δ) +
        ((LO.I.β q : ℚ) : ℝ) * gov1 Z.G i Z.T Z.L AQ D M1 Δ XX +
        ((LO.I.β q : ℚ) : ℝ) * (gPhat Z.G i Z.T Z.L AQ XX *
          ((gΘR (G := Z.G) j XX - Δ) - (gΘL (G := Z.G) i XX + Δ)))) := by
  obtain ⟨-, -, -, h3⟩ := moVA_vals L0 hu i j N Z LO M hthr lib Δ xp e
  rw [← moV1_val L0 hu i j N Z D hthr lib Δ Bf Nf Rf hRf xp e hF hΔ hx w, ← h3]
  simp only [moAmpR, moAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [moZ, mgPt, lgPt_tie, lgPt_b, lgPt_p, mo_c0, mo_c1, mo_c2, mo_c3]
  rw [mb_gchi, ← Real.exp_add]
  erw [mb_lg2]
  congr 2
  simp only [moA, moBe]
  ring

/-- The kernel-argument ties are the one-rate kernel arguments of the letter. -/
theorem moArgs_vec (hfit : MoFit L0 hu N Z D M1 M2 LO Δ Bf Nf Rf Bb Nb Rb R') (hΔ : 0 < Δ)
    (hx : XX ∈ gOBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LO M) (w : Space (NA + 1)) :
    (fun q => (moArgs L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' q).eval
      (moZ L0 hu i j N Z LO M hthr lib Δ xp e w)) = gOMain Z.G i j Z.T Z.L AQ D M1 Δ LO XX := by
  have hF : gOFwd Z.G i Z.T Z.L AQ D Δ XX ∈ M1.domain := hx.1.2.1
  obtain ⟨-, -, h2, h3⟩ := moVA_vals L0 hu i j N Z LO M hthr lib Δ xp e
  obtain ⟨ho, -⟩ := moZ_reads L0 hu i j N Z LO M hthr lib Δ xp e w
  have hL := moAmpL_val L0 hu i j N Z D hthr lib Δ Bf Nf Rf hRf R' hR' xp e hfit.fF hΔ hF w
  have hR := moAmpR_val L0 hu i j N Z D hthr lib Δ Bf Nf Rf hRf R' hR' xp e hfit.fF hΔ hF w
  apply layer_ext (e := oL) (h := oR) (p := layerParDim N.factor.ordinaryCount Z.S0.card)
  · show (moArgs L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' (Fin.castAdd _ 0)).eval _ = _
    simp only [gOMain]
    erw [layerArgsFrom_rate]
    simp only [moArgs, Fin.addCases_left, moLenE, TerminalExpression.eval, moZ, mgPt, lgPt_tie]
    erw [mb_lg0, mb_lg2]
    ring
  · funext l
    show (moArgs L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' (Fin.natAdd 1 (Fin.castAdd _ l))).eval _ = _
    simp only [gOMain]
    erw [layerArgsFrom_left]
    simp only [moArgs, Fin.addCases_left, Fin.addCases_right]
    exact hL _
  · funext l
    show (moArgs L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR'
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ l)))).eval _ = _
    simp only [gOMain]
    erw [layerArgsFrom_right]
    simp only [moArgs, Fin.addCases_left, Fin.addCases_right]
    rw [hR]
  · show (moArgs L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR'
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0))))).eval _ = _
    simp only [gOMain]
    erw [layerArgsFrom_input]
    simp only [moArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval]
  · funext s
    show (moArgs L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR'
      (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 s))))).eval _ = _
    simp only [gOMain]
    erw [layerArgsFrom_param]
    simp only [moArgs, Fin.addCases_right]
    induction s using Fin.lastCases with
    | last =>
      rw [layerPar_W]
      simp only [moParE, Fin.lastCases_last, TerminalExpression.eval, moZ, mgPt, lgPt_b, mo_c3]
      erw [h3]
      ring
    | cast t =>
      refine Fin.addCases (fun u => ?_) (fun s' => ?_) t
      · induction u using Fin.lastCases with
        | last =>
          rw [layerPar_p]
          simp only [moParE, Fin.lastCases_castSucc, Fin.addCases_left, Fin.lastCases_last,
            TerminalExpression.eval, moZ, mgPt, lgPt_b, mo_c2]
          exact h2
        | cast l =>
          rw [layerPar_ord]
          simp only [moParE, Fin.lastCases_castSucc, Fin.addCases_left, TerminalExpression.eval]
          exact congrFun ho l
      · rw [layerPar_s]
        simp only [moParE, Fin.lastCases_castSucc, Fin.addCases_right]
        exact hL _

/-- The output tie is the output of the letter. -/
theorem moOut_val (hfit : MoFit L0 hu N Z D M1 M2 LO Δ Bf Nf Rf Bb Nb Rb R') (hΔ : 0 < Δ)
    (hx : XX ∈ gOBase Z.G i j Z.T Z.L AQ D M1 M2 Δ LO M) (w : Space (NA + 1)) :
    (moOut L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb).eval
      (moZ L0 hu i j N Z LO M hthr lib Δ xp e w) = gOOutput Z.G i j Z.T Z.L AQ D M1 M2 Δ XX := by
  obtain ⟨-, -, -, h3⟩ := moVA_vals L0 hu i j N Z LO M hthr lib Δ xp e
  have h1 := moV1_val L0 hu i j N Z D hthr lib Δ Bf Nf Rf hRf xp e hfit.fF hΔ hx.1.2.1 w
  have h2 := moV2_val L0 hu i j N Z D hthr lib Δ Bb Nb Rb hRb xp e hfit.fB hΔ hx.1.2.2 w
  simp only [moOut, moV1, moV2, TerminalExpression.eval, moZ, mgPt, lgPt_b, mo_c0, mo_c1, mo_c2, mo_c3] at h1 h2 ⊢
  unfold gOOutput
  rw [← h1, ← h2]
  erw [h3]
  ring

#print axioms moArgs_vec
#print axioms moOut_val

end Hilbert16.TerminalAnnuli
