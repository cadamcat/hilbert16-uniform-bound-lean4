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
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MM1
import Hilbert16.TerminalAnnuli.MM4
import Hilbert16.TerminalAnnuli.MixedCoordinates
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
# Trimmed mixed letters: kernel arguments and output at base points

Over an admitted base point the kernel-argument ties are the mixed library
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
variable {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable {M1 : MixedRoom D.spec} {M2 : MixedRoom D.reverse.spec}
variable {M : MixedRoom D.spec} (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (ΔW κr Tmax : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')
variable (xp : Space (mbP L0 hu N Z)) (e : Space 4)

theorem mm_c0 : (Fin.castAdd 3 (0 : Fin 3) : Fin (3 + 3)) = 0 := rfl
theorem mm_c1 : (Fin.castAdd 3 (1 : Fin 3) : Fin (3 + 3)) = 1 := rfl
theorem mm_c2 : (Fin.castAdd 3 (2 : Fin 3) : Fin (3 + 3)) = 2 := rfl
theorem mm_n0 : (Fin.natAdd 3 (0 : Fin 3) : Fin (3 + 3)) = 3 := rfl
theorem mm_n1 : (Fin.natAdd 3 (1 : Fin 3) : Fin (3 + 3)) = 4 := rfl
theorem mm_n2 : (Fin.natAdd 3 (2 : Fin 3) : Fin (3 + 3)) = 5 := rfl

local notation "Q" => mmCall L0 hu i j N Z D M lib
local notation "NA" => cNa mL mR N.factor.ordinaryCount
local notation "XX" => Fin.append xp e
local notation "AQ" => l3aq (shortAtlas L0 hu) N

/-- Facts of an admitted base point used below. -/
theorem mm_base_facts (hΔW : 0 < ΔW)
    (hx : XX ∈ gMBase Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr M Tmax) :
    κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0 ∧ 0 < gTrim Z.G i Z.T Z.L AQ ΔW κr XX ∧
      gTrim Z.G i Z.T Z.L AQ ΔW κr XX < Tmax :=
  ⟨ne_of_gt hx.1.1.2, div_pos hΔW hx.1.1.2, hx.2.2.2⟩

theorem mmV1_val (hF : GFit Bf Nf M1 (2 * Tmax) Rf)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (hτ0 : 0 < gTrim Z.G i Z.T Z.L AQ ΔW κr XX) (hτ : gTrim Z.G i Z.T Z.L AQ ΔW κr XX < Tmax)
    (hx : gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX ∈ M1.domain) (w : Space (NA + 1)) :
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 0 + ΔW / κr +
      (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf).eval (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) =
      gmv1 Z.G i Z.T Z.L AQ D M1 ΔW κr XX := by
  obtain ⟨h0, -, h2, -⟩ := mmVA_vals L0 hu i j N Z D M lib ΔW κr xp e
  rw [mmIF_actual L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf xp e hF hτ0 hτ hx w, h0]
  have hpt := mm_phat_trim ΔW κr hk
  simp only [gmv1, fwdPass, gMFwdArgs]
  unfold gTrim
  rw [hpt]

theorem mmV2_val (hB : GFit Bb Nb M2 (2 * Tmax) Rb)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (hτ0 : 0 < gTrim Z.G i Z.T Z.L AQ ΔW κr XX) (hτ : gTrim Z.G i Z.T Z.L AQ ΔW κr XX < Tmax)
    (hx : gMBwdArgs Z.G i j Z.T Z.L AQ D ΔW κr XX ∈ M2.domain) (w : Space (NA + 1)) :
    mmVA L0 hu i j N Z D M lib ΔW κr xp e 1 + -(ΔW / κr) +
      (mmIB L0 hu i j N Z D M lib Bb Nb Rb hRb).eval (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) =
      gmv2 Z.G i j Z.T Z.L AQ D M2 ΔW κr XX := by
  obtain ⟨-, h1, -⟩ := mmVA_vals L0 hu i j N Z D M lib ΔW κr xp e
  rw [mmIB_actual L0 hu i j N Z D lib ΔW κr Tmax Bb Nb Rb hRb xp e hB hτ0 hτ hx w, h1]
  have hpt := mm_phat_trim ΔW κr hk
  simp only [gmv2, bwdPass, gMBwdArgs]
  unfold gTrim
  rw [neg_mul, hpt]

theorem mmAmpL_val (hF : GFit Bf Nf M1 (2 * Tmax) Rf)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (hτ0 : 0 < gTrim Z.G i Z.T Z.L AQ ΔW κr XX) (hτ : gTrim Z.G i Z.T Z.L AQ ΔW κr XX < Tmax)
    (hx : gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX ∈ M1.domain) (w : Space (NA + 1)) (l : Fin mL) :
    (mmAmpL L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf R' hR' l).eval
        (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) =
      gchi (G := Z.G) XX (D.σ (.inl l)) * Real.exp ((D.a (D.σ (.inl l)) : ℝ) *
        (gΘL (G := Z.G) i XX + gTrim Z.G i Z.T Z.L AQ ΔW κr XX) +
        (D.β (D.σ (.inl l)) : ℝ) * gmv1 Z.G i Z.T Z.L AQ D M1 ΔW κr XX) := by
  obtain ⟨-, -, -, h3, -, -⟩ := mmVA_vals L0 hu i j N Z D M lib ΔW κr xp e
  rw [← mmV1_val L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf xp e hF hk hτ0 hτ hx w]
  simp only [mmAmpL, mmAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [mmZ, mgPt, lgPt_tie, lgPt_b, lgPt_p, mm_c0, mm_c1, mm_c2, mm_n0, mm_n1, mm_n2]
  rw [mb_gchi, ← Real.exp_add]
  erw [h3]
  congr 2
  ring

theorem mmAmpR_val (hF : GFit Bf Nf M1 (2 * Tmax) Rf)
    (hk : κr * gPhat Z.G i Z.T Z.L AQ XX ≠ 0)
    (hτ0 : 0 < gTrim Z.G i Z.T Z.L AQ ΔW κr XX) (hτ : gTrim Z.G i Z.T Z.L AQ ΔW κr XX < Tmax)
    (hx : gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX ∈ M1.domain) (w : Space (NA + 1)) (l : Fin mR) :
    (mmAmpR L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf R' hR' l).eval
        (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) =
      gchi (G := Z.G) XX (D.σ (.inr l)) * Real.exp ((D.a (D.σ (.inr l)) : ℝ) *
        (gΘR (G := Z.G) j XX - gTrim Z.G i Z.T Z.L AQ ΔW κr XX) +
        (D.β (D.σ (.inr l)) : ℝ) * gmv1 Z.G i Z.T Z.L AQ D M1 ΔW κr XX +
        (D.β (D.σ (.inr l)) : ℝ) * (gPhat Z.G i Z.T Z.L AQ XX *
          ((gΘR (G := Z.G) j XX - gTrim Z.G i Z.T Z.L AQ ΔW κr XX) -
            (gΘL (G := Z.G) i XX + gTrim Z.G i Z.T Z.L AQ ΔW κr XX)))) := by
  obtain ⟨-, -, -, -, h4, -⟩ := mmVA_vals L0 hu i j N Z D M lib ΔW κr xp e
  have h5 := mmVA_drift L0 hu i j N Z D M lib ΔW κr xp e hk
  rw [← mmV1_val L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf xp e hF hk hτ0 hτ hx w, ← h5]
  simp only [mmAmpR, mmAmp, TerminalExpression.eval, expOp_eval, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, supp1_sum]
  simp only [mmZ, mgPt, lgPt_tie, lgPt_b, lgPt_p, mm_c0, mm_c1, mm_c2, mm_n0, mm_n1, mm_n2]
  rw [mb_gchi, ← Real.exp_add]
  erw [h4]
  congr 2
  ring

/-- The kernel-argument ties are the mixed library arguments of the letter. -/
theorem mmArgs_vec (hfit : MmFit N D M1 M2 Tmax Bf Nf Rf Bb Nb Rb R') (hΔW : 0 < ΔW)
    (hx : XX ∈ gMBase Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr M Tmax) (w : Space (NA + 1)) :
    (fun q => (mmArgs L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf R' hR' q).eval
      (mmZ L0 hu i j N Z D M lib ΔW κr xp e w)) = gMCompArgs Z.G i j Z.T Z.L AQ D M1 ΔW κr XX := by
  obtain ⟨hk, hτ0, hτ⟩ := mm_base_facts L0 hu i j N Z D ΔW κr Tmax xp e hΔW hx
  have hF : gMFwdArgs Z.G i Z.T Z.L AQ D ΔW κr XX ∈ M1.domain := hx.1.2.1
  obtain ⟨-, -, h2, h3, h4, -⟩ := mmVA_vals L0 hu i j N Z D M lib ΔW κr xp e
  have h5 := mmVA_drift L0 hu i j N Z D M lib ΔW κr xp e hk
  obtain ⟨ho, -⟩ := mmZ_reads L0 hu i j N Z D M lib ΔW κr xp e w
  have hL := mmAmpL_val L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf R' hR' xp e hfit.fF hk hτ0 hτ hF w
  have hR := mmAmpR_val L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf R' hR' xp e hfit.fF hk hτ0 hτ hF w
  have hcomp : gMCompArgs Z.G i j Z.T Z.L AQ D M1 ΔW κr XX =
      argsFrom D (gord (G := Z.G) XX) (gPhat Z.G i Z.T Z.L AQ XX) (gchi (G := Z.G) XX)
        (gΘL (G := Z.G) i XX + gTrim Z.G i Z.T Z.L AQ ΔW κr XX)
        (gmv1 Z.G i Z.T Z.L AQ D M1 ΔW κr XX)
        (gΘR (G := Z.G) j XX - gTrim Z.G i Z.T Z.L AQ ΔW κr XX) := rfl
  rw [hcomp]
  funext q
  refine Fin.addCases (m := 1) (n := 1 + (mL + (mR + (1 + (N.factor.ordinaryCount + 1)))))
    (fun q0 => ?_) (fun q1 => ?_) q
  · rw [Subsingleton.elim q0 0]
    simp only [mmArgs, Fin.addCases_left, TerminalExpression.eval, mmZ, mgPt, lgPt_b]
    show _ = mixedLength _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_length]
    erw [h3, h4]
    ring
  refine Fin.addCases (m := 1) (n := mL + (mR + (1 + (N.factor.ordinaryCount + 1))))
    (fun s0 => ?_) (fun q2 => ?_) q1
  · rw [Subsingleton.elim s0 0]
    simp only [mmArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval, mmZ, mgPt,
      lgPt_b]
    show _ = mixedSlope _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_slope]
    erw [h5]
    ring
  refine Fin.addCases (m := mL) (n := mR + (1 + (N.factor.ordinaryCount + 1)))
    (fun l => ?_) (fun q3 => ?_) q2
  · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right]
    rw [hL l]
    show _ = mixedLeft _ _ _ (argsFrom _ _ _ _ _ _ _) l
    rw [argsFrom_left]
    rfl
  refine Fin.addCases (m := mR) (n := 1 + (N.factor.ordinaryCount + 1))
    (fun l => ?_) (fun q4 => ?_) q3
  · simp only [mmArgs, Fin.addCases_left, Fin.addCases_right]
    rw [hR l]
    show _ = mixedRight _ _ _ (argsFrom _ _ _ _ _ _ _) l
    rw [argsFrom_right]
    congr 2
    ring
  refine Fin.addCases (m := 1) (n := N.factor.ordinaryCount + 1) (fun z0 => ?_) (fun s => ?_) q4
  · rw [Subsingleton.elim z0 0]
    simp only [mmArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval]
    show _ = mixedInput _ _ _ (argsFrom _ _ _ _ _ _ _)
    rw [argsFrom_input]
  · simp only [mmArgs, Fin.addCases_right]
    show _ = mixedParam _ _ _ (argsFrom _ _ _ _ _ _ _) s
    rw [argsFrom_param]
    induction s using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Fin.snoc_last, TerminalExpression.eval, mmZ, mgPt, lgPt_b]
      erw [h2]
    | cast t =>
      simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, TerminalExpression.eval]
      exact congrFun ho t

/-- The output tie is the output of the letter. -/
theorem mmOut_val (hfit : MmFit N D M1 M2 Tmax Bf Nf Rf Bb Nb Rb R') (hΔW : 0 < ΔW)
    (hx : XX ∈ gMBase Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr M Tmax) (w : Space (NA + 1)) :
    (mmOut L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb).eval
      (mmZ L0 hu i j N Z D M lib ΔW κr xp e w) = gMOutput Z.G i j Z.T Z.L AQ D M1 M2 ΔW κr XX := by
  obtain ⟨hk, hτ0, hτ⟩ := mm_base_facts L0 hu i j N Z D ΔW κr Tmax xp e hΔW hx
  have h5 := mmVA_drift L0 hu i j N Z D M lib ΔW κr xp e hk
  have h1 := mmV1_val L0 hu i j N Z D lib ΔW κr Tmax Bf Nf Rf hRf xp e hfit.fF hk hτ0 hτ hx.1.2.1 w
  have h2 := mmV2_val L0 hu i j N Z D lib ΔW κr Tmax Bb Nb Rb hRb xp e hfit.fB hk hτ0 hτ hx.1.2.2 w
  simp only [mmOut, mmV1, mmV2, TerminalExpression.eval, mmZ, mgPt, lgPt_b, mm_c0, mm_c1, mm_c2,
    mm_n0, mm_n1, mm_n2] at h1 h2 ⊢
  unfold gMOutput
  rw [← h1, ← h2]
  erw [h5]
  ring

#print axioms mmArgs_vec
#print axioms mmOut_val

end Hilbert16.TerminalAnnuli
