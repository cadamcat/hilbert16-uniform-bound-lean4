import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongMain
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Long.LongSubarc
import Hilbert16.PowerAnnuli.Long.LongSystem
import Hilbert16.PowerAnnuli.Long.TrimInverse
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Long annular letters represent actual subarcs

An actual subarc with admitted ends whose step parameters of length `Δ / n`
are admitted at every point is represented by the long annular letter: the
mismatch vanishes along actual paths, and in the chart direction fixing the
right clock it moves through the backward trim map of the logarithmic state,
whose derivative is nonzero.
Source: 10-terminal.tex:160-194, 764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

namespace LongLetterData

variable {N : AnnulusData P ε} (hc : N.clockPower = 1)
  (G : LongLetterData N.profiles.count N.factor.ordinaryCount) (hW : LongFit N G.W)
  (hσ : G.σ * G.σ = 1) (hΔ : 0 < G.Δ) {n : ℕ} (hn : 0 < n)
  (hopF : ∀ w ∈ ball G.opF.center G.opF.radius, w ∈ (stepDataOf N).opDom n ∧
    G.opF.value w = (stepDataOf N).total n (StepData.startStep n w))
  (hopB : ∀ w ∈ ball G.opB.center G.opB.radius, w ∈ (stepDataOf N).opDom n ∧
    G.opB.value w = (stepDataOf N).total n (StepData.startStep n w))

local notation "XP" V:max eL:max eR:max => Fin.append (annLetterParam L0 N V) (endpointPair eL eR)

set_option maxHeartbeats 1000000 in
include hc hW hΔ hn hopF hopB in
/-- An actual subarc with admitted ends and admitted step parameters is
represented by the long annular letter. -/
theorem long_terminal_subarc (hthr : 0 < G.M.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.M.certificate hthr)))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hb : XP V (curve start) (curve finish) ∈ G.longBase L0 i j)
    (hpts : ∀ t ∈ Icc start finish, pointStep N V (G.Δ / n) (curve t) ∈ (stepDataOf N).params) :
    Nonempty (TerminalSubarc (annLongLetter L0 i j N G hσ hthr lib) V curve start finish) := by
  have hV := h.degree
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg hb'
    exact long_mismatch_path L0 i j hc G hW hσ hΔ hn hopF hopB V hV γ α β hαβ hγ hreg hb'
  · set S := stepDataOf N with hS
    set eL := curve start with heL
    set z₀ := curve finish with hz₀
    have hfin : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region :=
      h.admissible finish (right_mem_Icc.mpr h.ordered.le)
    have hch := (chartSet_ann_iff L0 N V i j eL z₀).mp hb.1.1.1
    obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ := literal_chart_regular L0 V hV j z₀ hfin hch.2
    set Θ : Plane → ℝ := fun z => L0.slot j (L0.clockSlot j)
      (Fin.append (L0.param V) (planeCoordinates z)) with hΘdef
    set Υ : Plane → ℝ := fun z => L0.slot j (L0.stateSlot j)
      (Fin.append (L0.param V) (planeCoordinates z)) with hΥdef
    set xl := XP V eL z₀ with hxl
    set Bv := rdB L0 N.profiles.count N.factor.ordinaryCount xl with hBv
    set Cv := rdC L0 N.profiles.count N.factor.ordinaryCount xl with hCv
    set Ov := rdO L0 N.profiles.count N.factor.ordinaryCount xl with hOv
    set lL := lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i xl with hlL
    set vL := lvL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i xl with hvL
    set zin := G.opF.value (G.argsF L0 i xl) with hzin
    set F : ℝ × ℝ → ℝ := fun v => Real.log v.2 - vL +
      G.opB.value (G.trimRaw Bv Cv Ov (Real.log v.1) (Real.log v.2) G.cB) -
      G.M.solution (G.kargRaw Bv Cv Ov lL vL (Real.log v.1) zin) 1 with hF
    have hconst : ∀ z : Plane,
        rdB L0 N.profiles.count N.factor.ordinaryCount (XP V eL z) = Bv ∧
        rdC L0 N.profiles.count N.factor.ordinaryCount (XP V eL z) = Cv ∧
        rdO L0 N.profiles.count N.factor.ordinaryCount (XP V eL z) = Ov ∧
        lgL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i (XP V eL z) = lL ∧
        lvL L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i (XP V eL z) = vL ∧
        rdClockR L0 N.profiles.count N.factor.ordinaryCount j (XP V eL z) = Θ z ∧
        rdStateR L0 N.profiles.count N.factor.ordinaryCount j (XP V eL z) = Υ z := by
      intro z
      refine ⟨by simp [hBv, hxl], by simp [hCv, hxl], by simp [hOv, hxl], ?_, ?_, ?_, ?_⟩
      · simp only [hlL, lgL, rdClockL, tgBI, hxl, chL_ann]
      · simp only [hvL, lvL, rdStateL, tgBI, hxl, chL_ann]
      · simp only [rdClockR, tgBJ, chR_ann, hΘdef]; rfl
      · simp only [rdStateR, tgBJ, chR_ann, hΥdef]; rfl
    have hfun : (fun z => (annLongLetter L0 i j N G hσ hthr lib).presentation.physicalMismatch
        (Fin.append ((annLongLetter L0 i j N G hσ hthr lib).parameter V) (endpointPair eL z))) =
        fun z => F (Θ z, Υ z) := by
      funext z
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hconst z
      show G.longMismatch L0 i j (XP V eL z) = _
      have hzF : G.argsF L0 i (XP V eL z) = G.argsF L0 i xl := by
        simp only [argsF, h1, h2, h3, h4, h5]
        rfl
      simp only [longMismatch, longOutput, argsB, kargs, lvR, lgR, hF, h1, h2, h3, h4, h5, h6, h7,
        hzF, LayerRoom.kernel_transfer]
      ring
    have hTR : 0 < Θ z₀ := by
      have := hb.1.1.2.2.2.1
      rw [(hconst z₀).2.2.2.2.2.1] at this
      exact this
    have hUR : 0 < Υ z₀ := by
      have := hb.1.1.2.2.2.2
      rw [(hconst z₀).2.2.2.2.2.2] at this
      exact this
    have hargsB_eq : G.argsB L0 j xl =
        G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Real.log (Υ z₀)) G.cB := by
      simp only [argsB, lgR, lvR]
      rw [(hconst z₀).2.2.2.2.2.1, (hconst z₀).2.2.2.2.2.2]
    have hkargs_eq : G.kargs L0 i j xl = G.kargRaw Bv Cv Ov lL vL (Real.log (Θ z₀)) zin := by
      simp only [kargs, lgR]
      rw [(hconst z₀).2.2.2.2.2.1]
    -- analyticity of `F`
    have hlog1 : AnalyticAt ℝ (fun v : ℝ × ℝ => Real.log v.1) (Θ z₀, Υ z₀) :=
      AnalyticAt.comp (g := Real.log) (f := fun v : ℝ × ℝ => v.1) (analyticAt_log hTR) analyticAt_fst
    have hlog2 : AnalyticAt ℝ (fun v : ℝ × ℝ => Real.log v.2) (Θ z₀, Υ z₀) :=
      AnalyticAt.comp (g := Real.log) (f := fun v : ℝ × ℝ => v.2) (analyticAt_log hUR) analyticAt_snd
    have hpair : AnalyticAt ℝ (fun v : ℝ × ℝ => G.trimRaw Bv Cv Ov (Real.log v.1) (Real.log v.2) G.cB)
        (Θ z₀, Υ z₀) :=
      G.trimRaw_analytic G.cB analyticAt_const (fun _ => analyticAt_const)
        (fun _ => analyticAt_const) hlog1 hlog2
    have hkpair : AnalyticAt ℝ (fun v : ℝ × ℝ => G.kargRaw Bv Cv Ov lL vL (Real.log v.1) zin)
        (Θ z₀, Υ z₀) :=
      G.kargRaw_analytic analyticAt_const (fun _ => analyticAt_const) (fun _ => analyticAt_const)
        analyticAt_const analyticAt_const hlog1 analyticAt_const
    have hballB : G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Real.log (Υ z₀)) G.cB ∈
        ball G.opB.center G.opB.radius := by
      rw [← hargsB_eq]; exact hb.1.2.2
    have hdomK : G.kargRaw Bv Cv Ov lL vL (Real.log (Θ z₀)) zin ∈ G.M.domain := by
      rw [← hkargs_eq]; exact hb.2
    have hFan : AnalyticAt ℝ F (Θ z₀, Υ z₀) := by
      have h1 : AnalyticAt ℝ (G.opB.value ∘ (fun v : ℝ × ℝ =>
          G.trimRaw Bv Cv Ov (Real.log v.1) (Real.log v.2) G.cB)) (Θ z₀, Υ z₀) :=
        AnalyticAt.comp_of_eq (G.opB.analytic _
          (ball_subset_ball (by linarith [G.opB.radius_positive]) hballB)) hpair rfl
      have h2 : AnalyticAt ℝ ((fun x => G.M.solution x 1) ∘ (fun v : ℝ × ℝ =>
          G.kargRaw Bv Cv Ov lL vL (Real.log v.1) zin)) (Θ z₀, Υ z₀) :=
        AnalyticAt.comp_of_eq (G.M.transfer_analytic _ hdomK) hkpair rfl
      exact ((hlog2.sub analyticAt_const).add h1).sub h2
    -- the state slice of `F` is the backward trim map
    set K₀ := G.M.solution (G.kargRaw Bv Cv Ov lL vL (Real.log (Θ z₀)) zin) 1 with hK₀
    have hev : (fun u => F (Θ z₀, u)) =ᶠ[𝓝 (Υ z₀)]
        fun u => S.trimMap n Bv Cv Ov (Real.log (Θ z₀)) G.cB (Real.log u) - vL - K₀ := by
      have hc : ContinuousAt (fun u : ℝ => G.trimRaw Bv Cv Ov (Real.log (Θ z₀)) (Real.log u) G.cB)
          (Υ z₀) :=
        (G.trimRaw_analytic (B := fun _ => Bv) (χ := fun _ => Cv) (O := fun _ => Ov)
          (l := fun _ => Real.log (Θ z₀)) (v := fun u : ℝ => Real.log u) G.cB analyticAt_const
          (fun _ => analyticAt_const) (fun _ => analyticAt_const) analyticAt_const
          (analyticAt_log hUR)).continuousAt
      filter_upwards [hc.preimage_mem_nhds (isOpen_ball.mem_nhds hballB)] with u hu
      have hv := (hopB _ hu).2
      simp only [hF, StepData.trimMap]
      rw [hv]
      simp only [trimRaw_eq N G hW, hK₀]
      ring
    have hseq : ∀ m ≤ n, S.seq (StepData.startStep n
        (S.trimPar Bv Cv Ov (Real.log (Θ z₀)) (Real.log (Υ z₀)) G.cB)) m ∈ S.params := by
      obtain ⟨t₁, t₂, -, ht₂, -, -, -, -, -, -, -, hsq⟩ :=
        long_split L0 i j hc G hW hσ hΔ hn hopF hopB V hV curve start finish h.ordered
          (fun t _ => h.solution t) h.admissible hb
      intro m hm
      obtain ⟨t, ht, heq⟩ := hsq m hm
      rw [← trimRaw_eq N G hW, ← hargsB_eq, heq]
      have ht' : t ∈ Icc start finish := ⟨le_trans ht₂.1 ht.1, ht.2⟩
      refine pointStep_params_of_abs N V ?_ (curve t) (hpts t ht')
      rcases sigma_cases hσ with h1 | h1
      · right; rw [h1]; ring
      · left; rw [h1]; ring
    obtain ⟨dT0, hdT0, hdT0ne⟩ := S.trimMap_hasDerivAt_ne hn Bv Cv Ov (Real.log (Θ z₀))
      (Real.log (Υ z₀)) (Real.exp_pos _) hseq
    have hline' : HasDerivAt (fun u => F (Θ z₀, u)) (dT0 * (Υ z₀)⁻¹) (Υ z₀) := by
      have h1 : HasDerivAt (fun u => S.trimMap n Bv Cv Ov (Real.log (Θ z₀)) G.cB (Real.log u))
          (dT0 * (Υ z₀)⁻¹) (Υ z₀) := hdT0.comp (Υ z₀) (Real.hasDerivAt_log hUR.ne')
      exact ((h1.sub_const vL).sub_const K₀).congr_of_eventuallyEq hev
    have hDF := hFan.differentiableAt.hasFDerivAt
    set DF := fderiv ℝ F (Θ z₀, Υ z₀) with hDFdef
    have hline : HasDerivAt (fun u => F (Θ z₀, u)) (DF ((0 : ℝ), (1 : ℝ))) (Υ z₀) := by
      have hl : HasDerivAt (fun u : ℝ => (Θ z₀, u)) ((0 : ℝ), (1 : ℝ)) (Υ z₀) :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact hDF.comp_hasDerivAt (Υ z₀) hl
    have hDF01 : DF ((0 : ℝ), (1 : ℝ)) = dT0 * (Υ z₀)⁻¹ := hline.unique hline'
    have hcomp : HasFDerivAt (fun z => F (Θ z, Υ z)) (DF.comp (dΘ.prod dΥ)) z₀ :=
      HasFDerivAt.comp (g := F) (f := fun z => (Θ z, Υ z)) z₀ hDF (hΘ.prodMk hΥ)
    rw [hfun, hcomp.fderiv]
    intro h0
    have hval := congrArg (fun Lm : Plane →L[ℝ] ℝ => Lm w) h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hw0,
      zero_apply] at hval
    have hsm : ((0 : ℝ), dΥ w) = dΥ w • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hsm, map_smul, hDF01, smul_eq_mul] at hval
    exact mul_ne_zero hwne (mul_ne_zero hdT0ne (inv_ne_zero hUR.ne')) hval

end LongLetterData

#print axioms LongLetterData.long_terminal_subarc

end Hilbert16.PowerAnnuli
