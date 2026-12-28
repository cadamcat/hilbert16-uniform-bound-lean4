import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.LargePresentation
import Hilbert16.PowerAnnuli.Large.LargeSystem
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortPresentation
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.ShortLetter
/-!
# Large-weight annular letters and the actual subarcs they represent

At actual endpoints the letter arguments of a large-weight letter are the
large-weight argument of the subarc. Along every actual path with admitted
ends the operation, the product-step-chain transfer, maps it to the actual
state ratio, so the mismatch vanishes; the mismatch depends on the proposed
right endpoint through the right state (linearly, with the nonzero factor
`u_L^{-1}`) and the right clock, so it is regular in the chart direction
fixing the clock.
Source: 10-terminal.tex:519-530, 764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)

section Readings

variable (N : AnnulusData P ε) (V : PolynomialVectorField)

local notation "XP" eL:max eR:max => Fin.append (annLetterParam L0 N V) (endpointPair eL eR)

/-- At actual endpoints the letter arguments are the large-weight argument. -/
theorem lgArgs_actual (hV : V.DegreeLE d) (i j : Fin L0.count) (eL eR : Plane)
    (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base)
    (hdR : Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base) :
    lgArgs L0 i j N.profiles.clockPower N.profiles.statePower (XP eL eR) =
      largeArg N V eL eR := by
  have hT : 0 < clockAt P V eL := P.positive_clock _ hL
  have hU : 0 < stateAt P V eL := N.positive_state _ hL
  simp only [lgArgs, lgArgsRaw, rdB_ann, rdC_ann, rdO_ann]
  rw [rdClockL_ann L0 N V hV i eL eR hL hdL, rdStateL_ann L0 N V hV i eL eR hL hdL,
    rdClockR_ann L0 N V hV j eL eR hR hdR]
  unfold largeArg profAt
  congr 1
  rw [show ((-1 : ℚ) : ℝ) = -1 by norm_num, Real.rpow_eq_pow, Real.rpow_neg_one,
    div_eq_mul_inv]

end Readings

variable (i j : Fin L0.count)

/-- A large-weight annular letter. -/
def annLargeLetter (N : AnnulusData P ε)
    (op : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount)) :
    TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := 0
  parameter := annLetterParam L0 N
  presentation := lgPresentation L0 i j N.profiles.clockPower N.profiles.statePower op
  certificate := .ordinary zeroExtension
  expressionSystem := lgSystem L0 i j N.profiles.clockPower N.profiles.statePower op

variable (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 1) {n : ℕ} (hn : 0 < n)
  (op : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount))
  (hop : op.value = (stepDataOf N).popValue n)
  (hball : ball op.center op.radius ⊆ (stepDataOf N).popDom n)

include hc hm hn hop hball in
/-- The short annular mismatch vanishes along actual paths with admitted ends. -/
theorem lg_mismatch_path (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β)) ∈
      lgBase L0 i j N.profiles.clockPower N.profiles.statePower op) :
    lgMismatch L0 i j N.profiles.clockPower N.profiles.statePower op
      (Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β))) = 0 := by
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hch := (chartSet_ann_iff L0 N V i j (γ α) (γ β)).mp hb.1.1
  have hargs := lgArgs_actual L0 N V hV i j (γ α) (γ β) (hreg α hα) (hreg β hβ) hch.1 hch.2
  have hmem : largeArg N V (γ α) (γ β) ∈ (stepDataOf N).popDom n := by
    apply hball
    have h2 : lgArgs L0 i j N.profiles.clockPower N.profiles.statePower
        (Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β))) ∈
        ball op.center op.radius := hb.2
    rw [hargs] at h2
    exact h2
  have hTL : 0 < clockAt P V (γ α) := P.positive_clock _ (hreg α hα)
  have hTR : 0 < clockAt P V (γ β) := P.positive_clock _ (hreg β hβ)
  have hstart := pstartStep_largeArg N hm V (γ α) (γ β) hTL hTR n
  have hdom : pointPStep N V ((Real.log (clockAt P V (γ β)) - Real.log (clockAt P V (γ α))) / n)
      (γ α) ∈ (stepDataOf N).pchainDom n := by
    rw [← hstart]; exact hmem.2
  have htot := path_ptotal N hc V hV γ α β hαβ hγ hreg n hn hdom
  unfold lgMismatch
  rw [hargs, hop, rdStateR_ann L0 N V hV j _ _ (hreg β hβ) hch.2,
    rdStateL_ann L0 N V hV i _ _ (hreg α hα) hch.1]
  unfold StepData.popValue
  rw [hstart, htot, div_eq_mul_inv, sub_self]

include hc hm hn hop hball in
/-- An actual subarc with admitted ends is represented by the short annular
letter. -/
theorem lg_terminal_subarc (V : PolynomialVectorField) (curve : ℝ → Plane)
    (start finish : ℝ) (h : ScalarSubarc P V curve start finish)
    (hb : Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      lgBase L0 i j N.profiles.clockPower N.profiles.statePower op) :
    Nonempty (TerminalSubarc (annLargeLetter L0 i j N op) V curve start finish) := by
  have hV := h.degree
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg hb'
    exact lg_mismatch_path L0 i j N hc hm hn op hop hball V hV γ α β hαβ hγ hreg hb'
  · set eL := curve start with heL
    set z₀ := curve finish with hz₀
    have hfin : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region :=
      h.admissible finish (right_mem_Icc.mpr h.ordered.le)
    have hch := (chartSet_ann_iff L0 N V i j eL z₀).mp hb.1.1
    obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ :=
      literal_chart_regular L0 V hV j z₀ hfin hch.2
    set Θ : Plane → ℝ := fun z => L0.slot j (L0.clockSlot j)
      (Fin.append (L0.param V) (planeCoordinates z)) with hΘdef
    set Υ : Plane → ℝ := fun z => L0.slot j (L0.stateSlot j)
      (Fin.append (L0.param V) (planeCoordinates z)) with hΥdef
    set xl := Fin.append (annLetterParam L0 N V) (endpointPair eL z₀) with hxl
    set uLi := (rdStateL L0 N.profiles.count N.factor.ordinaryCount i xl)⁻¹ with huLi
    set g : ℝ → ℝ := fun t => op.value (lgArgsRaw N.profiles.clockPower
      N.profiles.statePower (rdB L0 _ _ xl) (rdC L0 _ _ xl) (rdO L0 _ _ xl)
      (rdClockL L0 _ _ i xl) (rdStateL L0 _ _ i xl) t) with hg
    have hconstL : ∀ z : Plane,
        rdClockL L0 N.profiles.count N.factor.ordinaryCount i
          (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = rdClockL L0 _ _ i xl ∧
        rdStateL L0 N.profiles.count N.factor.ordinaryCount i
          (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = rdStateL L0 _ _ i xl := by
      intro z
      constructor <;> simp only [rdClockL, rdStateL, tgBI, hxl, chL_ann]
    have hR : ∀ z : Plane,
        rdClockR L0 N.profiles.count N.factor.ordinaryCount j
          (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = Θ z ∧
        rdStateR L0 N.profiles.count N.factor.ordinaryCount j
          (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = Υ z := by
      intro z
      constructor <;> simp only [rdClockR, rdStateR, tgBJ, chR_ann, hΘdef, hΥdef] <;> rfl
    have hfun : (fun z => (annLargeLetter L0 i j N op).presentation.physicalMismatch
        (Fin.append ((annLargeLetter L0 i j N op).parameter V) (endpointPair eL z))) =
        fun z => Υ z * uLi - g (Θ z) := by
      funext z
      show lgMismatch L0 i j N.profiles.clockPower N.profiles.statePower op
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = _
      simp only [lgMismatch, lgArgs]
      rw [(hR z).1, (hR z).2, (hconstL z).1, (hconstL z).2]
      have e1 : rdB L0 N.profiles.count N.factor.ordinaryCount
          (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = rdB L0 _ _ xl := by
        simp [hxl]
      have e2 : rdC L0 N.profiles.count N.factor.ordinaryCount
          (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = rdC L0 _ _ xl := by
        simp [hxl]
      have e3 : rdO L0 N.profiles.count N.factor.ordinaryCount
          (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = rdO L0 _ _ xl := by
        simp [hxl]
      rw [e1, e2, e3]
    have hτR : 0 < Θ z₀ := by
      have := hb.1.2.2.2
      rw [(hR z₀).1] at this
      exact this
    have huL : uLi ≠ 0 := inv_ne_zero hb.1.2.2.1.ne'
    have hg_d : DifferentiableAt ℝ g (Θ z₀) := by
      have hball2 : lgArgs L0 i j N.profiles.clockPower N.profiles.statePower xl ∈
          ball op.center (2 * op.radius) :=
        ball_subset_ball (by linarith [op.radius_positive]) hb.2
      have hargs_eq : lgArgs L0 i j N.profiles.clockPower N.profiles.statePower xl =
          lgArgsRaw N.profiles.clockPower N.profiles.statePower (rdB L0 _ _ xl)
            (rdC L0 _ _ xl) (rdO L0 _ _ xl) (rdClockL L0 _ _ i xl) (rdStateL L0 _ _ i xl)
            (Θ z₀) := by
        simp only [lgArgs]
        rw [(hR z₀).1]
      rw [hargs_eq] at hball2
      have han := lgArgsRaw_analytic (X := ℝ) N.profiles.clockPower
        N.profiles.statePower (B := fun _ => rdB L0 _ _ xl) (Cf := fun _ => rdC L0 _ _ xl)
        (O := fun _ => rdO L0 _ _ xl) (τL := fun _ => rdClockL L0 _ _ i xl)
        (uL := fun _ => rdStateL L0 _ _ i xl) (τR := fun t => t) (x := Θ z₀) analyticAt_const
        (fun _ => analyticAt_const) (fun _ => analyticAt_const) analyticAt_const analyticAt_const
        analyticAt_id hb.1.2.1 hb.1.2.2.1
      exact (AnalyticAt.comp (g := op.value) (op.analytic _ hball2) han).differentiableAt
    have hd : HasFDerivAt (fun z => Υ z * uLi - g (Θ z)) (uLi • dΥ - deriv g (Θ z₀) • dΘ) z₀ := by
      have h1 : HasFDerivAt (fun z => Υ z * uLi) (uLi • dΥ) z₀ := hΥ.mul_const uLi
      exact h1.sub (hg_d.hasDerivAt.comp_hasFDerivAt z₀ hΘ)
    rw [hfun, hd.fderiv]
    intro h0
    have hval := congrArg (fun Lm : Plane →L[ℝ] ℝ => Lm w) h0
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hw0, smul_zero,
      sub_zero, ContinuousLinearMap.zero_apply, smul_eq_mul, mul_zero] at hval
    exact hwne ((mul_eq_zero.mp hval).resolve_left huL)

end Hilbert16.PowerAnnuli
