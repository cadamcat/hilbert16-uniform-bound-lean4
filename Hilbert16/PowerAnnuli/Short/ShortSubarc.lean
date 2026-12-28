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
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.ShortPresentation
import Hilbert16.PowerAnnuli.Short.ShortRealized
import Hilbert16.PowerAnnuli.Short.ShortSystem
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortLetter
/-!
# Short annular letters and the actual subarcs they represent

The letter parameter of a field is the literal chart parameter followed by the
amplitude, the profile coefficients and the ordinary block of the annulus
data. At actual endpoints the letter arguments are the short-passage argument
of the subarc. Along every actual path with admitted ends the operation, the
step-chain transfer, maps it to the actual state ratio, so the mismatch
vanishes; the mismatch depends on the proposed right endpoint through the
right state (linearly, with the nonzero factor `u_L^{-1}`) and the right clock,
so it is regular in the chart direction fixing the clock.
Source: 10-terminal.tex:160-194, 764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)

/-- The letter parameter of a field for annulus data. -/
def annLetterParam (N : AnnulusData P ε) (V : PolynomialVectorField) :
    Space (lpDim L0 N.profiles.count N.factor.ordinaryCount) :=
  Fin.append (L0.param V) (fieldBlock (N.amplitude (A.parameter V))
    (fun j => N.profiles.coefficient j (A.parameter V)) (N.factor.ordinary (A.parameter V)))

section Readings

variable (N : AnnulusData P ε) (V : PolynomialVectorField)

@[simp] theorem annLetterParam_ι (s : Fin L0.paramCount) :
    annLetterParam L0 N V (lpι L0 N.profiles.count N.factor.ordinaryCount s) = L0.param V s := by
  simp [annLetterParam, lpι]

theorem tgParam_ann :
    (fun s => annLetterParam L0 N V (lpι L0 N.profiles.count N.factor.ordinaryCount s)) =
      L0.param V := by
  funext s; simp

theorem chL_ann (eL eR : Plane) :
    tgChL L0 (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append (annLetterParam L0 N V) (endpointPair eL eR)) =
      Fin.append (L0.param V) (planeCoordinates eL) := by
  rw [tgChL_append, tgParam_ann, leftPlaneL_apply]
  rfl

theorem chR_ann (eL eR : Plane) :
    tgChR L0 (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append (annLetterParam L0 N V) (endpointPair eL eR)) =
      Fin.append (L0.param V) (planeCoordinates eR) := by
  rw [tgChR_append, tgParam_ann, rightPlaneL_apply]
  rfl

local notation "XP" eL:max eR:max => Fin.append (annLetterParam L0 N V) (endpointPair eL eR)

@[simp] theorem rdB_ann (eL eR : Plane) :
    rdB L0 N.profiles.count N.factor.ordinaryCount (XP eL eR) = N.amplitude (A.parameter V) := by
  simp only [rdB, annLetterParam, lpIdxB, fieldBlock, Fin.append_left, Fin.append_right]
@[simp] theorem rdC_ann (eL eR : Plane) :
    rdC L0 N.profiles.count N.factor.ordinaryCount (XP eL eR) =
      fun j => N.profiles.coefficient j (A.parameter V) := by
  funext j
  simp only [rdC, annLetterParam, lpIdxC, fieldBlock, Fin.append_left, Fin.append_right]
@[simp] theorem rdO_ann (eL eR : Plane) :
    rdO L0 N.profiles.count N.factor.ordinaryCount (XP eL eR) = N.factor.ordinary (A.parameter V) := by
  funext l
  simp only [rdO, annLetterParam, lpIdxO, fieldBlock, Fin.append_left, Fin.append_right]

theorem chartSet_ann_iff (i j : Fin L0.count) (eL eR : Plane) :
    XP eL eR ∈ chartSet L0 N.profiles.count N.factor.ordinaryCount i j ↔
      Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base ∧
      Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base := by
  simp only [chartSet, mem_setOf_eq, chL_ann, chR_ann]

theorem rdClockL_ann (hV : V.DegreeLE d) (i : Fin L0.count) (eL eR : Plane)
    (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base) :
    rdClockL L0 N.profiles.count N.factor.ordinaryCount i (XP eL eR) = clockAt P V eL := by
  show (L0.chart i).graph.branch (tgChL L0 _ (XP eL eR)) (L0.clockSlot i) = _
  rw [chL_ann]
  exact L0.slot_clock V hV i eL hL hdL

theorem rdStateL_ann (hV : V.DegreeLE d) (i : Fin L0.count) (eL eR : Plane)
    (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base) :
    rdStateL L0 N.profiles.count N.factor.ordinaryCount i (XP eL eR) = stateAt P V eL := by
  show (L0.chart i).graph.branch (tgChL L0 _ (XP eL eR)) (L0.stateSlot i) = _
  rw [chL_ann]
  exact L0.slot_state V hV i eL hL hdL

theorem rdClockR_ann (hV : V.DegreeLE d) (j : Fin L0.count) (eL eR : Plane)
    (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hdR : Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base) :
    rdClockR L0 N.profiles.count N.factor.ordinaryCount j (XP eL eR) = clockAt P V eR := by
  show (L0.chart j).graph.branch (tgChR L0 _ (XP eL eR)) (L0.clockSlot j) = _
  rw [chR_ann]
  exact L0.slot_clock V hV j eR hR hdR

theorem rdStateR_ann (hV : V.DegreeLE d) (j : Fin L0.count) (eL eR : Plane)
    (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hdR : Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base) :
    rdStateR L0 N.profiles.count N.factor.ordinaryCount j (XP eL eR) = stateAt P V eR := by
  show (L0.chart j).graph.branch (tgChR L0 _ (XP eL eR)) (L0.stateSlot j) = _
  rw [chR_ann]
  exact L0.slot_state V hV j eR hR hdR

/-- At actual endpoints the letter arguments are the short-passage argument. -/
theorem annArgs_actual (hV : V.DegreeLE d) (i j : Fin L0.count) (eL eR : Plane)
    (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base)
    (hdR : Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base) :
    annArgs L0 i j N.statePower N.profiles.clockPower N.profiles.statePower (XP eL eR) =
      shortArg N V eL eR := by
  have hT : 0 < clockAt P V eL := P.positive_clock _ hL
  have hU : 0 < stateAt P V eL := N.positive_state _ hL
  simp only [annArgs, annArgsRaw, rdB_ann, rdC_ann, rdO_ann]
  rw [rdClockL_ann L0 N V hV i eL eR hL hdL, rdStateL_ann L0 N V hV i eL eR hL hdL,
    rdClockR_ann L0 N V hV j eL eR hR hdR]
  unfold shortArg coefAt profAt
  congr 1
  · congr 1
    rw [show (((N.statePower : ℚ) - 1 : ℚ) : ℝ) = ((N.statePower - 1 : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_eq_pow, Real.rpow_intCast]
  · rw [show ((-1 : ℚ) : ℝ) = -1 by norm_num, Real.rpow_eq_pow, Real.rpow_neg_one,
      div_eq_mul_inv]

end Readings

variable (i j : Fin L0.count)

/-- A short annular letter. -/
def annShortLetter (N : AnnulusData P ε)
    (op : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount)) :
    TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := 0
  parameter := annLetterParam L0 N
  presentation := annPresentation L0 i j N.statePower N.profiles.clockPower
    N.profiles.statePower op
  certificate := .ordinary zeroExtension
  expressionSystem := annSystem L0 i j N.statePower N.profiles.clockPower
    N.profiles.statePower op

variable (N : AnnulusData P ε) (hc : N.clockPower = 1) {n : ℕ} (hn : 0 < n)
  (op : BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount))
  (hop : op.value = (stepDataOf N).opValue n)
  (hball : ball op.center op.radius ⊆ (stepDataOf N).opDom n)

include hc hn hop hball in
/-- The short annular mismatch vanishes along actual paths with admitted ends. -/
theorem ann_mismatch_path (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) (α β : ℝ) (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β)) ∈
      annBase L0 i j N.statePower N.profiles.clockPower N.profiles.statePower op) :
    annMismatch L0 i j N.statePower N.profiles.clockPower N.profiles.statePower op
      (Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β))) = 0 := by
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hch := (chartSet_ann_iff L0 N V i j (γ α) (γ β)).mp hb.1.1
  have hargs := annArgs_actual L0 N V hV i j (γ α) (γ β) (hreg α hα) (hreg β hβ) hch.1 hch.2
  have hmem : shortArg N V (γ α) (γ β) ∈ (stepDataOf N).opDom n := by
    apply hball
    have h2 : annArgs L0 i j N.statePower N.profiles.clockPower N.profiles.statePower
        (Fin.append (annLetterParam L0 N V) (endpointPair (γ α) (γ β))) ∈
        ball op.center op.radius := hb.2
    rw [hargs] at h2
    exact h2
  have hTL : 0 < clockAt P V (γ α) := P.positive_clock _ (hreg α hα)
  have hTR : 0 < clockAt P V (γ β) := P.positive_clock _ (hreg β hβ)
  have hstart : StepData.startStep n (shortArg N V (γ α) (γ β)) =
      pointStep N V ((Real.log (clockAt P V (γ β)) - Real.log (clockAt P V (γ α))) / n) (γ α) := by
    simp only [StepData.startStep, shortArg, pointStep, cpInc_clockPar, cpRatio_clockPar,
      cpStart_clockPar, cpOrd_clockPar]
    rw [Real.log_div hTR.ne' hTL.ne']
  have hdom : pointStep N V ((Real.log (clockAt P V (γ β)) - Real.log (clockAt P V (γ α))) / n)
      (γ α) ∈ (stepDataOf N).chainDom n := by
    rw [← hstart]; exact hmem.2
  have htot := path_total N hc V hV γ α β hαβ hγ hreg n hn hdom
  unfold annMismatch
  rw [hargs, hop, rdStateR_ann L0 N V hV j _ _ (hreg β hβ) hch.2,
    rdStateL_ann L0 N V hV i _ _ (hreg α hα) hch.1]
  unfold StepData.opValue
  rw [hstart, htot, div_eq_mul_inv, sub_self]

include hc hn hop hball in
/-- An actual subarc with admitted ends is represented by the short annular
letter. -/
theorem ann_short_terminal_subarc (V : PolynomialVectorField) (curve : ℝ → Plane)
    (start finish : ℝ) (h : ScalarSubarc P V curve start finish)
    (hb : Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      annBase L0 i j N.statePower N.profiles.clockPower N.profiles.statePower op) :
    Nonempty (TerminalSubarc (annShortLetter L0 i j N op) V curve start finish) := by
  have hV := h.degree
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg hb'
    exact ann_mismatch_path L0 i j N hc hn op hop hball V hV γ α β hαβ hγ hreg hb'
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
    set g : ℝ → ℝ := fun t => op.value (annArgsRaw N.statePower N.profiles.clockPower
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
    have hfun : (fun z => (annShortLetter L0 i j N op).presentation.physicalMismatch
        (Fin.append ((annShortLetter L0 i j N op).parameter V) (endpointPair eL z))) =
        fun z => Υ z * uLi - g (Θ z) := by
      funext z
      show annMismatch L0 i j N.statePower N.profiles.clockPower N.profiles.statePower op
        (Fin.append (annLetterParam L0 N V) (endpointPair eL z)) = _
      simp only [annMismatch, annArgs]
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
      have hball2 : annArgs L0 i j N.statePower N.profiles.clockPower N.profiles.statePower xl ∈
          ball op.center (2 * op.radius) :=
        ball_subset_ball (by linarith [op.radius_positive]) hb.2
      have hargs_eq : annArgs L0 i j N.statePower N.profiles.clockPower N.profiles.statePower xl =
          annArgsRaw N.statePower N.profiles.clockPower N.profiles.statePower (rdB L0 _ _ xl)
            (rdC L0 _ _ xl) (rdO L0 _ _ xl) (rdClockL L0 _ _ i xl) (rdStateL L0 _ _ i xl)
            (Θ z₀) := by
        simp only [annArgs]
        rw [(hR z₀).1]
      rw [hargs_eq] at hball2
      have han := annArgsRaw_analytic (X := ℝ) N.statePower N.profiles.clockPower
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
