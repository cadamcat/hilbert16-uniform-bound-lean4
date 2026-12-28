import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ExplicitGraph
import Hilbert16.BoxKernels.LocalScaleFreeLetter
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.OrdinaryLiteral
import Hilbert16.BoxKernels.PowerLetterGraph
import Hilbert16.BoxKernels.PowerOrdinary
import Hilbert16.Challenge
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalModels.LiteralArithmetic
/-!
# Equal-end clock-power terminal letter

The parameter block is the profile coefficients and the amplitude. The four
endpoint coordinates carry the two clocks and the two chart states. On
positive clocks the argument branch is the equal-end packing, and the letter
graph records that packing by exponential ties `exp u = t` rather than by a
logarithm. The presentation kernel is an ordinary equal-end kernel on a ball,
read on the concentric half-radius ball.
Source: 10-terminal.tex:180–195; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalModels.Literal
open Hilbert16.MatchingSystems
open Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- Field-only coefficient and amplitude count. -/
abbrev powerParameterCount (r : ℕ) := r + 1

/-- Argument slots together with the output coordinate. -/
abbrev powerAux (r : ℕ) := (r + 4) + 1

/-- Parameter, endpoint, and auxiliary coordinates of one letter. -/
abbrev powerSystemDim (r : ℕ) := powerParameterCount r + (4 + powerAux r)

/-- Coefficient coordinate in the chart block. -/
def powerChartCoeff {r : ℕ} (j : Fin r) : Fin (powerLetterDim r) :=
  Fin.castAdd 4 j.castSucc

/-- Amplitude coordinate in the chart block. -/
def powerChartAmplitude {r : ℕ} : Fin (powerLetterDim r) :=
  Fin.castAdd 4 (Fin.last r)

/-- Endpoint coordinate in the chart block. -/
def powerChartEndpoint {r : ℕ} (i : Fin 4) : Fin (powerLetterDim r) :=
  Fin.natAdd (r + 1) i

@[simp] theorem powerLetterCoeff_chart (x : Space (powerLetterDim r)) (j : Fin r) :
    powerLetterCoeff x j = x (powerChartCoeff j) := rfl

@[simp] theorem powerLetterAmplitude_chart (x : Space (powerLetterDim r)) :
    powerLetterAmplitude x = x powerChartAmplitude := rfl

@[simp] theorem powerLetterEndpoint_chart (x : Space (powerLetterDim r)) (i : Fin 4) :
    powerLetterEndpoint x i = x (powerChartEndpoint i) := rfl

/-- Chart coordinate read by an auxiliary index. -/
def powerSource {r : ℕ} : Fin (powerAux r) → Fin (powerLetterDim r) :=
  Fin.lastCases (powerChartEndpoint (3 : Fin 4))
    (Fin.lastCases (powerChartEndpoint (1 : Fin 4))
      (Fin.lastCases (powerChartEndpoint (2 : Fin 4))
        (Fin.lastCases (powerChartEndpoint (0 : Fin 4))
          (Fin.lastCases powerChartAmplitude (fun u : Fin r => powerChartCoeff u)))))

/-- The two logarithmic slots are the start and finish clocks. -/
def powerExpSlot {r : ℕ} : Fin (powerAux r) → Bool :=
  Fin.lastCases false
    (Fin.lastCases false
      (Fin.lastCases true
        (Fin.lastCases true
          (Fin.lastCases false (fun _ : Fin r => false)))))

/-- Case split on the six blocks of an equal-end auxiliary coordinate. -/
theorem powerAux_cases {r : ℕ} {C : Fin (powerAux r) → Prop}
    (houtput : C (Fin.last (r + 4)))
    (hstate : C ((Fin.last (r + 3)).castSucc))
    (hfinish : C (((Fin.last (r + 2)).castSucc).castSucc))
    (hstart : C ((((Fin.last (r + 1)).castSucc).castSucc).castSucc))
    (hamplitude : C (((((Fin.last r : Fin (r + 1)).castSucc).castSucc).castSucc).castSucc))
    (hcoeff : ∀ u : Fin r,
      C ((((((u.castSucc).castSucc).castSucc).castSucc).castSucc)))
    (i : Fin (powerAux r)) : C i := by
  refine Fin.lastCases ?_ ?_ i
  · exact houtput
  · intro i4
    refine Fin.lastCases ?_ ?_ i4
    · exact hstate
    · intro i3
      refine Fin.lastCases ?_ ?_ i3
      · exact hfinish
      · intro i2
        refine Fin.lastCases ?_ ?_ i2
        · exact hstart
        · intro i1
          refine Fin.lastCases ?_ ?_ i1
          · exact hamplitude
          · intro u
            exact hcoeff u

/-- Difference of an auxiliary coordinate and a chart coordinate. -/
def powerDiffAt {r : ℕ} (z : Space (powerLetterDim r + powerAux r))
    (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) : ℝ :=
  z (Fin.natAdd (powerLetterDim r) slot) - z (Fin.castAdd (powerAux r) source)

/-- Exponential tie of an auxiliary coordinate to a chart coordinate. -/
def powerExpAt {r : ℕ} (z : Space (powerLetterDim r + powerAux r))
    (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) : ℝ :=
  Real.exp (z (Fin.natAdd (powerLetterDim r) slot)) - z (Fin.castAdd (powerAux r) source)

@[simp] theorem powerDiffAt_append (x : Space (powerLetterDim r)) (y : Space (powerAux r))
    (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) :
    powerDiffAt (Fin.append x y) slot source = y slot - x source := by
  unfold powerDiffAt
  rw [Fin.append_right, Fin.append_left]

@[simp] theorem powerExpAt_append (x : Space (powerLetterDim r)) (y : Space (powerAux r))
    (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) :
    powerExpAt (Fin.append x y) slot source = Real.exp (y slot) - x source := by
  unfold powerExpAt
  rw [Fin.append_right, Fin.append_left]

/-- Exponential ties on the two clocks, and coordinate differences elsewhere. -/
def powerEqualEndEquation {r : ℕ} (z : Space (powerLetterDim r + powerAux r)) :
    Space (powerAux r) :=
  fun i =>
    bif powerExpSlot i then powerExpAt z i (powerSource i) else powerDiffAt z i (powerSource i)

/-- Packed kernel argument together with the finish chart state. -/
def powerSnocBranch {r : ℕ} (x : Space (powerLetterDim r)) : Space (powerAux r) :=
  Fin.snoc (powerKernelArgument x) (powerLetterEndpoint x 3)

/-- Value cut out by the exponential letter equation. -/
def powerBranchValue {r : ℕ} (x : Space (powerLetterDim r)) : Space (powerAux r) :=
  fun i => bif powerExpSlot i then Real.log (x (powerSource i)) else x (powerSource i)

theorem powerSnoc_output (x : Space (powerLetterDim r)) :
    powerSnocBranch x (Fin.last (r + 4)) = powerLetterEndpoint x 3 := by
  simp [powerSnocBranch, Fin.snoc_last]

theorem powerSnoc_state (x : Space (powerLetterDim r)) :
    powerSnocBranch x ((Fin.last (r + 3)).castSucc) = powerLetterEndpoint x 1 := by
  simp [powerSnocBranch, powerKernelArgument, Fin.snoc_castSucc, Fin.snoc_last]

theorem powerSnoc_finish (x : Space (powerLetterDim r)) :
    powerSnocBranch x (((Fin.last (r + 2)).castSucc).castSucc) =
      Real.log (powerLetterEndpoint x 2) := by
  simp [powerSnocBranch, powerKernelArgument, Fin.snoc_castSucc, Fin.snoc_last]

theorem powerSnoc_start (x : Space (powerLetterDim r)) :
    powerSnocBranch x ((((Fin.last (r + 1)).castSucc).castSucc).castSucc) =
      Real.log (powerLetterEndpoint x 0) := by
  simp [powerSnocBranch, powerKernelArgument, Fin.snoc_castSucc, Fin.snoc_last]

theorem powerSnoc_amplitude (x : Space (powerLetterDim r)) :
    powerSnocBranch x (((((Fin.last r : Fin (r + 1)).castSucc).castSucc).castSucc).castSucc) =
      powerLetterAmplitude x := by
  simp [powerSnocBranch, powerKernelArgument, Fin.snoc_castSucc, Fin.snoc_last]

theorem powerSnoc_coeff (x : Space (powerLetterDim r)) (u : Fin r) :
    powerSnocBranch x ((((((u.castSucc).castSucc).castSucc).castSucc).castSucc)) =
      powerLetterCoeff x u := by
  simp [powerSnocBranch, powerKernelArgument, Fin.snoc_castSucc, Fin.snoc_last]

theorem powerSnocBranch_eq (x : Space (powerLetterDim r)) :
    powerSnocBranch x = powerBranchValue x := by
  ext i
  apply powerAux_cases (r := r) (i := i)
  · simp [powerSnoc_output, powerBranchValue, powerExpSlot, powerSource, powerLetterEndpoint_chart]
  · simp [powerSnoc_state, powerBranchValue, powerExpSlot, powerSource, powerLetterEndpoint_chart]
  · simp [powerSnoc_finish, powerBranchValue, powerExpSlot, powerSource, powerLetterEndpoint_chart]
  · simp [powerSnoc_start, powerBranchValue, powerExpSlot, powerSource, powerLetterEndpoint_chart]
  · simp [powerSnoc_amplitude, powerBranchValue, powerExpSlot, powerSource,
      powerLetterAmplitude_chart]
  · intro u
    simp [powerSnoc_coeff, powerBranchValue, powerExpSlot, powerSource, powerLetterCoeff_chart]

theorem powerOutput_analytic (x : Space (powerLetterDim r)) :
    AnalyticAt ℝ (fun t => powerLetterEndpoint t 3) x := by
  have hfun : (fun t => powerLetterEndpoint t 3) =
      (ContinuousLinearMap.proj (powerChartEndpoint (3 : Fin 4)) :
        Space (powerLetterDim r) →L[ℝ] ℝ) := by
    funext t
    simp [powerLetterEndpoint, powerChartEndpoint, ContinuousLinearMap.proj_apply]
  rw [hfun]
  exact (ContinuousLinearMap.proj (powerChartEndpoint (3 : Fin 4)) :
    Space (powerLetterDim r) →L[ℝ] ℝ).analyticAt x

theorem powerSnocBranch_analytic :
    AnalyticOnNhd ℝ (powerSnocBranch (r := r)) (powerLetterClockSet (r := r)) := by
  rw [analyticOnNhd_pi_iff]
  intro k
  refine Fin.lastCases ?_ ?_ k
  · have hfun : (fun x => powerSnocBranch x (Fin.last (r + 4))) =
        fun x => powerLetterEndpoint x 3 := by
      funext x
      simp [powerSnocBranch, Fin.snoc_last]
    rw [hfun]
    intro x _
    exact powerOutput_analytic x
  · intro j
    have hfun : (fun x => powerSnocBranch x j.castSucc) =
        fun x => powerKernelArgument x j := by
      funext x
      simp [powerSnocBranch, Fin.snoc_castSucc]
    rw [hfun]
    exact (analyticOnNhd_pi_iff.mp (powerKernelArgument_analytic (r := r))) j

theorem powerDiffAt_analytic (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r))
    (z : Space (powerLetterDim r + powerAux r)) :
    AnalyticAt ℝ (fun w => powerDiffAt w slot source) z := by
  have hslotFun : (fun w : Space (powerLetterDim r + powerAux r) =>
      w (Fin.natAdd (powerLetterDim r) slot)) =
      (ContinuousLinearMap.proj (Fin.natAdd (powerLetterDim r) slot) :
        Space (powerLetterDim r + powerAux r) →L[ℝ] ℝ) := by
    funext w
    exact (ContinuousLinearMap.proj_apply _ w).symm
  have hsourceFun : (fun w : Space (powerLetterDim r + powerAux r) =>
      w (Fin.castAdd (powerAux r) source)) =
      (ContinuousLinearMap.proj (Fin.castAdd (powerAux r) source) :
        Space (powerLetterDim r + powerAux r) →L[ℝ] ℝ) := by
    funext w
    exact (ContinuousLinearMap.proj_apply _ w).symm
  have hslot : AnalyticAt ℝ
      (fun w : Space (powerLetterDim r + powerAux r) =>
        w (Fin.natAdd (powerLetterDim r) slot)) z := by
    rw [hslotFun]
    exact (ContinuousLinearMap.proj (Fin.natAdd (powerLetterDim r) slot) :
      Space (powerLetterDim r + powerAux r) →L[ℝ] ℝ).analyticAt z
  have hsource : AnalyticAt ℝ
      (fun w : Space (powerLetterDim r + powerAux r) =>
        w (Fin.castAdd (powerAux r) source)) z := by
    rw [hsourceFun]
    exact (ContinuousLinearMap.proj (Fin.castAdd (powerAux r) source) :
      Space (powerLetterDim r + powerAux r) →L[ℝ] ℝ).analyticAt z
  have hsub : (fun w => powerDiffAt w slot source) =
      (fun w => w (Fin.natAdd (powerLetterDim r) slot)) -
        fun w => w (Fin.castAdd (powerAux r) source) := by
    funext w
    simp [powerDiffAt]
  rw [hsub]
  exact hslot.sub hsource

theorem powerExpAt_analytic (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r))
    (z : Space (powerLetterDim r + powerAux r)) :
    AnalyticAt ℝ (fun w => powerExpAt w slot source) z := by
  have hslotFun : (fun w : Space (powerLetterDim r + powerAux r) =>
      w (Fin.natAdd (powerLetterDim r) slot)) =
      (ContinuousLinearMap.proj (Fin.natAdd (powerLetterDim r) slot) :
        Space (powerLetterDim r + powerAux r) →L[ℝ] ℝ) := by
    funext w
    exact (ContinuousLinearMap.proj_apply _ w).symm
  have hsourceFun : (fun w : Space (powerLetterDim r + powerAux r) =>
      w (Fin.castAdd (powerAux r) source)) =
      (ContinuousLinearMap.proj (Fin.castAdd (powerAux r) source) :
        Space (powerLetterDim r + powerAux r) →L[ℝ] ℝ) := by
    funext w
    exact (ContinuousLinearMap.proj_apply _ w).symm
  have hslot : AnalyticAt ℝ
      (fun w : Space (powerLetterDim r + powerAux r) =>
        w (Fin.natAdd (powerLetterDim r) slot)) z := by
    rw [hslotFun]
    exact (ContinuousLinearMap.proj (Fin.natAdd (powerLetterDim r) slot) :
      Space (powerLetterDim r + powerAux r) →L[ℝ] ℝ).analyticAt z
  have hsource : AnalyticAt ℝ
      (fun w : Space (powerLetterDim r + powerAux r) =>
        w (Fin.castAdd (powerAux r) source)) z := by
    rw [hsourceFun]
    exact (ContinuousLinearMap.proj (Fin.castAdd (powerAux r) source) :
      Space (powerLetterDim r + powerAux r) →L[ℝ] ℝ).analyticAt z
  have hexp : AnalyticAt ℝ
      (fun w : Space (powerLetterDim r + powerAux r) =>
        Real.exp (w (Fin.natAdd (powerLetterDim r) slot))) z := hslot.rexp
  have hsub : (fun w => powerExpAt w slot source) =
      (fun w => Real.exp (w (Fin.natAdd (powerLetterDim r) slot))) -
        fun w => w (Fin.castAdd (powerAux r) source) := by
    funext w
    simp [powerExpAt]
  rw [hsub]
  exact hexp.sub hsource

theorem powerEqualEndEquation_analytic :
    AnalyticOnNhd ℝ (powerEqualEndEquation (r := r)) univ := by
  intro z _
  refine AnalyticAt.pi ?_
  intro i
  apply powerAux_cases (r := r) (i := i)
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, Fin.lastCases_last,
      Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiffAt_analytic _ _ z
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, Fin.lastCases_last,
      Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiffAt_analytic _ _ z
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, Fin.lastCases_last,
      Fin.lastCases_castSucc, Bool.cond_true]
    exact powerExpAt_analytic _ _ z
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, Fin.lastCases_last,
      Fin.lastCases_castSucc, Bool.cond_true]
    exact powerExpAt_analytic _ _ z
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, Fin.lastCases_last,
      Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiffAt_analytic _ _ z
  · intro _
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, Fin.lastCases_last,
      Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiffAt_analytic _ _ z

/-- Diagonal coefficient of the letter equation in the auxiliary coordinates. -/
def powerDerivCoeff {r : ℕ} (y0 : Space (powerAux r)) : Fin (powerAux r) → ℝ :=
  fun i => bif powerExpSlot i then Real.exp (y0 i) else 1

theorem powerDerivCoeff_ne (y0 : Space (powerAux r)) (i : Fin (powerAux r)) :
    powerDerivCoeff y0 i ≠ 0 := by
  apply powerAux_cases (r := r) (i := i)
  · simp [powerDerivCoeff, powerExpSlot, Fin.lastCases_last, Fin.lastCases_castSucc,
      Bool.cond_false]
  · simp [powerDerivCoeff, powerExpSlot, Fin.lastCases_last, Fin.lastCases_castSucc,
      Bool.cond_false]
  · simp [powerDerivCoeff, powerExpSlot, Fin.lastCases_last, Fin.lastCases_castSucc,
      Bool.cond_true, Real.exp_ne_zero]
  · simp [powerDerivCoeff, powerExpSlot, Fin.lastCases_last, Fin.lastCases_castSucc,
      Bool.cond_true, Real.exp_ne_zero]
  · simp [powerDerivCoeff, powerExpSlot, Fin.lastCases_last, Fin.lastCases_castSucc,
      Bool.cond_false]
  · intro _
    simp [powerDerivCoeff, powerExpSlot, Fin.lastCases_last, Fin.lastCases_castSucc,
      Bool.cond_false]

theorem powerDiff_hasFDerivAt {k : ℕ} (slot : Fin k) (c : ℝ) (y0 : Space k) :
    HasFDerivAt (fun y : Space k => y slot - c)
      ((1 : ℝ) • (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ)) y0 := by
  have hfun : (fun y : Space k => y slot) =
      (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ) := by
    funext y
    exact (ContinuousLinearMap.proj_apply slot y).symm
  have hcoord : HasFDerivAt (fun y : Space k => y slot)
      (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ) y0 := by
    rw [hfun]
    exact (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ).hasFDerivAt
  simpa [one_smul] using hcoord.sub_const c

theorem powerExp_hasFDerivAt {k : ℕ} (slot : Fin k) (c : ℝ) (y0 : Space k) :
    HasFDerivAt (fun y : Space k => Real.exp (y slot) - c)
      (Real.exp (y0 slot) • (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ)) y0 := by
  have hfun : (fun y : Space k => y slot) =
      (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ) := by
    funext y
    exact (ContinuousLinearMap.proj_apply slot y).symm
  have hcoord : HasFDerivAt (fun y : Space k => y slot)
      (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ) y0 := by
    rw [hfun]
    exact (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ).hasFDerivAt
  have hexp := ((Real.hasDerivAt_exp (y0 slot)).hasFDerivAt).comp y0 hcoord
  have hsub := hexp.sub_const c
  have hmap :
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (y0 slot))).comp
          (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ) =
        Real.exp (y0 slot) • (ContinuousLinearMap.proj slot : Space k →L[ℝ] ℝ) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [mul_comm]
  simpa [hmap, Function.comp_def] using hsub

theorem powerEqualEnd_hasFDerivAt (x : Space (powerLetterDim r)) :
    HasFDerivAt (fun y => powerEqualEndEquation (Fin.append x y))
      (ContinuousLinearMap.pi fun i =>
        powerDerivCoeff (powerSnocBranch x) i •
          (ContinuousLinearMap.proj i : Space (powerAux r) →L[ℝ] ℝ))
      (powerSnocBranch x) := by
  rw [hasFDerivAt_pi]
  intro i
  apply powerAux_cases (r := r) (i := i)
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      powerDerivCoeff, Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiff_hasFDerivAt (Fin.last (r + 4)) (x (powerChartEndpoint 3)) (powerSnocBranch x)
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      powerDerivCoeff, Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiff_hasFDerivAt ((Fin.last (r + 3)).castSucc)
      (x (powerChartEndpoint 1)) (powerSnocBranch x)
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerExpAt_append,
      powerDerivCoeff, Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_true]
    exact powerExp_hasFDerivAt (((Fin.last (r + 2)).castSucc).castSucc)
      (x (powerChartEndpoint 2)) (powerSnocBranch x)
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerExpAt_append,
      powerDerivCoeff, Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_true]
    exact powerExp_hasFDerivAt ((((Fin.last (r + 1)).castSucc).castSucc).castSucc)
      (x (powerChartEndpoint 0)) (powerSnocBranch x)
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      powerDerivCoeff, Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiff_hasFDerivAt
      (((((Fin.last r : Fin (r + 1)).castSucc).castSucc).castSucc).castSucc)
      (x powerChartAmplitude) (powerSnocBranch x)
  · intro u
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      powerDerivCoeff, Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiff_hasFDerivAt ((((((u.castSucc).castSucc).castSucc).castSucc).castSucc))
      (x (powerChartCoeff u)) (powerSnocBranch x)

theorem powerEqualEndEquation_branch (x : Space (powerLetterDim r))
    (hx : x ∈ powerLetterClockSet (r := r)) :
    powerEqualEndEquation (Fin.append x (powerSnocBranch x)) = 0 := by
  ext i
  apply powerAux_cases (r := r) (i := i)
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      Fin.lastCases_last, Bool.cond_false, Pi.zero_apply]
    rw [powerSnoc_output, powerLetterEndpoint_chart]
    exact sub_self _
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false, Pi.zero_apply]
    rw [powerSnoc_state, powerLetterEndpoint_chart]
    exact sub_self _
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerExpAt_append,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_true, Pi.zero_apply]
    rw [powerSnoc_finish, Real.exp_log hx.2, powerLetterEndpoint_chart]
    exact sub_self _
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerExpAt_append,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_true, Pi.zero_apply]
    rw [powerSnoc_start, Real.exp_log hx.1, powerLetterEndpoint_chart]
    exact sub_self _
  · simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false, Pi.zero_apply]
    rw [powerSnoc_amplitude, powerLetterAmplitude_chart]
    exact sub_self (x powerChartAmplitude)
  · intro u
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      Fin.lastCases_castSucc, Bool.cond_false, Pi.zero_apply]
    rw [powerSnoc_coeff, powerLetterCoeff_chart]
    exact sub_self _

theorem powerEqualEnd_unique (x : Space (powerLetterDim r))
    (hx : x ∈ powerLetterClockSet (r := r)) (y : Space (powerAux r))
    (hzero : powerEqualEndEquation (Fin.append x y) = 0) :
    y = powerSnocBranch x := by
  ext i
  apply powerAux_cases (r := r) (i := i)
  · have hy := congr_fun hzero (Fin.last (r + 4))
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      Fin.lastCases_last, Bool.cond_false, Pi.zero_apply] at hy
    rw [powerSnoc_output, powerLetterEndpoint_chart]
    exact sub_eq_zero.mp hy
  · have hy := congr_fun hzero ((Fin.last (r + 3)).castSucc)
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false, Pi.zero_apply] at hy
    rw [powerSnoc_state, powerLetterEndpoint_chart]
    exact sub_eq_zero.mp hy
  · have hy := congr_fun hzero (((Fin.last (r + 2)).castSucc).castSucc)
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerExpAt_append,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_true, Pi.zero_apply] at hy
    have hyv : y (((Fin.last (r + 2)).castSucc).castSucc) =
        Real.log (powerLetterEndpoint x 2) :=
      Real.exp_injective ((sub_eq_zero.mp hy).trans (Real.exp_log hx.2).symm)
    rw [powerSnoc_finish]
    exact hyv
  · have hy := congr_fun hzero ((((Fin.last (r + 1)).castSucc).castSucc).castSucc)
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerExpAt_append,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_true, Pi.zero_apply] at hy
    have hyv : y ((((Fin.last (r + 1)).castSucc).castSucc).castSucc) =
        Real.log (powerLetterEndpoint x 0) :=
      Real.exp_injective ((sub_eq_zero.mp hy).trans (Real.exp_log hx.1).symm)
    rw [powerSnoc_start]
    exact hyv
  · have hy := congr_fun hzero
      (((((Fin.last r : Fin (r + 1)).castSucc).castSucc).castSucc).castSucc)
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false, Pi.zero_apply] at hy
    rw [powerSnoc_amplitude, powerLetterAmplitude_chart]
    exact sub_eq_zero.mp hy
  · intro u
    have hy := congr_fun hzero ((((((u.castSucc).castSucc).castSucc).castSucc).castSucc))
    simp only [powerEqualEndEquation, powerExpSlot, powerSource, powerDiffAt_append,
      Fin.lastCases_castSucc, Bool.cond_false, Pi.zero_apply] at hy
    rw [powerSnoc_coeff, powerLetterCoeff_chart]
    exact sub_eq_zero.mp hy

/-- The equal-end packing, cut out by exponential clock ties. -/
def powerEqualEndSnocGraph (center : Space (powerKernelDim r)) (ρ : ℝ) :
    RegularGraph (powerLetterDim r) (powerAux r) where
  base := powerLetterBase center ρ
  base_open := powerLetterBase_open center ρ
  branch := powerSnocBranch
  branch_analytic := powerSnocBranch_analytic.mono fun _ hx => hx.1
  equation := powerEqualEndEquation
  ambient := univ
  ambient_open := isOpen_univ
  equation_analytic := powerEqualEndEquation_analytic.mono fun _ _ => trivial
  tied := by
    intro x hx
    refine ⟨trivial, ?_⟩
    exact powerEqualEndEquation_branch x hx.1
  regular := by
    intro x hx
    rw [(powerEqualEnd_hasFDerivAt x).fderiv]
    refine ⟨?_, ?_⟩
    · intro v w hvw
      ext i
      have hmul := congr_fun hvw i
      simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul] at hmul
      exact mul_left_cancel₀ (powerDerivCoeff_ne (powerSnocBranch x) i) hmul
    · intro w
      refine ⟨fun i => w i / powerDerivCoeff (powerSnocBranch x) i, ?_⟩
      ext i
      simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      rw [mul_comm, div_mul_cancel₀ _ (powerDerivCoeff_ne (powerSnocBranch x) i)]
  unique := by
    intro x hx y _hy hzero
    exact powerEqualEnd_unique x hx.1 y hzero

theorem powerDomain_subset {K : ScalarKernel (r + 4)} {center : Space (r + 4)} {ρ : ℝ}
    (hdom : K.domain = ball center ρ) : ball center ρ ⊆ K.domain := by
  rw [hdom]

theorem powerHalf_subset (center : Space (r + 4)) {ρ : ℝ} (hρ : 0 < ρ) :
    ball center (ρ / 2) ⊆ ball center ρ :=
  ball_subset_ball (by linarith : ρ / 2 ≤ ρ)

/-- Coefficient of one coordinate in a terminal expression. -/
def powerSingleCoefficient {D : ℕ} (j : Fin D) : Space D :=
  fun i => if i = j then 1 else 0

theorem powerSingleCoefficient_sum {D : ℕ} (j : Fin D) (z : Space D) :
    ∑ i, powerSingleCoefficient j i * z i = z j := by
  classical
  rw [Finset.sum_eq_single j]
  · simp [powerSingleCoefficient]
  · intro i _ hne
    simp [powerSingleCoefficient, hne]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

def powerDiffExpr (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) :
    EmptyTerminalExpression (powerSystemDim r) :=
  sub (.coordinate (extraSlot (p := powerParameterCount r) (aux := powerAux r) slot))
    (.coordinate (chartSlot (p := powerParameterCount r) (aux := powerAux r) source))

def powerExpExpr (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r)) :
    EmptyTerminalExpression (powerSystemDim r) :=
  sub (.affineExponential 0 (powerSingleCoefficient
      (extraSlot (p := powerParameterCount r) (aux := powerAux r) slot)))
    (.coordinate (chartSlot (p := powerParameterCount r) (aux := powerAux r) source))

theorem powerChart_read (θ : Space (powerParameterCount r)) (e : Space 4)
    (extra : Space (powerAux r)) (source : Fin (powerLetterDim r)) :
    (Fin.append θ (Fin.append e extra))
        (chartSlot (p := powerParameterCount r) (aux := powerAux r) source) =
      (Fin.append θ e) source := by
  simpa [chartPoint] using
    congrFun (chartPoint_nested_append (p := powerParameterCount r) (aux := powerAux r)
      θ e extra) source

theorem powerDiffExpr_eval (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r))
    (θ : Space (powerParameterCount r)) (e : Space 4) (extra : Space (powerAux r)) :
    (powerDiffExpr slot source).eval (Fin.append θ (Fin.append e extra)) =
      powerDiffAt (Fin.append (Fin.append θ e) extra) slot source := by
  simp only [powerDiffExpr, eval_sub, TerminalExpression.eval, powerDiffAt, append_extraSlot,
    Fin.append_left, Fin.append_right, powerChart_read]

theorem powerExpExpr_eval (slot : Fin (powerAux r)) (source : Fin (powerLetterDim r))
    (θ : Space (powerParameterCount r)) (e : Space 4) (extra : Space (powerAux r)) :
    (powerExpExpr slot source).eval (Fin.append θ (Fin.append e extra)) =
      powerExpAt (Fin.append (Fin.append θ e) extra) slot source := by
  have hsum := powerSingleCoefficient_sum
    (extraSlot (p := powerParameterCount r) (aux := powerAux r) slot)
    (Fin.append θ (Fin.append e extra))
  simp only [powerExpExpr, eval_sub, TerminalExpression.eval, powerExpAt, append_extraSlot,
    Fin.append_left, Fin.append_right, powerChart_read, hsum, zero_add]

def powerGraphExpr : Fin (powerAux r) → EmptyTerminalExpression (powerSystemDim r) :=
  fun i => bif powerExpSlot i then powerExpExpr i (powerSource i) else powerDiffExpr i (powerSource i)

theorem powerGraphExpr_eval (θ : Space (powerParameterCount r)) (e : Space 4)
    (extra : Space (powerAux r)) (i : Fin (powerAux r)) :
    (powerGraphExpr i).eval (Fin.append θ (Fin.append e extra)) =
      powerEqualEndEquation (Fin.append (Fin.append θ e) extra) i := by
  apply powerAux_cases (r := r) (i := i)
  · simp only [powerGraphExpr, powerEqualEndEquation, powerExpSlot, powerSource,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiffExpr_eval _ _ θ e extra
  · simp only [powerGraphExpr, powerEqualEndEquation, powerExpSlot, powerSource,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiffExpr_eval _ _ θ e extra
  · simp only [powerGraphExpr, powerEqualEndEquation, powerExpSlot, powerSource,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_true]
    exact powerExpExpr_eval _ _ θ e extra
  · simp only [powerGraphExpr, powerEqualEndEquation, powerExpSlot, powerSource,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_true]
    exact powerExpExpr_eval _ _ θ e extra
  · simp only [powerGraphExpr, powerEqualEndEquation, powerExpSlot, powerSource,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiffExpr_eval _ _ θ e extra
  · intro _
    simp only [powerGraphExpr, powerEqualEndEquation, powerExpSlot, powerSource,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.cond_false]
    exact powerDiffExpr_eval _ _ θ e extra

def powerMismatchExpr (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hsub : ball center ρ ⊆ K.domain) :
    EmptyTerminalExpression (powerSystemDim r) :=
  sub (.coordinate (extraSlot (p := powerParameterCount r) (aux := powerAux r) (Fin.last (r + 4))))
    (.analytic (r + 4) (subsetTransferOperation K center ρ hρ hsub) fun j =>
      .coordinate (extraSlot (p := powerParameterCount r) (aux := powerAux r) (Fin.castAdd 1 j)))

theorem powerMismatchExpr_eval (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hsub : ball center ρ ⊆ K.domain) (θ : Space (powerParameterCount r))
    (e : Space 4) (extra : Space (powerAux r)) :
    (powerMismatchExpr K center ρ hρ hsub).eval (Fin.append θ (Fin.append e extra)) =
      extra (Fin.last (r + 4)) - K.transfer (fun j => extra (Fin.castAdd 1 j)) := by
  simp [powerMismatchExpr, eval_sub, subsetTransferOperation, TerminalExpression.eval,
    append_extraSlot, sub_eq_add_neg]

theorem powerMismatchExpr_regular (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hsub : ball center ρ ⊆ K.domain) (z : Space (powerSystemDim r))
    (hz : slotMap (p := powerParameterCount r) (a := r + 4) z ∈ ball center (ρ / 2)) :
    (powerMismatchExpr K center ρ hρ hsub).RegularAt z := by
  rw [powerMismatchExpr, regular_sub]
  refine ⟨by simp [TerminalExpression.RegularAt], ?_⟩
  simp only [TerminalExpression.RegularAt]
  refine ⟨fun _ => by simp [TerminalExpression.RegularAt], ?_⟩
  have hslot : slotMap (p := powerParameterCount r) (a := r + 4) z =
      fun j => z (extraSlot (p := powerParameterCount r) (aux := powerAux r) (Fin.castAdd 1 j)) :=
    rfl
  rw [hslot] at hz
  simpa [subsetTransferOperation, TerminalExpression.eval] using hz

def powerSystemExpr (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hsub : ball center ρ ⊆ K.domain) :
    Fin (1 + powerAux r) → EmptyTerminalExpression (powerSystemDim r) :=
  Fin.append (fun _ : Fin 1 => powerMismatchExpr K center ρ hρ hsub) powerGraphExpr

/-- Positive endpoint clocks, and a half-radius ball in the argument slots. -/
def powerEqualEndLetterDomain (center : Space (r + 4)) (radius : ℝ) :
    Set (Space (powerSystemDim r)) :=
  {z | chartPoint (p := powerParameterCount r) (aux := powerAux r) z ∈ powerLetterClockSet ∧
    slotMap (p := powerParameterCount r) (a := r + 4) z ∈ ball center radius}

theorem powerSystemExpr_regular (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hsub : ball center ρ ⊆ K.domain) (z : Space (powerSystemDim r))
    (hz : z ∈ powerEqualEndLetterDomain (r := r) center (ρ / 2)) (j : Fin (1 + powerAux r)) :
    (powerSystemExpr K center ρ hρ hsub j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro q
    have hq : q = (0 : Fin 1) := Subsingleton.elim q 0
    subst hq
    simp only [powerSystemExpr, Fin.append_left]
    exact powerMismatchExpr_regular K center ρ hρ hsub z hz.2
  · intro k
    simp only [powerSystemExpr, Fin.append_right, powerGraphExpr]
    apply powerAux_cases (r := r) (i := k)
    · simp only [powerExpSlot, powerSource, Fin.lastCases_last,
        Bool.cond_false, powerDiffExpr, regular_sub, TerminalExpression.RegularAt]
      trivial
    · simp only [powerExpSlot, powerSource, Fin.lastCases_last, Fin.lastCases_castSucc,
        Bool.cond_false, powerDiffExpr, regular_sub, TerminalExpression.RegularAt]
      trivial
    · simp only [powerExpSlot, powerSource, Fin.lastCases_last, Fin.lastCases_castSucc,
        Bool.cond_true, powerExpExpr, regular_sub, TerminalExpression.RegularAt]
      trivial
    · simp only [powerExpSlot, powerSource, Fin.lastCases_last, Fin.lastCases_castSucc,
        Bool.cond_true, powerExpExpr, regular_sub, TerminalExpression.RegularAt]
      trivial
    · simp only [powerExpSlot, powerSource, Fin.lastCases_last, Fin.lastCases_castSucc,
        Bool.cond_false, powerDiffExpr, regular_sub, TerminalExpression.RegularAt]
      trivial
    · intro _
      simp only [powerExpSlot, powerSource, Fin.lastCases_castSucc,
        Bool.cond_false, powerDiffExpr, regular_sub, TerminalExpression.RegularAt]
      trivial

def powerClockMarginExpr : Fin 2 → EmptyTerminalExpression (powerSystemDim r) :=
  Fin.cons (.coordinate (chartSlot (p := powerParameterCount r) (aux := powerAux r)
      (powerChartEndpoint (0 : Fin 4))))
    (Fin.cons (.coordinate (chartSlot (p := powerParameterCount r) (aux := powerAux r)
      (powerChartEndpoint (2 : Fin 4)))) Fin.elim0)

def powerSlotMarginExpr (center : Space (r + 4)) (radius : ℝ) (j : Fin (r + 4)) :
    EmptyTerminalExpression (powerSystemDim r) :=
  squareMarginExpr (.coordinate (extraSlot (p := powerParameterCount r) (aux := powerAux r)
    (Fin.castAdd 1 j))) (center j) radius

def powerMarginExpr (center : Space (r + 4)) (radius : ℝ) :
    Fin (2 + (r + 4)) → EmptyTerminalExpression (powerSystemDim r) :=
  Fin.append powerClockMarginExpr (fun j => powerSlotMarginExpr center radius j)

theorem powerMarginExpr_regular (center : Space (r + 4)) (radius : ℝ)
    (z : Space (powerSystemDim r)) (j : Fin (2 + (r + 4))) :
    (powerMarginExpr center radius j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro q
    fin_cases q <;>
      simp [powerMarginExpr, Fin.append_left, powerClockMarginExpr, Fin.cons_zero, Fin.cons_succ,
        TerminalExpression.RegularAt]
  · intro q
    simp only [powerMarginExpr, Fin.append_right, powerSlotMarginExpr]
    exact squareMarginExpr_regular _ _ _ z (by simp [TerminalExpression.RegularAt])

theorem powerMarginExpr_continuous (center : Space (r + 4)) (radius : ℝ)
    (j : Fin (2 + (r + 4))) :
    Continuous fun z : Space (powerSystemDim r) => (powerMarginExpr center radius j).eval z :=
  (AnalyticOnNhd.continuous fun z _ =>
    Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (powerMarginExpr_regular center radius z j))

theorem powerEqualEndLetterDomain_open (center : Space (r + 4)) (radius : ℝ) :
    IsOpen (powerEqualEndLetterDomain (r := r) center radius) := by
  have hEq : powerEqualEndLetterDomain center radius =
      (chartPoint (p := powerParameterCount r) (aux := powerAux r) ⁻¹' powerLetterClockSet) ∩
        (slotMap (p := powerParameterCount r) (a := r + 4) ⁻¹' ball center radius) := by
    ext z
    simp [powerEqualEndLetterDomain, mem_preimage, mem_inter_iff]
  rw [hEq]
  exact (powerLetterClockSet_open (r := r)).preimage
      (chartPoint_continuous (p := powerParameterCount r) (aux := powerAux r)) |>.inter
    (isOpen_ball.preimage (slotMap_continuous (p := powerParameterCount r) (a := r + 4)))

theorem powerChartClock_read (z : Space (powerSystemDim r)) (i : Fin 4) :
    powerLetterEndpoint (chartPoint (p := powerParameterCount r) (aux := powerAux r) z) i =
      z (chartSlot (p := powerParameterCount r) (aux := powerAux r) (powerChartEndpoint i)) := by
  simp [powerLetterEndpoint, powerChartEndpoint, chartPoint]

theorem mem_powerEqualEndLetterDomain_iff (center : Space (r + 4)) (radius : ℝ)
    (hr : 0 < radius) (z : Space (powerSystemDim r)) :
    z ∈ powerEqualEndLetterDomain (r := r) center radius ↔
      ∀ j : Fin (2 + (r + 4)), 0 < (powerMarginExpr center radius j).eval z := by
  constructor
  · intro hz j
    induction j using Fin.addCases with
    | left q =>
        fin_cases q
        · have h0 : 0 < z (chartSlot (p := powerParameterCount r) (aux := powerAux r)
              (powerChartEndpoint (0 : Fin 4))) := by
            rw [← powerChartClock_read z (0 : Fin 4)]
            exact hz.1.1
          simpa [powerMarginExpr, powerClockMarginExpr, Fin.append_left, Fin.cons_zero,
            TerminalExpression.eval] using h0
        · have h2 : 0 < z (chartSlot (p := powerParameterCount r) (aux := powerAux r)
              (powerChartEndpoint (2 : Fin 4))) := by
            rw [← powerChartClock_read z (2 : Fin 4)]
            exact hz.1.2
          simpa [powerMarginExpr, powerClockMarginExpr, Fin.append_left, Fin.cons_succ,
            Fin.cons_zero, TerminalExpression.eval] using h2
    | right q =>
        rw [powerMarginExpr, Fin.append_right, powerSlotMarginExpr, squareMarginExpr_eval]
        have hball := (mem_ball_iff_coordinate_square_margins _ _ _ hr).mp hz.2 q
        simpa [slotMap, TerminalExpression.eval] using hball
  · intro h
    constructor
    · refine ⟨?_, ?_⟩
      · have h0 := h (Fin.castAdd (r + 4) (0 : Fin 2))
        rw [powerMarginExpr, Fin.append_left, powerClockMarginExpr, Fin.cons_zero,
          TerminalExpression.eval] at h0
        exact h0
      · have h2 := h (Fin.castAdd (r + 4) (Fin.succ (0 : Fin 1)))
        rw [powerMarginExpr, Fin.append_left, powerClockMarginExpr, Fin.cons_succ, Fin.cons_zero,
          TerminalExpression.eval] at h2
        exact h2
    · apply (mem_ball_iff_coordinate_square_margins _ _ _ hr).mpr
      intro q
      have hq := h (Fin.natAdd 2 q)
      rw [powerMarginExpr, Fin.append_right, powerSlotMarginExpr, squareMarginExpr_eval] at hq
      simpa [slotMap, TerminalExpression.eval] using hq

def powerEqualEndOpenSystem (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) :
    OpenSystem (powerParameterCount r) (4 + powerAux r) (1 + powerAux r) where
  domain := powerEqualEndLetterDomain center (ρ / 2)
  domain_open := powerEqualEndLetterDomain_open center (ρ / 2)
  equation := fun z j =>
    (powerSystemExpr K center ρ hρ (powerDomain_subset hdom) j).eval z
  equation_analytic := by
    intro z hz
    refine AnalyticAt.pi fun j => ?_
    exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (powerSystemExpr_regular K center ρ hρ (powerDomain_subset hdom) z hz j)
  marginCount := 2 + (r + 4)
  margin := fun j z => (powerMarginExpr center (ρ / 2) j).eval z
  margin_analytic := by
    intro j z _hz
    exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (powerMarginExpr_regular center (ρ / 2) z j)
  margin_positive := by
    intro z hz j
    exact (mem_powerEqualEndLetterDomain_iff center (ρ / 2) (half_pos hρ) z).mp hz j
  positive_margin_complete := by
    intro seq b _hseq hlim hmargin
    have hpos : ∀ j, 0 < (powerMarginExpr center (ρ / 2) j).eval b := by
      intro j
      obtain ⟨c0, hc0, hbound⟩ := hmargin j
      have hconv :=
        ((powerMarginExpr_continuous center (ρ / 2) j).continuousAt.tendsto).comp hlim
      exact hc0.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hconv
        (Eventually.of_forall hbound))
    exact (mem_powerEqualEndLetterDomain_iff center (ρ / 2) (half_pos hρ) b).mpr hpos

def powerEqualEndTerminalSystem (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) :
    TerminalSystem (powerEqualEndOpenSystem K center ρ hρ hdom) where
  callCount := 0
  call := Fin.elim0
  equation := powerSystemExpr K center ρ hρ (powerDomain_subset hdom)
  margin := powerMarginExpr center (ρ / 2)
  equation_identity := by intro _ _; rfl
  margin_identity := by intro _ _ _; rfl
  equation_regular := powerSystemExpr_regular K center ρ hρ (powerDomain_subset hdom)
  margin_regular := fun z _ j => powerMarginExpr_regular center (ρ / 2) z j

theorem powerOpen_castAdd (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (θ : Space (powerParameterCount r))
    (e : Space 4) (extra : Space (powerAux r)) :
    (powerEqualEndOpenSystem K center ρ hρ hdom).equation
        (Fin.append θ (Fin.append e extra)) (Fin.castAdd (powerAux r) (0 : Fin 1)) =
      extra (Fin.last (r + 4)) - K.transfer (fun j => extra (Fin.castAdd 1 j)) := by
  simp only [powerEqualEndOpenSystem, powerSystemExpr, Fin.append_left]
  exact powerMismatchExpr_eval K center ρ hρ (powerDomain_subset hdom) θ e extra

theorem powerOpen_natAdd (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (θ : Space (powerParameterCount r))
    (e : Space 4) (extra : Space (powerAux r)) (j : Fin (powerAux r)) :
    (powerEqualEndOpenSystem K center ρ hρ hdom).equation
        (Fin.append θ (Fin.append e extra)) (Fin.natAdd 1 j) =
      (powerEqualEndSnocGraph center (ρ / 2)).equation (Fin.append (Fin.append θ e) extra) j := by
  simp only [powerEqualEndOpenSystem, powerSystemExpr, Fin.append_right, powerEqualEndSnocGraph]
  exact powerGraphExpr_eval θ e extra j

/-- Half-radius presentation of an equal-end clock-power kernel. -/
def powerEqualEndPresentation (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) :
    TerminalPresentation (powerLetterDim r) (r + 4) where
  kernel := K
  arguments := powerEqualEndLetterGraph center (ρ / 2)
  argument_admissible := by
    intro x hx
    have hx' : x ∈ powerLetterBase center (ρ / 2) := by
      simpa [powerEqualEndLetterGraph, explicitArgumentGraph] using hx
    exact powerDomain_subset hdom (powerHalf_subset center hρ hx'.2)
  outputCoordinate := fun x => powerLetterEndpoint x 3
  output_analytic := fun x _hx => powerOutput_analytic x
  physicalMismatch := fun x =>
    powerLetterEndpoint x 3 - K.transfer (powerKernelArgument x)
  mismatch_analytic := by
    intro x hx
    have hx' : x ∈ powerLetterBase center (ρ / 2) := by
      simpa [powerEqualEndLetterGraph, explicitArgumentGraph] using hx
    have htr : AnalyticAt ℝ K.transfer (powerKernelArgument x) :=
      (K.transfer_analytic.mono (powerDomain_subset hdom)) _
        (powerHalf_subset center hρ hx'.2)
    have hpack : AnalyticAt ℝ (powerKernelArgument (r := r)) x :=
      powerKernelArgument_analytic x hx'.1
    have hcomp : AnalyticAt ℝ (fun t => K.transfer (powerKernelArgument t)) x := by
      simpa [Function.comp_def] using htr.comp hpack
    exact (powerOutput_analytic x).sub hcomp
  tied_identity := by
    intro _ _
    rfl

def powerEqualEndLetterSystem (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) :
    TerminalLetterSystem (powerEqualEndPresentation K center ρ hρ hdom) where
  auxiliary := powerAux r
  graph := powerEqualEndSnocGraph center (ρ / 2)
  base := rfl
  argumentSlot := ordinaryArgumentSlot (r + 4)
  outputSlot := ordinaryOutputSlot (r + 4)
  argument_identity := by
    intro x _hx
    funext j
    simp [powerEqualEndSnocGraph, powerSnocBranch, powerEqualEndPresentation,
      powerEqualEndLetterGraph, explicitArgumentGraph, ordinaryArgumentSlot_apply,
      castAdd_one_castSucc, Fin.snoc_castSucc]
  output_identity := by
    intro x _hx
    simp [powerEqualEndSnocGraph, powerSnocBranch, powerEqualEndPresentation, Fin.snoc_last]
  system := powerEqualEndOpenSystem K center ρ hρ hdom
  terminal := powerEqualEndTerminalSystem K center ρ hρ hdom
  domain_graph := by
    intro _ _ _ _
    trivial
  kernel_admissible := by
    intro parameter endpoint extra hz
    have hslot : (fun j => extra (ordinaryArgumentSlot (r + 4) j)) =
        slotMap (p := powerParameterCount r) (a := r + 4)
          (Fin.append parameter (Fin.append endpoint extra)) := by
      funext j
      simp [ordinaryArgumentSlot_apply, slotMap_nested_append]
    rw [powerEqualEndPresentation, hslot]
    exact powerDomain_subset hdom (powerHalf_subset center hρ hz.2)
  graph_points := by
    intro parameter endpoint hx
    let extra : Space (powerAux r) := powerSnocBranch (Fin.append parameter endpoint)
    change chartPoint (Fin.append parameter (Fin.append endpoint extra)) ∈ powerLetterClockSet ∧
      slotMap (Fin.append parameter (Fin.append endpoint extra)) ∈ ball center (ρ / 2)
    have hchart := chartPoint_nested_append (p := powerParameterCount r) (aux := powerAux r)
      parameter endpoint extra
    refine ⟨?_, ?_⟩
    · rw [hchart]
      exact hx.1
    · rw [slotMap_nested_append]
      have hproj : (fun j => extra (Fin.castAdd 1 j)) =
          powerKernelArgument (Fin.append parameter endpoint) := by
        funext j
        simp [extra, powerSnocBranch, castAdd_one_castSucc, Fin.snoc_castSucc]
      rw [hproj]
      exact hx.2
  equations := by
    intro parameter endpoint extra _hz
    funext t
    refine Fin.addCases (m := 1) (n := powerAux r) ?_ ?_ t
    · intro q
      have hq : q = (0 : Fin 1) := Subsingleton.elim q 0
      subst hq
      rw [powerOpen_castAdd K center ρ hρ hdom parameter endpoint extra, Fin.append_left]
      simp [powerEqualEndPresentation, ordinaryOutputSlot_eq, ordinaryArgumentSlot_apply]
    · intro j
      rw [powerOpen_natAdd K center ρ hρ hdom parameter endpoint extra j, Fin.append_right]

/-- Equal-end letter. Coefficients and the amplitude are the field parameter. -/
def powerEqualEndLetter (K : ScalarKernel (r + 4)) (center : Space (r + 4)) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (extension : OrdinaryKernelExtension K)
    (coefficient : PolynomialVectorField → Space r) (amplitude : PolynomialVectorField → ℝ) :
    TerminalLetter where
  parameterCount := r + 1
  argumentCount := r + 4
  parameter := fun V => Fin.snoc (coefficient V) (amplitude V)
  presentation := powerEqualEndPresentation K center ρ hρ hdom
  certificate := .ordinary extension
  expressionSystem := powerEqualEndLetterSystem K center ρ hρ hdom

/-- An analytic factor on an open set of profile-state pairs determines an
equal-end letter. The kernel is chosen before the field, and the parameter map
sends each field to its coefficients and amplitude. -/
theorem exists_power_equal_end_letter
    (lam : ℝ) (exponent : Fin r → ℝ) (g : Space r × ℝ → ℝ)
    (Dg : Set (Space r × ℝ)) (hDg : IsOpen Dg)
    (hg : AnalyticOnNhd ℝ g Dg)
    (c₀ : Space r) (b₀ u₀ z₀ : ℝ)
    (hbase : (fun j => c₀ j * Real.exp (exponent j * u₀), z₀) ∈ Dg)
    (coefficient : PolynomialVectorField → Space r)
    (amplitude : PolynomialVectorField → ℝ) :
    ∃ (L : TerminalLetter) (center : Space (r + 4)) (ρ : ℝ) (hρ : 0 < ρ)
      (K : ScalarKernel (r + 4)) (hdom : K.domain = ball center ρ)
      (E : OrdinaryKernelExtension K),
      L = powerEqualEndLetter K center ρ hρ hdom E coefficient amplitude ∧
      L.parameterCount = r + 1 ∧
      L.argumentCount = r + 4 ∧
      center = Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c₀ b₀) u₀) u₀) z₀ ∧
      K.kind = KernelKind.ordinary ∧
      K.domain = ball center ρ ∧
      K.field = (fun x =>
        passageSlope (Fin.init x.1) *
          (passageFinish (Fin.init x.1) - passageStart (Fin.init x.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init x.1))
            (passageFinish (Fin.init x.1))
            x.2.1)) lam *
          g (logSegmentProfile exponent
            (passageCoeff (Fin.init x.1))
            (passageStart (Fin.init x.1))
            (passageFinish (Fin.init x.1))
            x.2.1,
            x.2.2)) := by
  obtain ⟨center, ρ, hρ, K, E, hcenter, hdom, _hclosed, hkind, _hrole, _hinput, hfield⟩ :=
    exists_power_equal_end_ordinary_kernel lam exponent g Dg hDg hg c₀ b₀ u₀ z₀ hbase
  exact ⟨powerEqualEndLetter K center ρ hρ hdom E coefficient amplitude, center, ρ, hρ, K, hdom, E,
    rfl, rfl, rfl, hcenter, hkind, hdom, hfield⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerSnocBranch_eq
#print axioms Hilbert16.BoxKernels.powerEqualEndSnocGraph
#print axioms Hilbert16.BoxKernels.powerEqualEndLetter
#print axioms Hilbert16.BoxKernels.exists_power_equal_end_letter
