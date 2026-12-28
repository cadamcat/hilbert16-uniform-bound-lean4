import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.ShortLetter
/-!
# Short logarithmic-clock letters of nozero boxes: presentations

A short letter of a nozero box with zero time exponent uses the zero
ordinary kernel. Its output and mismatch is the proposed right state minus
the logarithmic-clock passage transfer (one bounded analytic operation) at
the prefactor `B (ℓ_R - ℓ_L)`, the length `ℓ_R - ℓ_L`, the start profiles
`b_j exp(r_j ℓ_L)`, the ordinary block and the proposed left state, with
`ℓ = log τ` read from the two literal charts.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {r k : ℕ}

/-- The transfer of a logarithmic-clock passage on packed arguments. -/
def LogFlowData.transferM (C : LogFlowData r k) (y : Space (1 + 1 + r + k + 1)) : ℝ :=
  C.transfer (blk1 _ 1 y) (blk2 _ 1 y 0)

/-- Packed arguments with admitted inputs. -/
def LogFlowData.inputsM (C : LogFlowData r k) : Set (Space (1 + 1 + r + k + 1)) :=
  {y | (blk1 _ 1 y, blk2 _ 1 y 0) ∈ C.flow.inputs}

theorem LogFlowData.inputsM_open (C : LogFlowData r k) : IsOpen C.inputsM :=
  C.flow.inputs_open.preimage ((blk1 _ 1).continuous.prodMk
    ((continuous_apply 0).comp (blk2 _ 1).continuous))

theorem LogFlowData.transferM_analytic (C : LogFlowData r k) :
    AnalyticOnNhd ℝ C.transferM C.inputsM := by
  intro y hy
  have h := C.transfer_analytic _ hy
  have hl : AnalyticAt ℝ (fun y : Space (1 + 1 + r + k + 1) => (blk1 _ 1 y, blk2 _ 1 y 0)) y :=
    ((blk1 _ 1).analyticAt y).prod
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp (blk2 _ 1)).analyticAt y)
  exact AnalyticAt.comp (g := fun w : ClockPar r k × ℝ => C.transfer w.1 w.2)
    (f := fun y : Space (1 + 1 + r + k + 1) => (blk1 _ 1 y, blk2 _ 1 y 0)) h hl

/-- Packed logarithmic-clock arguments from logarithmic clocks, the left state
and the field block. -/
def logArgsT (ρ : Fin r → ℚ) (B : ℝ) (Cf : Space r) (O : Space k) (ℓL zL ℓR : ℝ) :
    Space (1 + 1 + r + k + 1) :=
  Fin.append (clockPar (B * (ℓR - ℓL)) (ℓR - ℓL) (fun j => Cf j * Real.exp ((ρ j : ℝ) * ℓL)) O)
    (fun _ : Fin 1 => zL)

theorem logArgsT_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ρ : Fin r → ℚ) {B ℓL zL ℓR : X → ℝ} {Cf : X → Space r} {O : X → Space k} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => Cf x j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x) (hℓL : AnalyticAt ℝ ℓL x)
    (hzL : AnalyticAt ℝ zL x) (hℓR : AnalyticAt ℝ ℓR x) :
    AnalyticAt ℝ (fun x => logArgsT ρ (B x) (Cf x) (O x) (ℓL x) (zL x) (ℓR x)) x := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [logArgsT, clockPar, Fin.append_left]
          exact hB.mul (hℓR.sub hℓL)
        · simp only [logArgsT, clockPar, Fin.append_left, Fin.append_right]
          exact hℓR.sub hℓL
      · simp only [logArgsT, clockPar, Fin.append_left, Fin.append_right]
        exact (hC j).mul (analyticAt_rexp.comp (analyticAt_const.mul hℓL))
    · simp only [logArgsT, clockPar, Fin.append_left, Fin.append_right]
      exact hO l
  · simp only [logArgsT, Fin.append_right]
    exact hzL

theorem log_analyticAt_of_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : X → ℝ} {x : X} (hτ : AnalyticAt ℝ τ x) (hpos : 0 < τ x) :
    AnalyticAt ℝ (fun x => Real.log (τ x)) x :=
  AnalyticAt.comp (g := Real.log) (analyticAt_log hpos) hτ

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable (ρ : Fin r → ℚ)

/-- Packed short arguments at a letter base point. -/
def zShortArgs (x : Space (lpDim L0 r k + 4)) : Space (1 + 1 + r + k + 1) :=
  logArgsT ρ (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (Real.log (rdClockL L0 r k i x))
    (rdStateL L0 r k i x) (Real.log (rdClockR L0 r k j x))

theorem zShortArgs_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ posChartSet L0 i j) :
    AnalyticAt ℝ (zShortArgs L0 i j ρ) x :=
  logArgsT_analytic ρ (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x)
    (log_analyticAt_of_pos (rdClockL_analytic L0 r k i j hx.1) hx.2.1)
    (rdStateL_analytic L0 r k i j hx.1)
    (log_analyticAt_of_pos (rdClockR_analytic L0 r k i j hx.1) hx.2.2)

variable (C : LogFlowData r k) (op : BoundedAnalyticOperation (1 + 1 + r + k + 1))

/-- The admitted base of a short letter. -/
def zShortBase : Set (Space (lpDim L0 r k + 4)) :=
  posChartSet L0 i j ∩ {x | zShortArgs L0 i j ρ x ∈ ball op.center op.radius ∩ C.inputsM}

theorem zShortBase_open : IsOpen (zShortBase L0 i j ρ C op) := by
  have hc : ContinuousOn (zShortArgs L0 i j ρ (k := k)) (posChartSet L0 i j) := fun x hx =>
    (zShortArgs_analytic L0 i j ρ hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (posChartSet_open L0 i j) (isOpen_ball.inter C.inputsM_open)

/-- The mismatch of a short letter. -/
def zShortMismatch (x : Space (lpDim L0 r k + 4)) : ℝ :=
  rdStateR L0 r k j x - op.value (zShortArgs L0 i j ρ x)

theorem zShortMismatch_analytic :
    AnalyticOnNhd ℝ (zShortMismatch L0 i j ρ op) (zShortBase L0 i j ρ C op) := by
  intro x hx
  have hb : zShortArgs L0 i j ρ x ∈ ball op.center (2 * op.radius) :=
    ball_subset_ball (by linarith [op.radius_positive]) hx.2.1
  exact (rdStateR_analytic L0 r k i j hx.1.1).sub
    (AnalyticAt.comp (g := op.value) (op.analytic _ hb) (zShortArgs_analytic L0 i j ρ hx.1))

/-- The presentation of a short letter. -/
def zShortPresentation : TerminalPresentation (lpDim L0 r k + 4) 0 where
  kernel := zeroKernel
  arguments := explicitGraph (zShortBase L0 i j ρ C op) (zShortBase_open L0 i j ρ C op)
    (fun _ => (0 : Space 0)) (fun _ _ => analyticAt_const)
  argument_admissible := fun _ _ => trivial
  outputCoordinate := zShortMismatch L0 i j ρ op
  output_analytic := zShortMismatch_analytic L0 i j ρ C op
  physicalMismatch := zShortMismatch L0 i j ρ op
  mismatch_analytic := zShortMismatch_analytic L0 i j ρ C op
  tied_identity := fun _ _ => by
    show _ = _ - 0
    rw [sub_zero]

#print axioms zShortPresentation

end Hilbert16.BoxKernels
