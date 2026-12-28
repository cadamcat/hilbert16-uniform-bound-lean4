import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.ShortLetter
/-!
# Short power-clock letters of nozero boxes: presentations

A short letter of a nozero box with nonzero time exponent `λ` uses the zero
ordinary kernel. Its output and mismatch is the proposed right state minus
the power-clock passage transfer (one bounded analytic operation) at the
increment `B τ_R^λ - B τ_L^λ`, the ratio `τ_R^λ τ_L^{-λ}`, the start profiles
`b_j τ_L^{r_j}`, the ordinary block and the proposed left state, all read from
the two literal charts.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {r k : ℕ}

/-- The transfer of a power-clock passage on packed arguments. -/
def ClockFlowData.transferM (C : ClockFlowData r k) (y : Space (1 + 1 + r + k + 1)) : ℝ :=
  C.transfer (blk1 _ 1 y) (blk2 _ 1 y 0)

/-- Packed arguments with admitted inputs. -/
def ClockFlowData.inputsM (C : ClockFlowData r k) : Set (Space (1 + 1 + r + k + 1)) :=
  {y | (blk1 _ 1 y, blk2 _ 1 y 0) ∈ C.flow.inputs}

theorem ClockFlowData.inputsM_open (C : ClockFlowData r k) : IsOpen C.inputsM :=
  C.flow.inputs_open.preimage ((blk1 _ 1).continuous.prodMk
    ((continuous_apply 0).comp (blk2 _ 1).continuous))

theorem ClockFlowData.transferM_analytic (C : ClockFlowData r k) :
    AnalyticOnNhd ℝ C.transferM C.inputsM := by
  intro y hy
  have h := C.transfer_analytic _ hy
  have hl : AnalyticAt ℝ (fun y : Space (1 + 1 + r + k + 1) => (blk1 _ 1 y, blk2 _ 1 y 0)) y :=
    ((blk1 _ 1).analyticAt y).prod
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp (blk2 _ 1)).analyticAt y)
  exact AnalyticAt.comp (g := fun w : ClockPar r k × ℝ => C.transfer w.1 w.2)
    (f := fun y : Space (1 + 1 + r + k + 1) => (blk1 _ 1 y, blk2 _ 1 y 0)) h hl

/-- Packed short arguments from chart values and the field block. -/
def shortArgsRaw (lam : ℚ) (ρ : Fin r → ℚ) (B : ℝ) (Cf : Space r) (O : Space k)
    (τL zL τR : ℝ) : Space (1 + 1 + r + k + 1) :=
  Fin.append (clockPar (B * Real.rpow τR (lam : ℝ) - B * Real.rpow τL (lam : ℝ))
      (Real.rpow τR (lam : ℝ) * Real.rpow τL ((-lam : ℚ) : ℝ))
      (fun j => Cf j * Real.rpow τL (ρ j : ℝ)) O)
    (fun _ : Fin 1 => zL)

theorem blk1_shortArgsRaw (lam : ℚ) (ρ : Fin r → ℚ) (B : ℝ) (Cf : Space r) (O : Space k)
    (τL zL τR : ℝ) : blk1 _ 1 (shortArgsRaw lam ρ B Cf O τL zL τR) =
      clockPar (B * Real.rpow τR (lam : ℝ) - B * Real.rpow τL (lam : ℝ))
        (Real.rpow τR (lam : ℝ) * Real.rpow τL ((-lam : ℚ) : ℝ))
        (fun j => Cf j * Real.rpow τL (ρ j : ℝ)) O := by
  simp [shortArgsRaw]

theorem blk2_shortArgsRaw (lam : ℚ) (ρ : Fin r → ℚ) (B : ℝ) (Cf : Space r) (O : Space k)
    (τL zL τR : ℝ) : blk2 _ 1 (shortArgsRaw lam ρ B Cf O τL zL τR) 0 = zL := by
  simp [shortArgsRaw]

theorem shortArgsRaw_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (lam : ℚ) (ρ : Fin r → ℚ) {B τL zL τR : X → ℝ} {Cf : X → Space r} {O : X → Space k} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => Cf x j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x) (hτL : AnalyticAt ℝ τL x)
    (hzL : AnalyticAt ℝ zL x) (hτR : AnalyticAt ℝ τR x) (hL : 0 < τL x) (hR : 0 < τR x) :
    AnalyticAt ℝ (fun x => shortArgsRaw lam ρ (B x) (Cf x) (O x) (τL x) (zL x) (τR x)) x := by
  have hpL : ∀ q : ℝ, AnalyticAt ℝ (fun x => Real.rpow (τL x) q) x := fun q =>
    AnalyticAt.comp (g := fun t => Real.rpow t q) (rpow_analyticAt_of_pos hL q) hτL
  have hpR : ∀ q : ℝ, AnalyticAt ℝ (fun x => Real.rpow (τR x) q) x := fun q =>
    AnalyticAt.comp (g := fun t => Real.rpow t q) (rpow_analyticAt_of_pos hR q) hτR
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [shortArgsRaw, clockPar, Fin.append_left]
          exact (hB.mul (hpR _)).sub (hB.mul (hpL _))
        · simp only [shortArgsRaw, clockPar, Fin.append_left, Fin.append_right]
          exact (hpR _).mul (hpL _)
      · simp only [shortArgsRaw, clockPar, Fin.append_left, Fin.append_right]
        exact (hC j).mul (hpL _)
    · simp only [shortArgsRaw, clockPar, Fin.append_left, Fin.append_right]
      exact hO l
  · simp only [shortArgsRaw, Fin.append_right]
    exact hzL

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable (lam : ℚ) (ρ : Fin r → ℚ)

/-- Packed short arguments at a letter base point. -/
def shortArgs (x : Space (lpDim L0 r k + 4)) : Space (1 + 1 + r + k + 1) :=
  shortArgsRaw lam ρ (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (rdClockL L0 r k i x)
    (rdStateL L0 r k i x) (rdClockR L0 r k j x)

/-- Letter base points over both charts with positive clocks. -/
def posChartSet : Set (Space (lpDim L0 r k + 4)) :=
  chartSet L0 r k i j ∩ {x | 0 < rdClockL L0 r k i x ∧ 0 < rdClockR L0 r k j x}

theorem posChartSet_open : IsOpen (posChartSet L0 (r := r) (k := k) i j) := by
  have hc1 : ContinuousOn (rdClockL L0 r k i) (chartSet L0 r k i j) := fun x hx =>
    (rdClockL_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (rdClockR L0 r k j) (chartSet L0 r k i j) := fun x hx =>
    (rdClockR_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  have h1 := hc1.isOpen_inter_preimage (chartSet_open L0 r k i j) (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := hc2.isOpen_inter_preimage (chartSet_open L0 r k i j) (isOpen_Ioi (a := (0 : ℝ)))
  convert h1.inter h2 using 1
  ext x
  simp only [posChartSet, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioi]
  tauto

theorem shortArgs_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ posChartSet L0 i j) :
    AnalyticAt ℝ (shortArgs L0 i j lam ρ) x :=
  shortArgsRaw_analytic lam ρ (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x) (rdClockL_analytic L0 r k i j hx.1)
    (rdStateL_analytic L0 r k i j hx.1) (rdClockR_analytic L0 r k i j hx.1) hx.2.1 hx.2.2

variable (C : ClockFlowData r k) (op : BoundedAnalyticOperation (1 + 1 + r + k + 1))

/-- The admitted base of a short letter. -/
def shortBase : Set (Space (lpDim L0 r k + 4)) :=
  posChartSet L0 i j ∩ {x | shortArgs L0 i j lam ρ x ∈ ball op.center op.radius ∩ C.inputsM}

theorem shortBase_open : IsOpen (shortBase L0 i j lam ρ C op) := by
  have hc : ContinuousOn (shortArgs L0 i j lam ρ (k := k)) (posChartSet L0 i j) := fun x hx =>
    (shortArgs_analytic L0 i j lam ρ hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (posChartSet_open L0 i j) (isOpen_ball.inter C.inputsM_open)

/-- The mismatch of a short letter. -/
def shortMismatch (x : Space (lpDim L0 r k + 4)) : ℝ :=
  rdStateR L0 r k j x - op.value (shortArgs L0 i j lam ρ x)

theorem shortMismatch_analytic :
    AnalyticOnNhd ℝ (shortMismatch L0 i j lam ρ op) (shortBase L0 i j lam ρ C op) := by
  intro x hx
  have hb : shortArgs L0 i j lam ρ x ∈ ball op.center (2 * op.radius) :=
    ball_subset_ball (by linarith [op.radius_positive]) hx.2.1
  exact (rdStateR_analytic L0 r k i j hx.1.1).sub
    (AnalyticAt.comp (g := op.value) (op.analytic _ hb) (shortArgs_analytic L0 i j lam ρ hx.1))

/-- The presentation of a short letter. -/
def shortPresentation : TerminalPresentation (lpDim L0 r k + 4) 0 where
  kernel := zeroKernel
  arguments := explicitGraph (shortBase L0 i j lam ρ C op) (shortBase_open L0 i j lam ρ C op)
    (fun _ => (0 : Space 0)) (fun _ _ => analyticAt_const)
  argument_admissible := fun _ _ => trivial
  outputCoordinate := shortMismatch L0 i j lam ρ op
  output_analytic := shortMismatch_analytic L0 i j lam ρ C op
  physicalMismatch := shortMismatch L0 i j lam ρ op
  mismatch_analytic := shortMismatch_analytic L0 i j lam ρ C op
  tied_identity := fun _ _ => by
    show _ = _ - 0
    rw [sub_zero]

#print axioms shortPresentation

end Hilbert16.BoxKernels
