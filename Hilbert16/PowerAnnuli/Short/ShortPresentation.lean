import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.PowerAnnuli.Short.ShortRealized
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.ShortLetter
/-!
# Short annular letters: arguments and presentations

A short letter of annulus data with time power one reads the literal chart
parameters, the field block (amplitude, profile coefficients, ordinary block)
and the two proposed endpoints. Its arguments are the left coefficient
`B T_L u_L^{m-1}`, the clock ratio `T_R T_L^{-1}`, the left profiles
`χ_j T_L^{a_j} u_L^{β_j}` and the ordinary block; its mismatch is the proposed
state ratio `u_R u_L^{-1}` minus one bounded analytic operation of these
arguments, read with the zero ordinary kernel.
Source: 10-terminal.tex:160-194; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {r k : ℕ}

/-- Packed short annular arguments from the field block and chart values. -/
def annArgsRaw (m : ℤ) (aq bq : Fin r → ℚ) (B : ℝ) (Cf : Space r) (O : Space k)
    (τL uL τR : ℝ) : ClockPar r k :=
  clockPar (B * τL * Real.rpow uL (((m : ℚ) - 1 : ℚ) : ℝ)) (τR * Real.rpow τL ((-1 : ℚ) : ℝ))
    (fun jj => Cf jj * Real.rpow τL (aq jj : ℝ) * Real.rpow uL (bq jj : ℝ)) O

theorem annArgsRaw_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℤ) (aq bq : Fin r → ℚ) {B τL uL τR : X → ℝ} {Cf : X → Space r} {O : X → Space k} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => Cf x j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x) (hτL : AnalyticAt ℝ τL x)
    (huL : AnalyticAt ℝ uL x) (hτR : AnalyticAt ℝ τR x) (hL : 0 < τL x) (hu : 0 < uL x) :
    AnalyticAt ℝ (fun x => annArgsRaw m aq bq (B x) (Cf x) (O x) (τL x) (uL x) (τR x)) x := by
  have hpL : ∀ q : ℝ, AnalyticAt ℝ (fun x => Real.rpow (τL x) q) x := fun q =>
    AnalyticAt.comp (g := fun t => Real.rpow t q) (rpow_analyticAt_of_pos hL q) hτL
  have hpU : ∀ q : ℝ, AnalyticAt ℝ (fun x => Real.rpow (uL x) q) x := fun q =>
    AnalyticAt.comp (g := fun t => Real.rpow t q) (rpow_analyticAt_of_pos hu q) huL
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m' => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m' => ?_) (fun jj => ?_) m'
    · refine Fin.addCases (fun m' => ?_) (fun m' => ?_) m'
      · have hm : m' = 0 := Subsingleton.elim _ _
        subst hm
        simp only [annArgsRaw, clockPar, Fin.append_left]
        exact (hB.mul hτL).mul (hpU _)
      · have hm : m' = 0 := Subsingleton.elim _ _
        subst hm
        simp only [annArgsRaw, clockPar, Fin.append_left, Fin.append_right]
        exact hτR.mul (hpL _)
    · simp only [annArgsRaw, clockPar, Fin.append_left, Fin.append_right]
      exact ((hC jj).mul (hpL _)).mul (hpU _)
  · simp only [annArgsRaw, clockPar, Fin.append_right]
    exact hO l

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
variable (m : ℤ) (aq bq : Fin r → ℚ)

/-- Packed short annular arguments at a letter base point. -/
def annArgs (x : Space (lpDim L0 r k + 4)) : ClockPar r k :=
  annArgsRaw m aq bq (rdB L0 r k x) (rdC L0 r k x) (rdO L0 r k x) (rdClockL L0 r k i x)
    (rdStateL L0 r k i x) (rdClockR L0 r k j x)

/-- Letter base points over both charts with positive clocks and left state. -/
def annPosSet : Set (Space (lpDim L0 r k + 4)) :=
  chartSet L0 r k i j ∩
    {x | 0 < rdClockL L0 r k i x ∧ 0 < rdStateL L0 r k i x ∧ 0 < rdClockR L0 r k j x}

theorem annPosSet_open : IsOpen (annPosSet L0 (r := r) (k := k) i j) := by
  have hc1 : ContinuousOn (rdClockL L0 r k i) (chartSet L0 r k i j) := fun x hx =>
    (rdClockL_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (rdStateL L0 r k i) (chartSet L0 r k i j) := fun x hx =>
    (rdStateL_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  have hc3 : ContinuousOn (rdClockR L0 r k j) (chartSet L0 r k i j) := fun x hx =>
    (rdClockR_analytic L0 r k i j hx).continuousAt.continuousWithinAt
  have h1 := hc1.isOpen_inter_preimage (chartSet_open L0 r k i j) (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := hc2.isOpen_inter_preimage (chartSet_open L0 r k i j) (isOpen_Ioi (a := (0 : ℝ)))
  have h3 := hc3.isOpen_inter_preimage (chartSet_open L0 r k i j) (isOpen_Ioi (a := (0 : ℝ)))
  convert (h1.inter h2).inter h3 using 1
  ext x
  simp only [annPosSet, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioi]
  tauto

theorem annArgs_analytic {x : Space (lpDim L0 r k + 4)} (hx : x ∈ annPosSet L0 i j) :
    AnalyticAt ℝ (annArgs L0 i j m aq bq) x :=
  annArgsRaw_analytic m aq bq (rdB_analytic L0 r k x) (fun j' => rdC_analytic L0 r k j' x)
    (fun l => rdO_analytic L0 r k l x) (rdClockL_analytic L0 r k i j hx.1)
    (rdStateL_analytic L0 r k i j hx.1) (rdClockR_analytic L0 r k i j hx.1) hx.2.1 hx.2.2.1

variable (op : BoundedAnalyticOperation (1 + 1 + r + k))

/-- The admitted base of a short annular letter. -/
def annBase : Set (Space (lpDim L0 r k + 4)) :=
  annPosSet L0 i j ∩ {x | annArgs L0 i j m aq bq x ∈ ball op.center op.radius}

theorem annBase_open : IsOpen (annBase L0 i j m aq bq op) := by
  have hc : ContinuousOn (annArgs L0 i j m aq bq (k := k)) (annPosSet L0 i j) := fun x hx =>
    (annArgs_analytic L0 i j m aq bq hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (annPosSet_open L0 i j) isOpen_ball

/-- The mismatch of a short annular letter: proposed state ratio minus the
transfer. -/
def annMismatch (x : Space (lpDim L0 r k + 4)) : ℝ :=
  rdStateR L0 r k j x * (rdStateL L0 r k i x)⁻¹ - op.value (annArgs L0 i j m aq bq x)

theorem annMismatch_analytic :
    AnalyticOnNhd ℝ (annMismatch L0 i j m aq bq op) (annBase L0 i j m aq bq op) := by
  intro x hx
  have hb : annArgs L0 i j m aq bq x ∈ ball op.center (2 * op.radius) :=
    ball_subset_ball (by linarith [op.radius_positive]) hx.2
  exact ((rdStateR_analytic L0 r k i j hx.1.1).mul
    ((rdStateL_analytic L0 r k i j hx.1.1).inv hx.1.2.2.1.ne')).sub
    (AnalyticAt.comp (g := op.value) (op.analytic _ hb) (annArgs_analytic L0 i j m aq bq hx.1))

/-- The presentation of a short annular letter. -/
def annPresentation : TerminalPresentation (lpDim L0 r k + 4) 0 where
  kernel := zeroKernel
  arguments := explicitGraph (annBase L0 i j m aq bq op) (annBase_open L0 i j m aq bq op)
    (fun _ => (0 : Space 0)) (fun _ _ => analyticAt_const)
  argument_admissible := fun _ _ => trivial
  outputCoordinate := annMismatch L0 i j m aq bq op
  output_analytic := annMismatch_analytic L0 i j m aq bq op
  physicalMismatch := annMismatch L0 i j m aq bq op
  mismatch_analytic := annMismatch_analytic L0 i j m aq bq op
  tied_identity := fun _ _ => by
    show _ = _ - 0
    rw [sub_zero]

end Hilbert16.PowerAnnuli
