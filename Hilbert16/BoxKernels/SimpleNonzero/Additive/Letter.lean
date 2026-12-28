import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Kernel
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.TerminalAnnuli.LogLetter
/-!
# Damped additive letters of a root branch: presentations

A damped additive letter reads, at both proposed endpoints, the factor
argument from the literal charts and the field block, and from it the action,
the invariant `γ`, the profiles and the linear state. It fixes the sign `σ`,
the endpoint carrying the inner action and the input endpoint (the inner one
for `σ = -1`, the outer one for `σ = 1`: the damped direction). Its kernel
arguments are the raw additive arguments of these readings; its output is the
linear state at the output endpoint. Each endpoint argument is restricted to
one ball of a finite cover of the realized arguments on which `σ H₀ > 0`.
Source: 10-terminal.tex:281–330.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The data of a damped additive letter. -/
structure NzAddData (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) where
  σ : ℝ
  hσ : σ = -1 ∨ σ = 1
  lowLeft : Bool
  fwd : Bool
  dir : (σ = -1 ∧ fwd = lowLeft) ∨ (σ = 1 ∧ fwd = !lowLeft)
  ω0 : Space N.factor.ordinaryCount
  hω0 : ∃ x ∈ Fm.supp,
    ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2
  M : AddRoom (nonzeroAddSpec Fm hlam σ hσ ω0 hω0)
  cL : Space (N.factor.ordinaryCount + N.profiles.count + 1)
  cR : Space (N.factor.ordinaryCount + N.profiles.count + 1)
  ρL : ℝ
  ρR : ℝ
  ρL_pos : 0 < ρL
  ρR_pos : 0 < ρR
  ballL : ball cL (2 * ρL) ⊆ Fm.dom
  ballR : ball cR (2 * ρR) ⊆ Fm.dom
  sign_L : ∀ w ∈ ball cL (2 * ρL), 0 < σ * Fm.base w
  sign_R : ∀ w ∈ ball cR (2 * ρR), 0 < σ * Fm.base w

namespace NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzAddData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

local notation "LP" => Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)

/-- Logarithmic clocks and chart states at the two endpoints. -/
def lgL (x : LP) : ℝ := Real.log (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)
def lgR (x : LP) : ℝ := Real.log (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x)
def zL (x : LP) : ℝ := rdStateL L0 N.profiles.count N.factor.ordinaryCount i x
def zR (x : LP) : ℝ := rdStateR L0 N.profiles.count N.factor.ordinaryCount j x

/-- The endpoint factor arguments. -/
def argL (x : LP) : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  zArgLg N (rdC L0 _ _ x) (rdO L0 _ _ x) (lgL L0 i x) (zL L0 i x)
def argR (x : LP) : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  zArgLg N (rdC L0 _ _ x) (rdO L0 _ _ x) (lgR L0 j x) (zR L0 j x)

/-- The kernel arguments. -/
def kargs (x : LP) : Space (addDim (N.profiles.count + 1) N.factor.ordinaryCount) :=
  nzKargs Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
    (if G.lowLeft then lgL L0 i x else lgR L0 j x) (if G.lowLeft then zL L0 i x else zR L0 j x)
    (if G.lowLeft then lgR L0 j x else lgL L0 i x) (if G.lowLeft then zR L0 j x else zL L0 i x)
    (if G.fwd then lgL L0 i x else lgR L0 j x) (if G.fwd then zL L0 i x else zR L0 j x)

/-- The output: the linear state at the output endpoint. -/
def output (x : LP) : ℝ :=
  Fm.lin (if G.fwd then argR L0 j x else argL L0 i x)

/-- The actions at the inner and outer endpoints and the outer value. -/
def actLo (x : LP) : ℝ :=
  nzAct Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
    (if G.lowLeft then lgL L0 i x else lgR L0 j x) (if G.lowLeft then zL L0 i x else zR L0 j x)
def actHi (x : LP) : ℝ :=
  nzAct Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
    (if G.lowLeft then lgR L0 j x else lgL L0 i x) (if G.lowLeft then zR L0 j x else zL L0 i x)
def outerVal (x : LP) : ℝ :=
  nzOuter Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
    (if G.lowLeft then lgL L0 i x else lgR L0 j x) (if G.lowLeft then zL L0 i x else zR L0 j x)
    (if G.lowLeft then lgR L0 j x else lgL L0 i x) (if G.lowLeft then zR L0 j x else zL L0 i x)

/-- Both endpoint arguments in their balls and a positive amplitude. -/
def pre : Set LP :=
  posChartSet L0 i j ∩ {x | argL L0 i x ∈ ball G.cL G.ρL ∩ Fm.suppDom ∧
    argR L0 j x ∈ ball G.cR G.ρR ∧ 0 < rdB L0 N.profiles.count N.factor.ordinaryCount x}

theorem argL_analytic {x : LP} (hx : x ∈ posChartSet L0 i j) : AnalyticAt ℝ (argL L0 i) x :=
  zArgLg_analytic' (fun jj => rdC_analytic L0 _ _ jj x) (fun l => rdO_analytic L0 _ _ l x)
    ((analyticAt_log hx.2.1).comp (rdClockL_analytic L0 _ _ i j hx.1))
    (rdStateL_analytic L0 _ _ i j hx.1)

theorem argR_analytic {x : LP} (hx : x ∈ posChartSet L0 i j) : AnalyticAt ℝ (argR L0 j) x :=
  zArgLg_analytic' (fun jj => rdC_analytic L0 _ _ jj x) (fun l => rdO_analytic L0 _ _ l x)
    ((analyticAt_log hx.2.2).comp (rdClockR_analytic L0 _ _ i j hx.1))
    (rdStateR_analytic L0 _ _ i j hx.1)

theorem pre_open : IsOpen (G.pre L0 i j) := by
  have hL : ContinuousOn (argL L0 i) (posChartSet L0 (r := N.profiles.count)
      (k := N.factor.ordinaryCount) i j) := fun x hx =>
    (argL_analytic L0 i j hx).continuousAt.continuousWithinAt
  have hR : ContinuousOn (argR L0 j) (posChartSet L0 (r := N.profiles.count)
      (k := N.factor.ordinaryCount) i j) := fun x hx =>
    (argR_analytic L0 i j hx).continuousAt.continuousWithinAt
  have h1 := hL.isOpen_inter_preimage (posChartSet_open L0 i j)
    ((isOpen_ball (x := G.cL) (ε := G.ρL)).inter Fm.suppDom_open)
  have h2 := hR.isOpen_inter_preimage (posChartSet_open L0 i j) (isOpen_ball (x := G.cR) (ε := G.ρR))
  have h3 : IsOpen {x : LP | 0 < rdB L0 N.profiles.count N.factor.ordinaryCount x} :=
    isOpen_lt continuous_const (continuous_apply _)
  convert (h1.inter h2).inter h3 using 1
  ext x
  simp only [pre, mem_inter_iff, mem_ofPred_eq, mem_preimage]
  tauto

theorem argL_dom {x : LP} (hx : x ∈ G.pre L0 i j) : argL L0 i x ∈ Fm.dom :=
  G.ballL (ball_subset_ball (by linarith [G.ρL_pos]) hx.2.1.1)

theorem argR_dom {x : LP} (hx : x ∈ G.pre L0 i j) : argR L0 j x ∈ Fm.dom :=
  G.ballR (ball_subset_ball (by linarith [G.ρR_pos]) hx.2.2.1)

/-- The action is positive at an endpoint whose argument has `σ H₀ > 0`. -/
theorem nzAct_pos {B : ℝ} (hB : 0 < B) {C : Space N.profiles.count}
    {O : Space N.factor.ordinaryCount} {lg z : ℝ} (hd : zArgLg N C O lg z ∈ Fm.dom)
    (hs : 0 < G.σ * Fm.base (zArgLg N C O lg z)) : 0 < nzAct Fm G.σ B C O lg z := by
  unfold nzAct
  have := Fm.shift_pos _ hd
  exact mul_pos (mul_pos hB hs) (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos this _))

theorem signL {x : LP} (hx : x ∈ G.pre L0 i j) : 0 < G.σ * Fm.base (argL L0 i x) :=
  G.sign_L _ (ball_subset_ball (by linarith [G.ρL_pos]) hx.2.1.1)

theorem signR {x : LP} (hx : x ∈ G.pre L0 i j) : 0 < G.σ * Fm.base (argR L0 j x) :=
  G.sign_R _ (ball_subset_ball (by linarith [G.ρR_pos]) hx.2.2.1)

theorem actLo_pos {x : LP} (hx : x ∈ G.pre L0 i j) : 0 < G.actLo L0 i j x := by
  unfold actLo
  cases G.lowLeft
  · exact G.nzAct_pos hx.2.2.2 (G.argR_dom L0 i j hx) (G.signR L0 i j hx)
  · exact G.nzAct_pos hx.2.2.2 (G.argL_dom L0 i j hx) (G.signL L0 i j hx)

theorem actHi_pos {x : LP} (hx : x ∈ G.pre L0 i j) : 0 < G.actHi L0 i j x := by
  unfold actHi
  cases G.lowLeft
  · exact G.nzAct_pos hx.2.2.2 (G.argL_dom L0 i j hx) (G.signL L0 i j hx)
  · exact G.nzAct_pos hx.2.2.2 (G.argR_dom L0 i j hx) (G.signR L0 i j hx)

/-- Points with the outer ratio `Q / p` within `1/2` of `1`. -/
def ratioSet : Set LP :=
  G.pre L0 i j ∩ {x | |G.outerVal L0 i j x / G.actHi L0 i j x - 1| < 1 / 2}

/-- The readings of both ends are analytic on the endpoint balls. -/
theorem ends_analytic {x : LP} (hx : x ∈ G.pre L0 i j) (b : Bool) :
    AnalyticAt ℝ (fun x => if b then lgL L0 i x else lgR L0 j x) x ∧
      AnalyticAt ℝ (fun x => if b then zL L0 i x else zR L0 j x) x ∧
      zArgLg N (rdC L0 _ _ x) (rdO L0 _ _ x) (if b then lgL L0 i x else lgR L0 j x)
        (if b then zL L0 i x else zR L0 j x) ∈ Fm.dom := by
  cases b
  · exact ⟨(analyticAt_log hx.1.2.2).comp (rdClockR_analytic L0 _ _ i j hx.1.1),
      rdStateR_analytic L0 _ _ i j hx.1.1, G.argR_dom L0 i j hx⟩
  · exact ⟨(analyticAt_log hx.1.2.1).comp (rdClockL_analytic L0 _ _ i j hx.1.1),
      rdStateL_analytic L0 _ _ i j hx.1.1, G.argL_dom L0 i j hx⟩

theorem actHi_analytic {x : LP} (hx : x ∈ G.pre L0 i j) : AnalyticAt ℝ (G.actHi L0 i j) x := by
  obtain ⟨h1, h2, h3⟩ := G.ends_analytic L0 i j hx (!G.lowLeft)
  have e : G.actHi L0 i j = fun x => nzAct Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
      (if !G.lowLeft then lgL L0 i x else lgR L0 j x)
      (if !G.lowLeft then zL L0 i x else zR L0 j x) := by
    funext x; unfold actHi; cases G.lowLeft <;> rfl
  rw [e]
  exact nzAct_analytic Fm G.σ (rdB_analytic L0 _ _ x) (fun jj => rdC_analytic L0 _ _ jj x)
    (fun l => rdO_analytic L0 _ _ l x) h1 h2 h3

theorem outerVal_analytic {x : LP} (hx : x ∈ G.pre L0 i j) :
    AnalyticAt ℝ (G.outerVal L0 i j) x := by
  obtain ⟨h1, h2, h3⟩ := G.ends_analytic L0 i j hx G.lowLeft
  obtain ⟨h4, h5, h6⟩ := G.ends_analytic L0 i j hx (!G.lowLeft)
  have e : G.outerVal L0 i j = fun x => nzOuter Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x)
      (rdO L0 _ _ x)
      (if G.lowLeft then lgL L0 i x else lgR L0 j x) (if G.lowLeft then zL L0 i x else zR L0 j x)
      (if !G.lowLeft then lgL L0 i x else lgR L0 j x)
      (if !G.lowLeft then zL L0 i x else zR L0 j x) := by
    funext x; unfold outerVal; cases G.lowLeft <;> rfl
  rw [e]
  exact nzOuter_analytic Fm G.σ (rdB_analytic L0 _ _ x) (fun jj => rdC_analytic L0 _ _ jj x)
    (fun l => rdO_analytic L0 _ _ l x) h1 h2 h4 h5 h3 h6

theorem ratioSet_open : IsOpen (G.ratioSet L0 i j) := by
  have hc : ContinuousOn (fun x => G.outerVal L0 i j x / G.actHi L0 i j x) (G.pre L0 i j) :=
    fun x hx => ((G.outerVal_analytic L0 i j hx).div (G.actHi_analytic L0 i j hx)
      (G.actHi_pos L0 i j hx).ne').continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage (G.pre_open L0 i j) (isOpen_ball (x := (1 : ℝ)) (ε := 1 / 2))
  convert h using 1
  ext x
  simp only [ratioSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_ball, Real.dist_eq]

theorem kargs_analytic {x : LP} (hx : x ∈ G.ratioSet L0 i j) :
    AnalyticAt ℝ (G.kargs L0 i j) x := by
  have hp := hx.1
  obtain ⟨h1, h2, h3⟩ := G.ends_analytic L0 i j hp G.lowLeft
  obtain ⟨h4, h5, h6⟩ := G.ends_analytic L0 i j hp (!G.lowLeft)
  obtain ⟨h7, h8, h9⟩ := G.ends_analytic L0 i j hp G.fwd
  have hlo := G.actLo_pos L0 i j hp
  have hhi := G.actHi_pos L0 i j hp
  have hrat : 0 < G.outerVal L0 i j x / G.actHi L0 i j x := by
    have : |G.outerVal L0 i j x / G.actHi L0 i j x - 1| < 1 / 2 := hx.2
    rw [abs_lt] at this
    linarith [this.1]
  have e : G.kargs L0 i j = fun x => nzKargs Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
      (if G.lowLeft then lgL L0 i x else lgR L0 j x) (if G.lowLeft then zL L0 i x else zR L0 j x)
      (if !G.lowLeft then lgL L0 i x else lgR L0 j x)
      (if !G.lowLeft then zL L0 i x else zR L0 j x)
      (if G.fwd then lgL L0 i x else lgR L0 j x) (if G.fwd then zL L0 i x else zR L0 j x) := by
    funext x; unfold kargs; cases G.lowLeft <;> rfl
  have eLo : G.actLo L0 i j x = nzAct Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
      (if G.lowLeft then lgL L0 i x else lgR L0 j x)
      (if G.lowLeft then zL L0 i x else zR L0 j x) := rfl
  have eHi : G.actHi L0 i j x = nzAct Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
      (if !G.lowLeft then lgL L0 i x else lgR L0 j x)
      (if !G.lowLeft then zL L0 i x else zR L0 j x) := by
    unfold actHi; cases G.lowLeft <;> rfl
  have eQ : G.outerVal L0 i j x = nzOuter Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
      (if G.lowLeft then lgL L0 i x else lgR L0 j x) (if G.lowLeft then zL L0 i x else zR L0 j x)
      (if !G.lowLeft then lgL L0 i x else lgR L0 j x)
      (if !G.lowLeft then zL L0 i x else zR L0 j x) := by
    unfold outerVal; cases G.lowLeft <;> rfl
  rw [e]
  rw [eLo] at hlo
  rw [eHi] at hhi
  rw [eQ, eHi] at hrat
  exact nzKargs_analytic Fm G.σ (rdB_analytic L0 _ _ x) (fun jj => rdC_analytic L0 _ _ jj x)
    (fun l => rdO_analytic L0 _ _ l x) h1 h2 h4 h5 h7 h8 h3 h6 h9 hlo.ne' hhi.ne' hrat

theorem output_analytic {x : LP} (hx : x ∈ G.pre L0 i j) : AnalyticAt ℝ (G.output L0 i j) x := by
  unfold output
  cases G.fwd
  · exact (Fm.lin_analytic _ (G.argL_dom L0 i j hx)).comp (argL_analytic L0 i j hx.1)
  · exact (Fm.lin_analytic _ (G.argR_dom L0 i j hx)).comp (argR_analytic L0 i j hx.1)

/-- The admitted base of a damped additive letter. -/
def base : Set LP := G.ratioSet L0 i j ∩ {x | G.kargs L0 i j x ∈ G.M.domain}

theorem base_open : IsOpen (G.base L0 i j) := by
  have hc : ContinuousOn (G.kargs L0 i j) (G.ratioSet L0 i j) := fun x hx =>
    (G.kargs_analytic L0 i j hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (G.ratioSet_open L0 i j) G.M.domain_open

/-- The mismatch of a damped additive letter. -/
def mismatch (x : LP) : ℝ := G.output L0 i j x - G.M.kernel.transfer (G.kargs L0 i j x)

/-- The presentation of a damped additive letter. -/
def presentation : TerminalPresentation (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)
    (addDim (N.profiles.count + 1) N.factor.ordinaryCount) where
  kernel := G.M.kernel
  arguments := explicitGraph (G.base L0 i j) (G.base_open L0 i j) (G.kargs L0 i j)
    (fun _ hx => G.kargs_analytic L0 i j hx.1)
  argument_admissible := fun _ hx => hx.2
  outputCoordinate := G.output L0 i j
  output_analytic := fun x hx => G.output_analytic L0 i j hx.1.1
  physicalMismatch := G.mismatch L0 i j
  mismatch_analytic := fun x hx =>
    (G.output_analytic L0 i j hx.1.1).sub
      ((G.M.transfer_analytic _ hx.2).comp (G.kargs_analytic L0 i j hx.1))
  tied_identity := fun _ _ => rfl

end NzAddData

end Hilbert16.BoxKernels
