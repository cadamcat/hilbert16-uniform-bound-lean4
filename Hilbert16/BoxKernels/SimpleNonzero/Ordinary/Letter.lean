import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Room
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.StableKernel
/-!
# Ordinary letters of a root branch: presentations

An ordinary letter reads the same endpoint data as a stable letter. Its
kernel is the passage flow of an ordinary room of an explicit stable spec,
restricted to a ball whose double lies in the room; its kernel arguments are
the length `S = Q - q`, the input state and the parameters `(ω, χ, δ, M)`; its
output is the linear state at the output endpoint.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The data of an ordinary letter. -/
structure NzOrdData (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) where
  σ : ℝ
  hσ : σ = -1 ∨ σ = 1
  rev : Bool
  hrev : (σ = -1 ∧ rev = false) ∨ (σ = 1 ∧ rev = true)
  lowLeft : Bool
  fwd : Bool
  dir : (σ = -1 ∧ fwd = lowLeft) ∨ (σ = 1 ∧ fwd = !lowLeft)
  C : StCenter Fm hlam
  M : OrdRoom Fm hlam rev C
  c₀ : Space (StDim N + 1 + 1)
  r₀ : ℝ
  r₀_pos : 0 < r₀
  ball₀ : ball c₀ (2 * r₀) ⊆ M.domain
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

namespace NzOrdData

open NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzOrdData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

local notation "LP" => Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)

theorem closedBall₀ : closedBall G.c₀ G.r₀ ⊆ G.M.domain :=
  (closedBall_subset_ball (by linarith [G.r₀_pos])).trans G.ball₀

/-- The kernel: the passage flow of the room on the ball. -/
def kernel : ScalarKernel (StDim N + 1 + 1) :=
  G.M.flow.kernelOnBall (stableKernel (nzStableSpec Fm hlam G.rev G.C)).role G.c₀ G.r₀ G.r₀_pos
    G.closedBall₀

/-- The kernel arguments. -/
def kargs (x : LP) : Space (StDim N + 1 + 1) :=
  stKargs Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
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

/-- Points with the outer ratio `Q / p` within `1/2` of `1`, the inner action
below the outer one and a positive length. -/
def ratioSet : Set LP :=
  G.pre L0 i j ∩ {x | |G.outerVal L0 i j x / G.actHi L0 i j x - 1| < 1 / 2 ∧
    G.actLo L0 i j x < G.actHi L0 i j x ∧ 0 < G.outerVal L0 i j x - G.actLo L0 i j x}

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

theorem actLo_analytic {x : LP} (hx : x ∈ G.pre L0 i j) : AnalyticAt ℝ (G.actLo L0 i j) x := by
  obtain ⟨h1, h2, h3⟩ := G.ends_analytic L0 i j hx G.lowLeft
  exact nzAct_analytic Fm G.σ (rdB_analytic L0 _ _ x) (fun jj => rdC_analytic L0 _ _ jj x)
    (fun l => rdO_analytic L0 _ _ l x) h1 h2 h3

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
  have hlo : ContinuousOn (G.actLo L0 i j) (G.pre L0 i j) :=
    fun x hx => (G.actLo_analytic L0 i j hx).continuousAt.continuousWithinAt
  have hhi : ContinuousOn (G.actHi L0 i j) (G.pre L0 i j) :=
    fun x hx => (G.actHi_analytic L0 i j hx).continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage (G.pre_open L0 i j) (isOpen_ball (x := (1 : ℝ)) (ε := 1 / 2))
  have h' := (hlo.prodMk hhi).isOpen_inter_preimage (G.pre_open L0 i j)
    (isOpen_lt continuous_fst continuous_snd)
  have hQ : ContinuousOn (G.outerVal L0 i j) (G.pre L0 i j) :=
    fun x hx => (G.outerVal_analytic L0 i j hx).continuousAt.continuousWithinAt
  have h'' := (hQ.sub hlo).isOpen_inter_preimage (G.pre_open L0 i j) (isOpen_Ioi (a := (0 : ℝ)))
  convert (h.inter h').inter h'' using 1
  ext x
  simp only [ratioSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_ball, Real.dist_eq]
  tauto

theorem kargs_analytic {x : LP} (hx : x ∈ G.ratioSet L0 i j) :
    AnalyticAt ℝ (G.kargs L0 i j) x := by
  have hp := hx.1
  obtain ⟨h1, h2, h3⟩ := G.ends_analytic L0 i j hp G.lowLeft
  obtain ⟨h4, h5, h6⟩ := G.ends_analytic L0 i j hp (!G.lowLeft)
  obtain ⟨h7, h8, h9⟩ := G.ends_analytic L0 i j hp G.fwd
  have hlo := G.actLo_pos L0 i j hp
  have hhi := G.actHi_pos L0 i j hp
  have hrat : 0 < G.outerVal L0 i j x / G.actHi L0 i j x := by
    have : |G.outerVal L0 i j x / G.actHi L0 i j x - 1| < 1 / 2 := hx.2.1
    rw [abs_lt] at this
    linarith [this.1]
  set K := fun x => nzKargs Fm G.σ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
      (if G.lowLeft then lgL L0 i x else lgR L0 j x) (if G.lowLeft then zL L0 i x else zR L0 j x)
      (if !G.lowLeft then lgL L0 i x else lgR L0 j x)
      (if !G.lowLeft then zL L0 i x else zR L0 j x)
      (if G.fwd then lgL L0 i x else lgR L0 j x) (if G.fwd then zL L0 i x else zR L0 j x) with hK
  have e : G.kargs L0 i j = fun x => stOfAdd (K x) := by
    funext x; unfold kargs stKargs; simp only [hK]; cases G.lowLeft <;> rfl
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
  have hKan : AnalyticAt ℝ K x :=
    nzKargs_analytic Fm G.σ (rdB_analytic L0 _ _ x) (fun jj => rdC_analytic L0 _ _ jj x)
      (fun l => rdO_analytic L0 _ _ l x) h1 h2 h4 h5 h7 h8 h3 h6 h9 hlo.ne' hhi.ne' hrat
  have hin : addInner (K x) ≠ 0 := by
    rw [hK]; unfold nzKargs; rw [(addPoint_blocks _ _ _ _ _ _).1]; exact hlo.ne'
  exact (stOfAdd_analytic hin).comp hKan

theorem output_analytic {x : LP} (hx : x ∈ G.pre L0 i j) : AnalyticAt ℝ (G.output L0 i j) x := by
  unfold output
  cases G.fwd
  · exact (Fm.lin_analytic _ (G.argL_dom L0 i j hx)).comp (argL_analytic L0 i j hx.1)
  · exact (Fm.lin_analytic _ (G.argR_dom L0 i j hx)).comp (argR_analytic L0 i j hx.1)

/-- The admitted base of an ordinary letter. -/
def base : Set LP := G.ratioSet L0 i j ∩ {x | G.kargs L0 i j x ∈ G.kernel.domain}

theorem base_open : IsOpen (G.base L0 i j) := by
  have hc : ContinuousOn (G.kargs L0 i j) (G.ratioSet L0 i j) := fun x hx =>
    (G.kargs_analytic L0 i j hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (G.ratioSet_open L0 i j) G.kernel.domain_open

/-- The mismatch of an ordinary letter. -/
def mismatch (x : LP) : ℝ := G.output L0 i j x - G.kernel.transfer (G.kargs L0 i j x)

/-- The presentation of an ordinary letter. -/
def presentation : TerminalPresentation (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)
    (StDim N + 1 + 1) where
  kernel := G.kernel
  arguments := explicitGraph (G.base L0 i j) (G.base_open L0 i j) (G.kargs L0 i j)
    (fun _ hx => G.kargs_analytic L0 i j hx.1)
  argument_admissible := fun _ hx => hx.2
  outputCoordinate := G.output L0 i j
  output_analytic := fun x hx => G.output_analytic L0 i j hx.1.1
  physicalMismatch := G.mismatch L0 i j
  mismatch_analytic := fun x hx =>
    (G.output_analytic L0 i j hx.1.1).sub
      ((G.kernel.transfer_analytic _ hx.2).comp (G.kargs_analytic L0 i j hx.1))
  tied_identity := fun _ _ => rfl

end NzOrdData

end Hilbert16.BoxKernels
