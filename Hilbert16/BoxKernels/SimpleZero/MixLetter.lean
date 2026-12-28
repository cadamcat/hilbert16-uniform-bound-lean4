import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixedPath
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Damped mixed letters of a linearized zero-exponent box: presentations

A damped mixed letter reads, at both proposed endpoints, the factor argument
`(ω, X, z)` from the literal charts and the field block, the clock
`θ = log τ + H / b̄`, the profiles `Y_j = b_j exp(r_j θ)` and the linear state
`ψ`. In its orientation `κ` and its direction (input at the left endpoint or
at the right endpoint), the kernel arguments are the damped mixed point of the
passage; the output is the linear state at the output endpoint. Each endpoint
argument is restricted to one ball of a finite cover of the realized
arguments, inside the reading domain.
Source: 10-terminal.tex:220–252.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The factor argument from a field block and a chart clock and state. -/
def zArgAt (N : TerminalBoxForm P ε) (C : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (τ z : ℝ) :
    Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  mkArg O (fun j => C j * Real.exp ((N.profiles.clockPower j : ℝ) * Real.log τ)) z

/-- The clock `log τ + H / b̄` at a factor argument. -/
def thetaOf (Fm : SimpleZeroForm N) (τ : ℝ)
    (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  Real.log τ + Fm.pot w / Fm.bbar w

/-- The profiles `b_j exp(r_j log τ) exp(r_j H / b̄)`. -/
def yOf (Fm : SimpleZeroForm N) (C : Space N.profiles.count) (τ : ℝ)
    (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : Space N.profiles.count :=
  fun j => C j * Real.exp ((N.profiles.clockPower j : ℝ) * Real.log τ) *
    Real.exp ((N.profiles.clockPower j : ℝ) * (Fm.pot w / Fm.bbar w))

variable (N) in
/-- The left endpoint argument of a letter base point. -/
def mixArgL (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i : Fin L0.count)
    (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :
    Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  zArgAt N (rdC L0 _ _ x) (rdO L0 _ _ x) (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)
    (rdStateL L0 N.profiles.count N.factor.ordinaryCount i x)

variable (N) in
/-- The right endpoint argument of a letter base point. -/
def mixArgR (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (j : Fin L0.count)
    (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :
    Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  zArgAt N (rdC L0 _ _ x) (rdO L0 _ _ x) (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x)
    (rdStateR L0 N.profiles.count N.factor.ordinaryCount j x)

/-- The data of a damped mixed letter. -/
structure MixData (Fm : SimpleZeroForm N) where
  κ : ℝ
  κ_sq : κ * κ = 1
  s0 : ℝ
  fwd : Bool
  ω0 : Space N.factor.ordinaryCount
  hω0 : ∃ x ∈ Fm.supp,
    ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4
  M : DampedRoom (simpleZeroSpec Fm κ ω0 hω0)
  cL : Space (N.factor.ordinaryCount + N.profiles.count + 1)
  cR : Space (N.factor.ordinaryCount + N.profiles.count + 1)
  ρL : ℝ
  ρR : ℝ
  ρL_pos : 0 < ρL
  ρR_pos : 0 < ρR
  ballL : ball cL (2 * ρL) ⊆ Fm.dom
  ballR : ball cR (2 * ρR) ⊆ Fm.dom
  damp_L : ∀ w ∈ ball cL (2 * ρL), κ * Fm.bbar w < 0
  damp_R : ∀ w ∈ ball cR (2 * ρR), κ * Fm.bbar w < 0
  sign_L : ∀ w ∈ ball cL (2 * ρL), s0 * Fm.bbar w = |Fm.bbar w|
  sign_R : ∀ w ∈ ball cR (2 * ρR), s0 * Fm.bbar w = |Fm.bbar w|

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)


/-- The input and output arguments and clocks of the letter's direction. -/
def argIn (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  if G.fwd then mixArgL N L0 i x else mixArgR N L0 j x
def argOut (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  if G.fwd then mixArgR N L0 j x else mixArgL N L0 i x
def tauIn (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : ℝ :=
  if G.fwd then rdClockL L0 N.profiles.count N.factor.ordinaryCount i x else rdClockR L0 N.profiles.count N.factor.ordinaryCount j x
def tauOut (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : ℝ :=
  if G.fwd then rdClockR L0 N.profiles.count N.factor.ordinaryCount j x else rdClockL L0 N.profiles.count N.factor.ordinaryCount i x

/-- The clock length `κ (θ_out - θ_in)`. -/
def lenOf (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : ℝ :=
  G.κ * (thetaOf Fm (G.tauOut L0 i j x) (G.argOut L0 i j x) -
    thetaOf Fm (G.tauIn L0 i j x) (G.argIn L0 i j x))

/-- The kernel arguments. -/
def kargs (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :
    Space (1 + (1 + (N.profiles.count + (N.profiles.count + (1 + N.factor.ordinaryCount))))) :=
  zeroMixedPoint N G.κ (G.lenOf L0 i j x)
    (rdB L0 N.profiles.count N.factor.ordinaryCount x * G.s0 * Fm.bbar (G.argIn L0 i j x) * G.lenOf L0 i j x)
    (yOf Fm (rdC L0 N.profiles.count N.factor.ordinaryCount x) (G.tauIn L0 i j x) (G.argIn L0 i j x))
    (yOf Fm (rdC L0 N.profiles.count N.factor.ordinaryCount x) (G.tauOut L0 i j x) (G.argOut L0 i j x))
    (Fm.lin (G.argIn L0 i j x)) (rdO L0 N.profiles.count N.factor.ordinaryCount x)

/-- The output: the linear state at the output endpoint. -/
def output (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : ℝ := Fm.lin (G.argOut L0 i j x)

/-- Both endpoint arguments in their balls. -/
def ballSet : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :=
  posChartSet L0 i j ∩ ({x | mixArgL N L0 i x ∈ ball G.cL G.ρL ∩ Fm.suppDom} ∩
    {x | mixArgR N L0 j x ∈ ball G.cR G.ρR})

theorem zArgAt_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount} {τ z : X → ℝ} {x : X}
    (hC : ∀ j, AnalyticAt ℝ (fun x => C x j) x) (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x)
    (hτ : AnalyticAt ℝ τ x) (hτ0 : 0 < τ x) (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun x => zArgAt N (C x) (O x) (τ x) (z x)) x := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [zArgAt, mkArg, Fin.append_left]; exact hO l
    · simp only [zArgAt, mkArg, Fin.append_left, Fin.append_right]
      exact (hC jj).mul (analyticAt_rexp.comp (analyticAt_const.mul
        ((analyticAt_log hτ0).comp hτ)))
  · simp only [zArgAt, mkArg, Fin.append_right]; exact hz

theorem argL_analytic' {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hx : x ∈ posChartSet L0 i j) :
    AnalyticAt ℝ (mixArgL N L0 i) x :=
  zArgAt_analytic (fun jj => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount jj x) (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
    (rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1) hx.2.1 (rdStateL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1)

theorem argR_analytic' {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hx : x ∈ posChartSet L0 i j) :
    AnalyticAt ℝ (mixArgR N L0 j) x :=
  zArgAt_analytic (fun jj => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount jj x) (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
    (rdClockR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1) hx.2.2 (rdStateR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1)

theorem ballSet_open : IsOpen (G.ballSet L0 i j) := by
  have hL : ContinuousOn (mixArgL N L0 i) (posChartSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j) := fun x hx =>
    (argL_analytic' L0 i j hx).continuousAt.continuousWithinAt
  have hR : ContinuousOn (mixArgR N L0 j) (posChartSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j) := fun x hx =>
    (argR_analytic' L0 i j hx).continuousAt.continuousWithinAt
  have h1 := hL.isOpen_inter_preimage (posChartSet_open L0 i j)
    ((isOpen_ball (x := G.cL) (ε := G.ρL)).inter Fm.suppDom_open)
  have h2 := hR.isOpen_inter_preimage (posChartSet_open L0 i j) (isOpen_ball (x := G.cR) (ε := G.ρR))
  convert h1.inter h2 using 1
  ext x
  simp only [ballSet, mem_inter_iff, mem_setOf_eq, mem_preimage]
  tauto

theorem argL_dom {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hx : x ∈ G.ballSet L0 i j) :
    mixArgL N L0 i x ∈ Fm.dom :=
  G.ballL (ball_subset_ball (by linarith [G.ρL_pos]) hx.2.1.1)

theorem argR_dom {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hx : x ∈ G.ballSet L0 i j) :
    mixArgR N L0 j x ∈ Fm.dom :=
  G.ballR (ball_subset_ball (by linarith [G.ρR_pos]) hx.2.2)

/-- Analyticity of a reading `f ∘ arg` with `f` analytic on the reading domain. -/
theorem read_analytic {f : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ} (hf : AnalyticOnNhd ℝ f Fm.dom)
    {g : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4) → Space (N.factor.ordinaryCount + N.profiles.count + 1)} {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)}
    (hg : AnalyticAt ℝ g x) (hgx : g x ∈ Fm.dom) : AnalyticAt ℝ (fun x => f (g x)) x :=
  (hf _ hgx).comp hg

theorem ratio_analytic {g : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4) → Space (N.factor.ordinaryCount + N.profiles.count + 1)}
    {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hg : AnalyticAt ℝ g x) (hgx : g x ∈ Fm.dom) :
    AnalyticAt ℝ (fun x => Fm.pot (g x) / Fm.bbar (g x)) x :=
  (read_analytic L0 Fm.pot_analytic hg hgx).div (read_analytic L0 Fm.bbar_analytic hg hgx)
    (Fm.bbar_ne _ hgx)

theorem argIn_analytic {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hx : x ∈ G.ballSet L0 i j) :
    AnalyticAt ℝ (G.argIn L0 i j) x ∧ G.argIn L0 i j x ∈ Fm.dom ∧
      AnalyticAt ℝ (G.tauIn L0 i j) x ∧ 0 < G.tauIn L0 i j x := by
  unfold argIn tauIn
  cases G.fwd
  · exact ⟨argR_analytic' L0 i j hx.1, G.argR_dom L0 i j hx,
      rdClockR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1.1, hx.1.2.2⟩
  · exact ⟨argL_analytic' L0 i j hx.1, G.argL_dom L0 i j hx,
      rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1.1, hx.1.2.1⟩

theorem argOut_analytic {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hx : x ∈ G.ballSet L0 i j) :
    AnalyticAt ℝ (G.argOut L0 i j) x ∧ G.argOut L0 i j x ∈ Fm.dom ∧
      AnalyticAt ℝ (G.tauOut L0 i j) x ∧ 0 < G.tauOut L0 i j x := by
  unfold argOut tauOut
  cases G.fwd
  · exact ⟨argL_analytic' L0 i j hx.1, G.argL_dom L0 i j hx,
      rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1.1, hx.1.2.1⟩
  · exact ⟨argR_analytic' L0 i j hx.1, G.argR_dom L0 i j hx,
      rdClockR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1.1, hx.1.2.2⟩

theorem theta_analytic {τ : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4) → ℝ}
    {g : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4) → Space (N.factor.ordinaryCount + N.profiles.count + 1)} {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)}
    (hg : AnalyticAt ℝ g x) (hgx : g x ∈ Fm.dom) (hτ : AnalyticAt ℝ τ x) (hτ0 : 0 < τ x) :
    AnalyticAt ℝ (fun x => thetaOf Fm (τ x) (g x)) x :=
  ((analyticAt_log hτ0).comp hτ).add (ratio_analytic L0 hg hgx)

theorem yOf_analytic {τ : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4) → ℝ}
    {g : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4) → Space (N.factor.ordinaryCount + N.profiles.count + 1)} {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)}
    (hg : AnalyticAt ℝ g x) (hgx : g x ∈ Fm.dom) (hτ : AnalyticAt ℝ τ x) (hτ0 : 0 < τ x) :
    ∀ jj, AnalyticAt ℝ (fun x => yOf Fm (rdC L0 N.profiles.count N.factor.ordinaryCount x) (τ x) (g x) jj) x := fun jj =>
  ((rdC_analytic L0 N.profiles.count N.factor.ordinaryCount jj x).mul (analyticAt_rexp.comp (analyticAt_const.mul
    ((analyticAt_log hτ0).comp hτ)))).mul
    (analyticAt_rexp.comp (analyticAt_const.mul (ratio_analytic L0 hg hgx)))

theorem kargs_analytic {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hx : x ∈ G.ballSet L0 i j) :
    AnalyticAt ℝ (G.kargs L0 i j) x := by
  obtain ⟨hgi, hdi, hti, hti0⟩ := G.argIn_analytic L0 i j hx
  obtain ⟨hgo, hdo, hto, hto0⟩ := G.argOut_analytic L0 i j hx
  have hlen : AnalyticAt ℝ (G.lenOf L0 i j) x :=
    analyticAt_const.mul ((theta_analytic L0 hgo hdo hto hto0).sub
      (theta_analytic L0 hgi hdi hti hti0))
  refine ((mixedEquiv _ _ _).symm.toContinuousLinearMap.analyticAt _).comp ?_
  refine AnalyticAt.prod hlen (AnalyticAt.prod ?_ (AnalyticAt.prod ?_ (AnalyticAt.prod ?_
    (AnalyticAt.prod ?_ ?_))))
  · exact (((rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x).mul analyticAt_const).mul
      (read_analytic L0 Fm.bbar_analytic hgi hdi)).mul hlen
  · refine AnalyticAt.pi fun m => ?_
    simp only [leftAmpK]
    split_ifs
    · exact yOf_analytic L0 hgi hdi hti hti0 m
    · exact analyticAt_const
  · refine AnalyticAt.pi fun m => ?_
    simp only [rightAmpK]
    split_ifs
    · exact analyticAt_const
    · exact yOf_analytic L0 hgo hdo hto hto0 m
  · exact read_analytic L0 Fm.lin_analytic hgi hdi
  · exact AnalyticAt.pi fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x

theorem output_analytic {x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)} (hx : x ∈ G.ballSet L0 i j) :
    AnalyticAt ℝ (G.output L0 i j) x := by
  obtain ⟨hgo, hdo, -, -⟩ := G.argOut_analytic L0 i j hx
  exact read_analytic L0 Fm.lin_analytic hgo hdo

/-- The admitted base of a damped mixed letter. -/
def base : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) :=
  G.ballSet L0 i j ∩ {x | G.kargs L0 i j x ∈ G.M.domain}

theorem base_open : IsOpen (G.base L0 i j) := by
  have hc : ContinuousOn (G.kargs L0 i j) (G.ballSet L0 i j) := fun x hx =>
    (G.kargs_analytic L0 i j hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (G.ballSet_open L0 i j)
    (dampedMixedDomain_open _ G.M.amp G.M.inRad G.M.pSlack)

/-- The mismatch of a damped mixed letter. -/
def mismatch (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) : ℝ :=
  G.output L0 i j x - G.M.kernel.transfer (G.kargs L0 i j x)

/-- The presentation of a damped mixed letter. -/
def presentation : TerminalPresentation (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4) (1 + (1 + (N.profiles.count + (N.profiles.count + (1 + N.factor.ordinaryCount))))) where
  kernel := G.M.kernel
  arguments := explicitGraph (G.base L0 i j) (G.base_open L0 i j) (G.kargs L0 i j)
    (fun _ hx => G.kargs_analytic L0 i j hx.1)
  argument_admissible := fun _ hx => hx.2
  outputCoordinate := G.output L0 i j
  output_analytic := fun x hx => G.output_analytic L0 i j hx.1
  physicalMismatch := G.mismatch L0 i j
  mismatch_analytic := fun x hx =>
    (G.output_analytic L0 i j hx.1).sub
      ((G.M.transfer_analytic _ hx.2).comp (G.kargs_analytic L0 i j hx.1))
  tied_identity := fun _ _ => rfl

end MixData

end Hilbert16.BoxKernels
