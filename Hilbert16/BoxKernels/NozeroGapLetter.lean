import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystemWitness
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ExplicitGraph
import Hilbert16.BoxKernels.NozeroSubarcGerm
import Hilbert16.BoxKernels.OrdinaryLiteral
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalModels.EndpointFirstIntegral
import Hilbert16.TerminalModels.LiteralArithmetic
/-!
# An ordinary letter for one scalar chart gap

On a ball of proposed endpoints, the transverse chart gap of a scalar subarc
is a nonvanishing analytic multiple of the physical flow mismatch. That
function is the mismatch of an ordinary zero-displacement letter: the output
is one bounded analytic operation, and each endpoint coordinate keeps a
square margin.
Source: 10-terminal.tex:64–80,764–844; 11-counting.tex:315–430.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs
open Hilbert16.MatchingSystems Hilbert16.TerminalModels.Literal
open Set Metric Filter
open scoped Topology

/-! ## The zero-displacement presentation of one analytic gap -/

def gapArgumentGraph (e : Space 4) (ρ : ℝ) : RegularGraph 4 0 :=
  explicitArgumentGraph (ball e ρ) isOpen_ball (fun _ => (0 : Space 0)) analyticOnNhd_const

def gapBranch (φ : Space 4 → ℝ) : Space 4 → Space 1 :=
  fun x _ => φ x

theorem gapBranch_analytic {e : Space 4} {ρ : ℝ} {φ : Space 4 → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball e ρ)) : AnalyticOnNhd ℝ (gapBranch φ) (ball e ρ) := by
  rw [analyticOnNhd_pi_iff]
  intro j
  fin_cases j
  simpa [gapBranch] using hφ

def gapGraph (e : Space 4) (ρ : ℝ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e ρ)) : RegularGraph 4 1 :=
  explicitArgumentGraph (ball e ρ) isOpen_ball (gapBranch φ) (gapBranch_analytic hφ)

def gapPresentation (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) : TerminalPresentation 4 0 where
  kernel := zeroDisplacementKernel
  arguments := gapArgumentGraph e ρ
  argument_admissible := fun _ _ => trivial
  outputCoordinate := φ
  output_analytic := hφ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))
  physicalMismatch := φ
  mismatch_analytic := hφ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))
  tied_identity := by
    intro x _hx
    simp [zeroDisplacementKernel]

@[simp] theorem gapPresentation_kernel (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (φ : Space 4 → ℝ) (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    (gapPresentation e ρ hρ φ hφ).kernel = zeroDisplacementKernel := rfl

@[simp] theorem gapPresentation_mismatch (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (φ : Space 4 → ℝ) (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    (gapPresentation e ρ hρ φ hφ).physicalMismatch = φ := rfl

/-! ## Literal equation of the gap -/

def gapOperation (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) : BoundedAnalyticOperation 4 where
  center := e
  radius := ρ
  radius_positive := hρ
  value := φ
  analytic := hφ

def gapOutputExpr : EmptyTerminalExpression (0 + (4 + 1)) :=
  .coordinate (extraSlot (0 : Fin 1))

def gapValueExpr (op : BoundedAnalyticOperation 4) :
    EmptyTerminalExpression (0 + (4 + 1)) :=
  .analytic 4 op fun j => .coordinate (chartSlot (p := 0) (aux := 1) j)

def gapGraphExpr (op : BoundedAnalyticOperation 4) :
    EmptyTerminalExpression (0 + (4 + 1)) :=
  sub gapOutputExpr (gapValueExpr op)

def gapSystemExpr (op : BoundedAnalyticOperation 4) :
    Fin 2 → EmptyTerminalExpression (0 + (4 + 1)) :=
  Fin.append (fun _ : Fin 1 => gapOutputExpr) (fun _ : Fin 1 => gapGraphExpr op)

theorem fin_two_zero : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := by
  apply Fin.ext
  simp

theorem fin_two_one : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := by
  apply Fin.ext
  simp

def gapMarginExpr (e : Space 4) (ρ : ℝ) (j : Fin 4) :
    EmptyTerminalExpression (0 + (4 + 1)) :=
  squareMarginExpr (.coordinate (chartSlot (p := 0) (aux := 1) j)) (e j) ρ

theorem gapMarginExpr_regular (e : Space 4) (ρ : ℝ) (j : Fin 4)
    (z : Space (0 + (4 + 1))) : (gapMarginExpr e ρ j).RegularAt z := by
  rw [gapMarginExpr]
  exact squareMarginExpr_regular _ _ _ z (by simp [TerminalExpression.RegularAt])

theorem gapMargin_continuous (e : Space 4) (ρ : ℝ) (j : Fin 4) :
    Continuous fun z : Space (0 + (4 + 1)) => (gapMarginExpr e ρ j).eval z :=
  (AnalyticOnNhd.continuous fun z _ =>
    TerminalExpression.analyticAt_eval _ (gapMarginExpr_regular e ρ j z))

def gapDomain (e : Space 4) (ρ : ℝ) : Set (Space (0 + (4 + 1))) :=
  {z | chartPoint z ∈ ball e ρ}

theorem gapDomain_open (e : Space 4) (ρ : ℝ) : IsOpen (gapDomain e ρ) :=
  isOpen_ball.preimage (chartPoint_continuous (p := 0) (aux := 1))

theorem gapDomain_iff_margins (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (z : Space (0 + (4 + 1))) :
    z ∈ gapDomain e ρ ↔ ∀ j : Fin 4, 0 < (gapMarginExpr e ρ j).eval z := by
  have hmem : z ∈ gapDomain e ρ ↔ chartPoint z ∈ ball e ρ := by
    simp [gapDomain]
  rw [hmem, mem_ball_iff_coordinate_square_margins _ _ _ hρ]
  constructor
  · intro h j
    rw [gapMarginExpr, squareMarginExpr_eval, TerminalExpression.eval]
    simpa [chartPoint] using h j
  · intro h j
    have hj := h j
    rw [gapMarginExpr, squareMarginExpr_eval, TerminalExpression.eval] at hj
    simpa [chartPoint] using hj

theorem gapValueExpr_regular (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (z : Space (0 + (4 + 1)))
    (hz : chartPoint z ∈ ball e ρ) :
    (gapValueExpr (gapOperation e ρ hρ φ hφ)).RegularAt z := by
  rw [gapValueExpr]
  refine ⟨fun j => ?_, ?_⟩
  · simp [TerminalExpression.RegularAt]
  · have hfun : (fun j => z (chartSlot (p := 0) (aux := 1) j)) = chartPoint z := rfl
    simp only [gapOperation, TerminalExpression.eval.eq_def]
    rw [hfun]
    exact hz

theorem gapSystemExpr_regular (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (z : Space (0 + (4 + 1)))
    (hz : z ∈ gapDomain e ρ) (j : Fin 2) :
    (gapSystemExpr (gapOperation e ρ hρ φ hφ) j).RegularAt z := by
  have hball : chartPoint z ∈ ball e ρ := by simpa [gapDomain] using hz
  refine Fin.addCases (m := 1) (n := 1) ?_ ?_ j
  · intro i
    rw [gapSystemExpr, Fin.append_left]
    simp [gapOutputExpr, TerminalExpression.RegularAt]
  · intro i
    rw [gapSystemExpr, Fin.append_right, gapGraphExpr, regular_sub]
    exact ⟨by simp [gapOutputExpr, TerminalExpression.RegularAt],
      gapValueExpr_regular e ρ hρ φ hφ z hball⟩

def gapOpenSystem (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) : OpenSystem 0 (4 + 1) (1 + 1) where
  domain := gapDomain e ρ
  domain_open := gapDomain_open e ρ
  equation := fun z j => (gapSystemExpr (gapOperation e ρ hρ φ hφ) j).eval z
  equation_analytic := by
    intro z hz
    refine AnalyticAt.pi fun j => ?_
    exact TerminalExpression.analyticAt_eval _
      (gapSystemExpr_regular e ρ hρ φ hφ z hz j)
  marginCount := 4
  margin := fun j z => (gapMarginExpr e ρ j).eval z
  margin_analytic := by
    intro j z _hz
    exact TerminalExpression.analyticAt_eval _ (gapMarginExpr_regular e ρ j z)
  margin_positive := by
    intro z hz j
    exact (gapDomain_iff_margins e ρ hρ z).mp hz j
  positive_margin_complete := by
    intro seq b _hseq hlim hmargin
    have hpos : ∀ j, 0 < (gapMarginExpr e ρ j).eval b := by
      intro j
      obtain ⟨c, hc, hbound⟩ := hmargin j
      have hconv := ((gapMargin_continuous e ρ j).continuousAt.tendsto).comp hlim
      exact hc.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hconv
        (Eventually.of_forall hbound))
    exact (gapDomain_iff_margins e ρ hρ b).mpr hpos

def gapTerminalSystem (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    TerminalSystem (gapOpenSystem e ρ hρ φ hφ) where
  callCount := 0
  call := Fin.elim0
  equation := gapSystemExpr (gapOperation e ρ hρ φ hφ)
  margin := gapMarginExpr e ρ
  equation_identity := by
    intro z _hz
    rfl
  margin_identity := by
    intro z _hz j
    rfl
  equation_regular := gapSystemExpr_regular e ρ hρ φ hφ
  margin_regular := fun z _hz j => gapMarginExpr_regular e ρ j z

theorem gap_on_inner (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) : AnalyticOnNhd ℝ φ (ball e ρ) :=
  hφ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))

theorem gapOpen_zero (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space 1) :
    (gapOpenSystem e ρ hρ φ hφ).equation
        (Fin.append parameter (Fin.append endpoint extra)) 0 = extra 0 := by
  simp only [gapOpenSystem, gapSystemExpr]
  rw [fin_two_zero, Fin.append_left]
  simp [gapOutputExpr, TerminalExpression.eval, append_extraSlot]

theorem gapOpen_one (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space 1) :
    (gapOpenSystem e ρ hρ φ hφ).equation
        (Fin.append parameter (Fin.append endpoint extra)) 1 =
      extra 0 - φ (Fin.append parameter endpoint) := by
  have hpoint := chartPoint_nested_append (aux := 1) parameter endpoint extra
  simp only [gapOpenSystem, gapSystemExpr]
  rw [fin_two_one, Fin.append_right, gapGraphExpr, eval_sub]
  have hfun : (fun j => (Fin.append parameter (Fin.append endpoint extra))
      (chartSlot (p := 0) (aux := 1) j)) =
      chartPoint (Fin.append parameter (Fin.append endpoint extra)) := rfl
  simp [gapOutputExpr, gapValueExpr, TerminalExpression.eval, append_extraSlot, gapOperation,
    hfun, hpoint]

theorem gapGraph_coordinate (e : Space 4) (ρ : ℝ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e ρ)) (x : Space 4) (v : Space 1) :
    (gapGraph e ρ φ hφ).equation (Fin.append x v) 0 = v 0 - φ x := by
  simp only [gapGraph, explicitArgumentGraph, explicitArgumentEquation, gapBranch, Pi.sub_apply]
  rw [firstBlock_append, lastBlock_append]

theorem gapLetterEquation_castAdd (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space 1) :
    (gapOpenSystem e ρ hρ φ hφ).equation
        (Fin.append parameter (Fin.append endpoint extra)) (Fin.castAdd 1 (0 : Fin 1)) =
      extra 0 - zeroDisplacementKernel.transfer (fun _ : Fin 0 => 0) := by
  have hL := gapOpen_zero e ρ hρ φ hφ parameter endpoint extra
  rw [fin_two_zero] at hL
  rw [hL]
  simp [zeroDisplacementKernel]

theorem gapLetterEquation_natAdd (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space 1) :
    (gapOpenSystem e ρ hρ φ hφ).equation
        (Fin.append parameter (Fin.append endpoint extra)) (Fin.natAdd 1 (0 : Fin 1)) =
      (gapGraph e ρ φ (gap_on_inner e ρ hρ φ hφ)).equation
        (Fin.append (Fin.append parameter endpoint) extra) 0 := by
  have hL := gapOpen_one e ρ hρ φ hφ parameter endpoint extra
  rw [fin_two_one] at hL
  rw [hL]
  exact (gapGraph_coordinate e ρ φ (gap_on_inner e ρ hρ φ hφ)
    (Fin.append parameter endpoint) extra).symm

def gapLetterSystem (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    TerminalLetterSystem (gapPresentation e ρ hρ φ hφ) where
  auxiliary := 1
  graph := gapGraph e ρ φ (gap_on_inner e ρ hρ φ hφ)
  base := rfl
  argumentSlot := Fin.castAddEmb 1
  outputSlot := 0
  argument_identity := by
    intro x _hx
    funext j
    exact Fin.elim0 j
  output_identity := by
    intro x _hx
    simp [gapGraph, explicitArgumentGraph, gapBranch, gapPresentation]
  system := gapOpenSystem e ρ hρ φ hφ
  terminal := gapTerminalSystem e ρ hρ φ hφ
  domain_graph := by
    intro parameter endpoint extra hz
    have hchart := chartPoint_nested_append (aux := 1) parameter endpoint extra
    have hfirst := firstBlock_append (Fin.append parameter endpoint) extra
    change chartPoint (Fin.append parameter (Fin.append endpoint extra)) ∈ ball e ρ at hz
    rw [hchart] at hz
    change firstBlockCLM 4 1 (Fin.append (Fin.append parameter endpoint) extra) ∈ ball e ρ
    rw [hfirst]
    exact hz
  kernel_admissible := by
    intro _parameter _endpoint _extra _hz
    trivial
  graph_points := by
    intro parameter endpoint hx
    have hchart := chartPoint_nested_append (aux := 1) parameter endpoint
      ((gapGraph e ρ φ (gap_on_inner e ρ hρ φ hφ)).branch (Fin.append parameter endpoint))
    change chartPoint (Fin.append parameter (Fin.append endpoint _)) ∈ ball e ρ
    rw [hchart]
    exact hx
  equations := by
    intro parameter endpoint extra _hz
    funext t
    refine Fin.addCases (m := 1) (n := 1) ?_ ?_ t
    · intro q
      have hq : q = (0 : Fin 1) := Subsingleton.elim _ _
      subst hq
      rw [gapLetterEquation_castAdd e ρ hρ φ hφ parameter endpoint extra, Fin.append_left]
      simp [gapPresentation_kernel, zeroDisplacementKernel]
    · intro k
      have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
      subst hk
      rw [gapLetterEquation_natAdd e ρ hρ φ hφ parameter endpoint extra, Fin.append_right]

def gapLetter (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) : TerminalLetter where
  parameterCount := 0
  argumentCount := 0
  parameter := fun _ => 0
  presentation := gapPresentation e ρ hρ φ hφ
  certificate := .ordinary zeroDisplacementExtension
  expressionSystem := gapLetterSystem e ρ hρ φ hφ

@[simp] theorem gapLetter_parameter (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (φ : Space 4 → ℝ) (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    (gapLetter e ρ hρ φ hφ).parameter = fun _ => 0 := rfl

@[simp] theorem gapLetter_mismatch (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (φ : Space 4 → ℝ) (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    (gapLetter e ρ hρ φ hφ).presentation.physicalMismatch = φ := rfl

theorem append_zero_left (p : Space 0) (x : Space 4) : Fin.append p x = x := by
  ext i
  fin_cases i <;> simp [Fin.append, Fin.addCases]

/-- Every scalar subarc is a terminal subarc of an ordinary letter whose
mismatch is the transverse chart gap.
Source: 09-subdivision.tex:78–105; 10-terminal.tex:764–844. -/
theorem exists_scalar_subarc_terminal_subarc
    {d a : ℕ} {A : PolynomialFieldFamily d a} (P : ScalarIdentityPiece A)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (subarc : ScalarSubarc P V curve start finish) :
    ∃ L : TerminalLetter, Nonempty (TerminalSubarc L V curve start finish) := by
  obtain ⟨G, hduration, hfollows, clock, room, hopen, he, hsub, factor, hfactor, hnonzero,
      hchart⟩ := exists_scalar_subarc_hit_factor P V curve start finish subarc
  let e := endpointPair (curve start) (curve finish)
  let φ : Space 4 → ℝ := fun x =>
    chartRead P (A.parameter V) clock (rightEndpoint x) -
      chartRead P (A.parameter V) clock (G.flow x (G.time x))
  have hmis : AnalyticOnNhd ℝ G.mismatch room :=
    (endpoint_mismatch_analytic G).mono hsub
  have hprod : AnalyticOnNhd ℝ (fun x => factor x * G.mismatch x) room :=
    hfactor.mul hmis
  have hφroom : AnalyticOnNhd ℝ φ room :=
    AnalyticOnNhd.congr hopen hprod fun x hx => (hchart x hx).symm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen e he
  have hρ : 0 < ε / 2 := half_pos hε
  let ρ : ℝ := ε / 2
  have htwo : 2 * ρ = ε := by ring
  have hinner : ball e (2 * ρ) ⊆ room := by simpa [ρ, htwo] using hball
  have hhalf : ball e ρ ⊆ ball e (2 * ρ) := ball_subset_ball (by linarith : ρ ≤ 2 * ρ)
  have hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ)) := hφroom.mono hinner
  let L := gapLetter e ρ hρ φ hφ
  refine ⟨L, ⟨{
    flow := G
    duration := hduration
    follows := hfollows
    tied := {
      room := ball e ρ
      room_open := isOpen_ball
      contains := mem_ball_self hρ
      flow_room := fun x hx => hsub (hinner (hhalf hx))
      argument_room := fun x hx => by
        unfold L
        simp only [gapLetter, gapPresentation, gapArgumentGraph, explicitArgumentGraph]
        rw [append_zero_left]
        exact hx
      factor := factor
      factor_analytic := hfactor.mono fun x hx => hinner (hhalf hx)
      factor_nonzero := fun x hx => hnonzero x (hinner (hhalf hx))
      identity := fun x hx => by
        have hxroom : x ∈ room := hinner (hhalf hx)
        unfold L
        simp only [gapLetter]
        rw [append_zero_left]
        exact hchart x hxroom } }⟩⟩

#print axioms gapLetter
#print axioms exists_scalar_subarc_terminal_subarc

end Hilbert16.BoxKernels
