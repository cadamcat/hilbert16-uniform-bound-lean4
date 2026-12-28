import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.ChartGapFactorRoom
import Hilbert16.BoxKernels.EndpointGerm
import Hilbert16.BoxKernels.ExplicitGraph
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.GermTransferGap
import Hilbert16.BoxKernels.NozeroGapLetter
import Hilbert16.BoxKernels.OrdinaryLiteral
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalModels.LiteralArithmetic
/-!
# Local scale-free letter at one endpoint pair

On a small ball of proposed endpoints, the scale-free packing and the right
chart state are analytic. Each coordinate is a bounded analytic operation of
those four endpoints, and the kernel transfer is a bounded analytic operation
on a ball about the packed center. The resulting ordinary letter has the
scale-free kernel, and its mismatch is the chart gap. At a mismatch zero that
gap is a nonvanishing analytic multiple of the physical flow mismatch.
Source: 10-terminal.tex:160–173,764–844; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems
open Hilbert16.TerminalModels.Literal
open Set Metric Filter
open scoped Topology

variable {a : ℕ}

/-- Transfer read on a ball contained in the kernel domain. -/
def subsetTransferOperation (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hsub : ball center ρ ⊆ K.domain) : BoundedAnalyticOperation a where
  center := center
  radius := ρ / 2
  radius_positive := half_pos hρ
  value := K.transfer
  analytic := by
    have hr : 2 * (ρ / 2) = ρ := by ring
    rw [hr]
    exact K.transfer_analytic.mono hsub

/-- One coordinate of an analytic endpoint branch, as a bounded operation. -/
def endpointCoordinateOperation (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (j : Fin a) :
    BoundedAnalyticOperation 4 where
  center := e
  radius := ρ
  radius_positive := hρ
  value := fun x => β x j
  analytic := (analyticOnNhd_pi_iff.mp hβ) j

/-- The output coordinate of an analytic endpoint branch. -/
def endpointOutputOperation (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) : BoundedAnalyticOperation 4 where
  center := e
  radius := ρ
  radius_positive := hρ
  value := φ
  analytic := hφ

def localBranchExpr (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (j : Fin a) :
    EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  .analytic 4 (endpointCoordinateOperation e ρ hρ β hβ j) fun i =>
    .coordinate (chartSlot (p := 0) (aux := a + 1) i)

def localOutputExpr (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  .analytic 4 (endpointOutputOperation e ρ hρ φ hφ) fun i =>
    .coordinate (chartSlot (p := 0) (aux := a + 1) i)

def localCoordExpr (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    Fin (a + 1) → EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  Fin.snoc (fun j => localBranchExpr e ρ hρ β hβ j) (localOutputExpr e ρ hρ φ hφ)

def localSnocBranch (β : Space 4 → Space a) (φ : Space 4 → ℝ) : Space 4 → Space (a + 1) :=
  fun x => Fin.snoc (β x) (φ x)

theorem localBranchExpr_eval (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space (a + 1)) (j : Fin a) :
    (localBranchExpr e ρ hρ β hβ j).eval
        (Fin.append parameter (Fin.append endpoint extra)) = β endpoint j := by
  have hpoint := chartPoint_nested_append (aux := a + 1) parameter endpoint extra
  simp only [localBranchExpr, endpointCoordinateOperation, TerminalExpression.eval]
  have hcoords : (fun i => (Fin.append parameter (Fin.append endpoint extra))
      (chartSlot (p := 0) (aux := a + 1) i)) =
      chartPoint (Fin.append parameter (Fin.append endpoint extra)) := rfl
  rw [hcoords, hpoint, append_zero_left]

theorem localOutputExpr_eval (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space (a + 1)) :
    (localOutputExpr e ρ hρ φ hφ).eval
        (Fin.append parameter (Fin.append endpoint extra)) = φ endpoint := by
  have hpoint := chartPoint_nested_append (aux := a + 1) parameter endpoint extra
  simp only [localOutputExpr, endpointOutputOperation, TerminalExpression.eval]
  have hcoords : (fun i => (Fin.append parameter (Fin.append endpoint extra))
      (chartSlot (p := 0) (aux := a + 1) i)) =
      chartPoint (Fin.append parameter (Fin.append endpoint extra)) := rfl
  rw [hcoords, hpoint, append_zero_left]

theorem localCoordExpr_eval (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space (a + 1)) (k : Fin (a + 1)) :
    (localCoordExpr e ρ hρ β hβ φ hφ k).eval
        (Fin.append parameter (Fin.append endpoint extra)) =
      localSnocBranch β φ endpoint k := by
  refine Fin.lastCases ?_ ?_ k
  · rw [localCoordExpr, Fin.snoc_last, localOutputExpr_eval]
    simp [localSnocBranch, Fin.snoc_last]
  · intro j
    rw [localCoordExpr, Fin.snoc_castSucc, localBranchExpr_eval]
    simp [localSnocBranch, Fin.snoc_castSucc]

theorem localBranchExpr_regular (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (z : Space (0 + (4 + (a + 1))))
    (hz : chartPoint z ∈ ball e ρ) (j : Fin a) :
    (localBranchExpr e ρ hρ β hβ j).RegularAt z := by
  rw [localBranchExpr]
  refine ⟨fun _ => by simp [TerminalExpression.RegularAt], ?_⟩
  have hcoords : (fun i => z (chartSlot (p := 0) (aux := a + 1) i)) = chartPoint z := rfl
  simpa [endpointCoordinateOperation, TerminalExpression.eval, hcoords] using hz

theorem localOutputExpr_regular (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (z : Space (0 + (4 + (a + 1))))
    (hz : chartPoint z ∈ ball e ρ) : (localOutputExpr e ρ hρ φ hφ).RegularAt z := by
  rw [localOutputExpr]
  refine ⟨fun _ => by simp [TerminalExpression.RegularAt], ?_⟩
  have hcoords : (fun i => z (chartSlot (p := 0) (aux := a + 1) i)) = chartPoint z := rfl
  simpa [endpointOutputOperation, TerminalExpression.eval, hcoords] using hz

theorem localCoordExpr_regular (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (z : Space (0 + (4 + (a + 1))))
    (hz : chartPoint z ∈ ball e ρ) (k : Fin (a + 1)) :
    (localCoordExpr e ρ hρ β hβ φ hφ k).RegularAt z := by
  refine Fin.lastCases ?_ ?_ k
  · rw [localCoordExpr, Fin.snoc_last]
    exact localOutputExpr_regular e ρ hρ φ hφ z hz
  · intro j
    rw [localCoordExpr, Fin.snoc_castSucc]
    exact localBranchExpr_regular e ρ hρ β hβ z hz j

def localGraphExpr (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (k : Fin (a + 1)) :
    EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  sub (.coordinate (extraSlot (p := 0) k)) (localCoordExpr e ρ hρ β hβ φ hφ k)

theorem localGraphExpr_eval (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space (a + 1)) (k : Fin (a + 1)) :
    (localGraphExpr e ρ hρ β hβ φ hφ k).eval
        (Fin.append parameter (Fin.append endpoint extra)) =
      extra k - localSnocBranch β φ endpoint k := by
  simp only [localGraphExpr, eval_sub, TerminalExpression.eval, append_extraSlot]
  rw [localCoordExpr_eval]

def localMismatchExpr (K : ScalarKernel a) (center : Space a) (ρ : ℝ) (hρ : 0 < ρ)
    (hsub : ball center ρ ⊆ K.domain) : EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  sub (.coordinate (extraSlot (p := 0) (Fin.last a)))
    (.analytic a (subsetTransferOperation K center ρ hρ hsub) fun j =>
      .coordinate (extraSlot (p := 0) (Fin.castAdd 1 j)))

theorem localMismatchExpr_eval (K : ScalarKernel a) (center : Space a) (ρ : ℝ) (hρ : 0 < ρ)
    (hsub : ball center ρ ⊆ K.domain) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space (a + 1)) :
    (localMismatchExpr K center ρ hρ hsub).eval
        (Fin.append parameter (Fin.append endpoint extra)) =
      extra (Fin.last a) - K.transfer (fun j => extra (Fin.castAdd 1 j)) := by
  simp [localMismatchExpr, eval_sub, subsetTransferOperation, TerminalExpression.eval,
    append_extraSlot, sub_eq_add_neg]

theorem localMismatchExpr_regular (K : ScalarKernel a) (center : Space a) (ρ : ℝ) (hρ : 0 < ρ)
    (hsub : ball center ρ ⊆ K.domain) (z : Space (0 + (4 + (a + 1))))
    (hz : slotMap z ∈ ball center (ρ / 2)) :
    (localMismatchExpr K center ρ hρ hsub).RegularAt z := by
  rw [localMismatchExpr, regular_sub]
  refine ⟨by simp [TerminalExpression.RegularAt], ?_⟩
  simp only [TerminalExpression.RegularAt]
  refine ⟨fun _ => by simp, ?_⟩
  have hslot : slotMap z = fun j => z (extraSlot (p := 0) (Fin.castAdd 1 j)) := rfl
  rw [hslot] at hz
  simpa [subsetTransferOperation, TerminalExpression.eval] using hz

theorem localGraphExpr_regular (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (z : Space (0 + (4 + (a + 1))))
    (hz : chartPoint z ∈ ball e ρ) (k : Fin (a + 1)) :
    (localGraphExpr e ρ hρ β hβ φ hφ k).RegularAt z := by
  rw [localGraphExpr, regular_sub]
  exact ⟨by simp [TerminalExpression.RegularAt], localCoordExpr_regular e ρ hρ β hβ φ hφ z hz k⟩

def localSystemExpr (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    Fin (1 + (a + 1)) → EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  Fin.append (fun _ : Fin 1 => localMismatchExpr K center ρK hρK hsub)
    (fun k => localGraphExpr e ρ hρ β hβ φ hφ k)

def localChartMargin (e : Space 4) (ρ : ℝ) (j : Fin 4) :
    EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  squareMarginExpr (.coordinate (chartSlot (p := 0) (aux := a + 1) j)) (e j) ρ

def localSlotMargin (center : Space a) (ρ : ℝ) (j : Fin a) :
    EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  squareMarginExpr (.coordinate (extraSlot (p := 0) (Fin.castAdd 1 j))) (center j) (ρ / 2)

def localMarginExpr (e : Space 4) (ρ : ℝ) (center : Space a) (ρK : ℝ) :
    Fin (4 + a) → EmptyTerminalExpression (0 + (4 + (a + 1))) :=
  Fin.append (fun j => localChartMargin (a := a) e ρ j) (fun j => localSlotMargin center ρK j)

theorem localMarginExpr_regular (e : Space 4) (ρ : ℝ) (center : Space a) (ρK : ℝ)
    (z : Space (0 + (4 + (a + 1)))) (j : Fin (4 + a)) :
    (localMarginExpr e ρ center ρK j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro q
    simp only [localMarginExpr, Fin.append_left, localChartMargin]
    exact squareMarginExpr_regular _ _ _ z (by simp [TerminalExpression.RegularAt])
  · intro q
    simp only [localMarginExpr, Fin.append_right, localSlotMargin]
    exact squareMarginExpr_regular _ _ _ z (by simp [TerminalExpression.RegularAt])

theorem localMarginExpr_continuous (e : Space 4) (ρ : ℝ) (center : Space a) (ρK : ℝ)
    (j : Fin (4 + a)) :
    Continuous fun z : Space (0 + (4 + (a + 1))) => (localMarginExpr e ρ center ρK j).eval z :=
  (AnalyticOnNhd.continuous fun z _ =>
    Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (localMarginExpr_regular e ρ center ρK z j))

def localLetterDomain (e : Space 4) (ρ : ℝ) (center : Space a) (ρK : ℝ) :
    Set (Space (0 + (4 + (a + 1)))) :=
  {z | chartPoint z ∈ ball e ρ ∧ slotMap z ∈ ball center (ρK / 2)}

theorem localLetterDomain_open (e : Space 4) (ρ : ℝ) (center : Space a) (ρK : ℝ) :
    IsOpen (localLetterDomain e ρ center ρK) := by
  have hEq : localLetterDomain e ρ center ρK =
      (chartPoint ⁻¹' ball e ρ) ∩ (slotMap ⁻¹' ball center (ρK / 2)) := by
    ext z
    simp [localLetterDomain]
  rw [hEq]
  exact (isOpen_ball.preimage (chartPoint_continuous (p := 0) (aux := a + 1))).inter
    (isOpen_ball.preimage (slotMap_continuous (p := 0)))

theorem mem_localLetterDomain_iff (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (center : Space a)
    (ρK : ℝ) (hρK : 0 < ρK) (z : Space (0 + (4 + (a + 1)))) :
    z ∈ localLetterDomain e ρ center ρK ↔
      ∀ j : Fin (4 + a), 0 < (localMarginExpr e ρ center ρK j).eval z := by
  have hhalf : 0 < ρK / 2 := half_pos hρK
  constructor
  · intro hz j
    refine Fin.addCases ?_ ?_ j
    · intro q
      rw [localMarginExpr, Fin.append_left, localChartMargin, squareMarginExpr_eval]
      have hball := (mem_ball_iff_coordinate_square_margins _ _ _ hρ).mp hz.1 q
      simpa [chartPoint, TerminalExpression.eval] using hball
    · intro q
      rw [localMarginExpr, Fin.append_right, localSlotMargin, squareMarginExpr_eval]
      have hball := (mem_ball_iff_coordinate_square_margins _ _ _ hhalf).mp hz.2 q
      simpa [slotMap, TerminalExpression.eval] using hball
  · intro h
    constructor
    · apply (mem_ball_iff_coordinate_square_margins _ _ _ hρ).mpr
      intro q
      have hq := h (Fin.castAdd a q)
      rw [localMarginExpr, Fin.append_left, localChartMargin, squareMarginExpr_eval] at hq
      simpa [chartPoint, TerminalExpression.eval] using hq
    · apply (mem_ball_iff_coordinate_square_margins _ _ _ hhalf).mpr
      intro q
      have hq := h (Fin.natAdd 4 q)
      rw [localMarginExpr, Fin.append_right, localSlotMargin, squareMarginExpr_eval] at hq
      simpa [slotMap, TerminalExpression.eval] using hq

theorem localSystemExpr_regular (K : ScalarKernel a) (center : Space a) (ρK : ℝ)
    (hρK : 0 < ρK) (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (z : Space (0 + (4 + (a + 1))))
    (hz : z ∈ localLetterDomain e ρ center ρK) (j : Fin (1 + (a + 1))) :
    (localSystemExpr K center ρK hρK hsub e ρ hρ β hβ φ hφ j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro q
    have hq : q = (0 : Fin 1) := Subsingleton.elim q 0
    subst hq
    simp only [localSystemExpr, Fin.append_left]
    exact localMismatchExpr_regular K center ρK hρK hsub z hz.2
  · intro k
    simp only [localSystemExpr, Fin.append_right]
    exact localGraphExpr_regular e ρ hρ β hβ φ hφ z hz.1 k

def localOpenSystem (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    OpenSystem 0 (4 + (a + 1)) (1 + (a + 1)) where
  domain := localLetterDomain e ρ center ρK
  domain_open := localLetterDomain_open e ρ center ρK
  equation := fun z j => (localSystemExpr K center ρK hρK hsub e ρ hρ β hβ φ hφ j).eval z
  equation_analytic := by
    intro z hz
    refine AnalyticAt.pi fun j => ?_
    exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (localSystemExpr_regular K center ρK hρK hsub e ρ hρ β hβ φ hφ z hz j)
  marginCount := 4 + a
  margin := fun j z => (localMarginExpr e ρ center ρK j).eval z
  margin_analytic := by
    intro j z _hz
    exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (localMarginExpr_regular e ρ center ρK z j)
  margin_positive := by
    intro z hz j
    exact (mem_localLetterDomain_iff e ρ hρ center ρK hρK z).mp hz j
  positive_margin_complete := by
    intro seq b _hseq hlim hmargin
    have hpos : ∀ j, 0 < (localMarginExpr e ρ center ρK j).eval b := by
      intro j
      obtain ⟨c, hc, hbound⟩ := hmargin j
      have hconv :=
        ((localMarginExpr_continuous e ρ center ρK j).continuousAt.tendsto).comp hlim
      exact hc.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hconv
        (Eventually.of_forall hbound))
    exact (mem_localLetterDomain_iff e ρ hρ center ρK hρK b).mpr hpos

def localTerminalSystem (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    TerminalSystem (localOpenSystem K center ρK hρK hsub e ρ hρ β hβ φ hφ) where
  callCount := 0
  call := Fin.elim0
  equation := localSystemExpr K center ρK hρK hsub e ρ hρ β hβ φ hφ
  margin := localMarginExpr e ρ center ρK
  equation_identity := by intro _ _; rfl
  margin_identity := by intro _ _ _; rfl
  equation_regular := localSystemExpr_regular K center ρK hρK hsub e ρ hρ β hβ φ hφ
  margin_regular := fun z _ j => localMarginExpr_regular e ρ center ρK z j

theorem localSnocBranch_analytic (e : Space 4) (ρ : ℝ) (_hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) :
    AnalyticOnNhd ℝ (localSnocBranch β φ) (ball e (2 * ρ)) := by
  rw [analyticOnNhd_pi_iff]
  intro k
  refine Fin.lastCases ?_ ?_ k
  · have hfun : (fun x => localSnocBranch β φ x (Fin.last a)) = φ := by
      funext x
      simp [localSnocBranch, Fin.snoc_last]
    rw [hfun]
    exact hφ
  · intro j
    have hfun : (fun x => localSnocBranch β φ x j.castSucc) = fun x => β x j := by
      funext x
      simp [localSnocBranch, Fin.snoc_castSucc]
    rw [hfun]
    exact (analyticOnNhd_pi_iff.mp hβ) j

def localSnocGraph (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) : RegularGraph 4 (a + 1) :=
  explicitArgumentGraph (ball e ρ) isOpen_ball (localSnocBranch β φ)
    ((localSnocBranch_analytic e ρ hρ β hβ φ hφ).mono
      (ball_subset_ball (by linarith : ρ ≤ 2 * ρ)))

theorem localGraphExpr_equation (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space (a + 1)) (k : Fin (a + 1)) :
    (localGraphExpr e ρ hρ β hβ φ hφ k).eval
        (Fin.append parameter (Fin.append endpoint extra)) =
      (localSnocGraph e ρ hρ β hβ φ hφ).equation
        (Fin.append (Fin.append parameter endpoint) extra) k := by
  rw [localGraphExpr_eval]
  have happend : Fin.append parameter endpoint = endpoint := append_zero_left parameter endpoint
  simp only [localSnocGraph, explicitArgumentGraph, explicitArgumentEquation, Pi.sub_apply]
  rw [firstBlock_append, lastBlock_append, happend]

/-- The half-radius presentation of one local scale-free branch. -/
def localScaleFreePresentation (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ)))
    (himage : ∀ y ∈ ball e (2 * ρ), β y ∈ ball center (ρK / 2)) :
    TerminalPresentation 4 a where
  kernel := K
  arguments := explicitArgumentGraph (ball e ρ) isOpen_ball β
    (hβ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ)))
  argument_admissible := by
    intro x hx
    exact hsub (ball_subset_ball (by linarith : ρK / 2 ≤ ρK)
      (himage x (ball_subset_ball (by linarith : ρ ≤ 2 * ρ) hx)))
  outputCoordinate := φ
  output_analytic := hφ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))
  physicalMismatch := fun x => φ x - K.transfer (β x)
  mismatch_analytic := by
    have hhalfsub : ball center (ρK / 2) ⊆ K.domain :=
      (ball_subset_ball (by linarith : ρK / 2 ≤ ρK)).trans hsub
    have htr : AnalyticOnNhd ℝ K.transfer (ball center (ρK / 2)) :=
      K.transfer_analytic.mono hhalfsub
    have hbranch : AnalyticOnNhd ℝ β (ball e ρ) :=
      hβ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))
    have hcomp : AnalyticOnNhd ℝ (fun x => K.transfer (β x)) (ball e ρ) := by
      simpa only [Function.comp_def] using htr.comp hbranch fun x hx =>
        himage x (ball_subset_ball (by linarith : ρ ≤ 2 * ρ) hx)
    exact (hφ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))).sub hcomp
  tied_identity := by
    intro _ _
    rfl

@[simp] theorem localScaleFreePresentation_mismatch (K : ScalarKernel a) (center : Space a)
    (ρK : ℝ) (hρK : 0 < ρK) (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ)
    (hρ : 0 < ρ) (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ)))
    (φ : Space 4 → ℝ) (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ)))
    (himage : ∀ y ∈ ball e (2 * ρ), β y ∈ ball center (ρK / 2)) (x : Space 4) :
    (localScaleFreePresentation K center ρK hρK hsub e ρ hρ β hβ φ hφ himage).physicalMismatch
        x = φ x - K.transfer (β x) := rfl

theorem localSystem_castAdd (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space (a + 1)) :
    (localOpenSystem K center ρK hρK hsub e ρ hρ β hβ φ hφ).equation
        (Fin.append parameter (Fin.append endpoint extra))
        (Fin.castAdd (a + 1) (0 : Fin 1)) =
      extra (Fin.last a) - K.transfer (fun j => extra (Fin.castAdd 1 j)) := by
  simp only [localOpenSystem, localSystemExpr, Fin.append_left]
  exact localMismatchExpr_eval K center ρK hρK hsub parameter endpoint extra

theorem localSystem_natAdd (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ))) (parameter : Space 0) (endpoint : Space 4)
    (extra : Space (a + 1)) (k : Fin (a + 1)) :
    (localOpenSystem K center ρK hρK hsub e ρ hρ β hβ φ hφ).equation
        (Fin.append parameter (Fin.append endpoint extra)) (Fin.natAdd 1 k) =
      (localSnocGraph e ρ hρ β hβ φ hφ).equation
        (Fin.append (Fin.append parameter endpoint) extra) k := by
  simp only [localOpenSystem, localSystemExpr, Fin.append_right]
  exact localGraphExpr_equation e ρ hρ β hβ φ hφ parameter endpoint extra k

def localScaleFreeLetterSystem (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ)))
    (himage : ∀ y ∈ ball e (2 * ρ), β y ∈ ball center (ρK / 2)) :
    TerminalLetterSystem
      (localScaleFreePresentation K center ρK hρK hsub e ρ hρ β hβ φ hφ himage) where
  auxiliary := a + 1
  graph := localSnocGraph e ρ hρ β hβ φ hφ
  base := rfl
  argumentSlot := ordinaryArgumentSlot a
  outputSlot := Fin.last a
  argument_identity := by
    intro x _hx
    funext j
    simp [localSnocGraph, explicitArgumentGraph, localSnocBranch, localScaleFreePresentation,
      ordinaryArgumentSlot_apply, castAdd_one_castSucc, Fin.snoc_castSucc]
  output_identity := by
    intro x _hx
    simp [localSnocGraph, explicitArgumentGraph, localSnocBranch, Fin.snoc_last,
      localScaleFreePresentation]
  system := localOpenSystem K center ρK hρK hsub e ρ hρ β hβ φ hφ
  terminal := localTerminalSystem K center ρK hρK hsub e ρ hρ β hβ φ hφ
  domain_graph := by
    intro parameter endpoint extra hz
    have hchart := chartPoint_nested_append (aux := a + 1) parameter endpoint extra
    rw [append_zero_left] at hchart
    change Hilbert16.Graphs.firstBlockCLM 4 (a + 1)
        (Fin.append (Fin.append parameter endpoint) extra) ∈ ball e ρ
    rw [firstBlock_append, append_zero_left, ← hchart]
    exact hz.1
  kernel_admissible := by
    intro parameter endpoint extra hz
    have hslot : (fun j => extra (ordinaryArgumentSlot a j)) =
        slotMap (Fin.append parameter (Fin.append endpoint extra)) := by
      funext j
      simp [ordinaryArgumentSlot_apply, slotMap_nested_append]
    rw [localScaleFreePresentation, hslot]
    exact hsub (ball_subset_ball (by linarith : ρK / 2 ≤ ρK) hz.2)
  graph_points := by
    intro parameter endpoint hx
    let extra : Space (a + 1) :=
      localSnocBranch β φ (Fin.append parameter endpoint)
    change chartPoint (Fin.append parameter (Fin.append endpoint extra)) ∈ ball e ρ ∧
      slotMap (Fin.append parameter (Fin.append endpoint extra)) ∈ ball center (ρK / 2)
    have hchart := chartPoint_nested_append (aux := a + 1) parameter endpoint extra
    refine ⟨?_, ?_⟩
    · rw [hchart]
      exact hx
    · rw [slotMap_nested_append]
      have happend : Fin.append parameter endpoint = endpoint :=
        append_zero_left parameter endpoint
      have hproj : (fun j => extra (Fin.castAdd 1 j)) = β endpoint := by
        funext j
        simp [extra, localSnocBranch, happend, castAdd_one_castSucc, Fin.snoc_castSucc]
      rw [hproj]
      exact himage endpoint (ball_subset_ball (by linarith : ρ ≤ 2 * ρ)
        (by rw [← happend]; exact hx))
  equations := by
    intro parameter endpoint extra _hz
    funext t
    refine Fin.addCases (m := 1) (n := a + 1) ?_ ?_ t
    · intro q
      have hq : q = (0 : Fin 1) := Subsingleton.elim q 0
      subst hq
      rw [localSystem_castAdd]
      rfl
    · intro k
      rw [localSystem_natAdd, Fin.append_right]

/-- Ordinary letter whose branch is one local scale-free endpoint packing. -/
def localScaleFreeLetter (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (extension : OrdinaryKernelExtension K)
    (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ) (β : Space 4 → Space a)
    (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ)))
    (himage : ∀ y ∈ ball e (2 * ρ), β y ∈ ball center (ρK / 2)) : TerminalLetter where
  parameterCount := 0
  argumentCount := a
  parameter := fun _ => 0
  presentation := localScaleFreePresentation K center ρK hρK hsub e ρ hρ β hβ φ hφ himage
  certificate := .ordinary extension
  expressionSystem := localScaleFreeLetterSystem K center ρK hρK hsub e ρ hρ β hβ φ hφ himage

variable {d aF : ℕ} {A : PolynomialFieldFamily d aF}

/-- A mismatch zero of a scale-free chart is a tied endpoint of the local
ordinary letter built from that chart's kernel. -/
theorem exists_local_scale_free_letter_tied_identity
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hpow : N.clockPower = 0) (p : Space aF)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hleftFlow : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room,
      leftEndpoint e₁ = leftEndpoint e₂ → ∀ t, G.flow e₁ t = G.flow e₂ t)
    (hp : A.field p = V) (hzero : G.mismatch e = 0)
    (hleft : Fin.append p (planeCoordinates (leftEndpoint e)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint e)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (extension : OrdinaryKernelExtension K)
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input = fun x =>
      x (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2))))
    (hdom : endpointScaledArgument N p e ∈ K.domain)
    (hnear : ∀ᶠ y in 𝓝 e,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointScaledArgument N p y ∈ K.domain) :
    ∃ L : TerminalLetter, Nonempty (TiedEndpointIdentity L V e G) := by
  obtain ⟨room₀, hopen₀, he₀, hstay₀, u, hu, hid, hnz⟩ :=
    endpoint_chart_gap_factor_room N hpow p G hleftFlow hp G.contains hzero hleft hright K
      hfield hinput hdom hnear
  let β : Space 4 → Space ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1) :=
    endpointScaledArgument N p
  let φ : Space 4 → ℝ := endpointChartState (P := P) p rightEndpoint
  have hβat : AnalyticAt ℝ β e := endpointScaledArgument_analytic N p hleft hright
  have hφat : AnalyticAt ℝ φ e :=
    endpointChartState_analytic p rightEndpoint (rightEndpoint_analytic e) hright
  obtain ⟨rβ, hrβ, hβball⟩ := hβat.exists_ball_analyticOnNhd
  obtain ⟨rφ, hrφ, hφball⟩ := hφat.exists_ball_analyticOnNhd
  obtain ⟨ρK, hρK, hkernel⟩ := Metric.mem_nhds_iff.mp (K.domain_open.mem_nhds hdom)
  have hhalfK : 0 < ρK / 2 := half_pos hρK
  have hstayArg : ∀ᶠ y in 𝓝 e, β y ∈ ball (β e) (ρK / 2) :=
    hβat.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self hhalfK))
  obtain ⟨εArg, hεArg, hArgSub⟩ := Metric.mem_nhds_iff.mp hstayArg
  let W : Set (Space 4) := ball e rβ ∩ ball e rφ ∩ ball e εArg ∩ room₀
  have hWopen : IsOpen W :=
    ((isOpen_ball.inter isOpen_ball).inter isOpen_ball).inter hopen₀
  have heW : e ∈ W :=
    ⟨⟨⟨mem_ball_self hrβ, mem_ball_self hrφ⟩, mem_ball_self hεArg⟩, he₀⟩
  obtain ⟨ε0, hε0, hWsub⟩ := Metric.isOpen_iff.mp hWopen e heW
  have hρ : 0 < ε0 / 2 := half_pos hε0
  let ρ : ℝ := ε0 / 2
  have htwo : 2 * ρ = ε0 := by simp only [ρ]; ring
  have hinner : ball e (2 * ρ) ⊆ W := by simpa [htwo] using hWsub
  have hle : ρ ≤ 2 * ρ := by linarith
  have hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ)) :=
    hβball.mono fun y hy => (hinner hy).1.1.1
  have hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ)) :=
    hφball.mono fun y hy => (hinner hy).1.1.2
  have himage : ∀ y ∈ ball e (2 * ρ), β y ∈ ball (β e) (ρK / 2) :=
    fun y hy => hArgSub (hinner hy).1.2
  let L := localScaleFreeLetter K (β e) ρK hρK hkernel extension e ρ hρ β hβ φ hφ himage
  have hsmall : ball e ρ ⊆ ball e (2 * ρ) := ball_subset_ball hle
  refine ⟨L, ⟨{
    room := ball e ρ
    room_open := isOpen_ball
    contains := mem_ball_self hρ
    flow_room := fun y hy => (hstay₀ y ((hinner (hsmall hy)).2)).1
    argument_room := by
      intro y hy
      unfold L
      simp only [localScaleFreeLetter, localScaleFreePresentation, explicitArgumentGraph,
        append_zero_left]
      exact hy
    factor := u
    factor_analytic := hu.mono fun y hy => (hinner (hsmall hy)).2
    factor_nonzero := fun y hy => hnz y ((hinner (hsmall hy)).2)
    identity := by
      intro y hy
      have hy0 : y ∈ room₀ := (hinner (hsmall hy)).2
      unfold L β φ
      simp only [localScaleFreeLetter, localScaleFreePresentation_mismatch, append_zero_left]
      change endpointChartGap N p K y = u y * G.mismatch y
      simpa [mul_comm] using hid y hy0
  }⟩⟩

#print axioms exists_local_scale_free_letter_tied_identity

end Hilbert16.BoxKernels
