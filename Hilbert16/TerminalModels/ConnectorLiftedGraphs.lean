import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalModels.ConnectorCoordinateExpressions
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.ConnectorPresentation
import Hilbert16.TerminalModels.ConnectorPresentations
import Hilbert16.TerminalModels.FieldCoordinates
import Hilbert16.TerminalModels.LiteralArithmetic
import Hilbert16.TerminalModels.VectorTriangularGraphStatement
/-! # Independent signed clock increments in ordinary connector graphs -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems Set
open scoped Topology

def connectorLiftedComponentExpression {D : ℕ} (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (slot : Fin (connectorDimension d + 4) → Fin D) (s : Fin D) :
    Fin (connectorDimension d + 1 + 1) → EmptyTerminalExpression D :=
  Fin.snoc (Fin.snoc
    (connectorCoefficientExpression d horizontal sign slot (.rationalPower s (1 / 2))) (.constant 0))
    (.mul (Literal.sub (connectorClockExpression d (!horizontal) slot true)
      (connectorClockExpression d (!horizontal) slot false)) (.inv (.rationalPower s (1 / 2))))

def connectorLiftedValues (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4 + 1)) : Space (connectorDimension d + 1 + 1) :=
  fun j => (connectorLiftedComponentExpression d horizontal sign Fin.castSucc (Fin.last _) j).eval x

theorem connectorLiftedComponentExpression_regular {D : ℕ} (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (slot : Fin (connectorDimension d + 4) → Fin D) (s : Fin D)
    (j : Fin (connectorDimension d + 1 + 1)) (z : Space D)
    (hv : connectorVelocity d horizontal (fun k => z (slot k)) ≠ 0) (hs : 0 < z s) :
    (connectorLiftedComponentExpression d horizontal sign slot s j).RegularAt z := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [connectorLiftedComponentExpression, Fin.snoc_last]
    exact ⟨⟨trivial, trivial, trivial⟩, hs, (Real.rpow_pos_of_pos hs _).ne'⟩
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [connectorLiftedComponentExpression, Fin.snoc_last, Fin.snoc_castSucc, TerminalExpression.RegularAt]
    · simp only [connectorLiftedComponentExpression, Fin.snoc_castSucc]
      exact connectorCoefficientExpression_regular d horizontal sign slot (.rationalPower s (1 / 2)) k z hs hv

theorem connectorLiftedComponentExpression_projection {D : ℕ} (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (slot : Fin (connectorDimension d + 4) → Fin D) (s : Fin D)
    (j : Fin (connectorDimension d + 1 + 1)) (z : Space D) :
    (connectorLiftedComponentExpression d horizontal sign slot s j).eval z =
      connectorLiftedValues d horizontal sign (Fin.snoc (fun k => z (slot k)) (z s)) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [connectorLiftedComponentExpression, connectorLiftedValues, TerminalExpression.eval]
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [connectorLiftedComponentExpression, connectorLiftedValues, TerminalExpression.eval]
    · simp [connectorLiftedComponentExpression, connectorLiftedValues, TerminalExpression.eval]

theorem connectorLiftedValues_tied (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) :
    connectorLiftedValues d horizontal sign (Fin.snoc x (sign * connectorDelta d horizontal x)) =
      Fin.snoc (connectorArguments d horizontal sign x) (connectorOutput d horizontal sign x) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [connectorLiftedValues, connectorLiftedComponentExpression, connectorOutput,
      connectorRadius, connectorLeftState, TerminalExpression.eval, Real.sqrt_eq_rpow, div_eq_mul_inv]
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [connectorLiftedValues, connectorLiftedComponentExpression, connectorArguments, TerminalExpression.eval]
    · simp [connectorLiftedValues, connectorLiftedComponentExpression, connectorArguments,
        connectorRadius, TerminalExpression.eval, Real.sqrt_eq_rpow]

def connectorStageDomain (d : ℕ) (horizontal : Bool) : Set (Space (connectorDimension d + 4 + 1)) :=
  {x | 0 < x (Fin.last _) ∧ connectorVelocity d horizontal (Fin.init x) ≠ 0}

theorem connectorStageDomain_open (d : ℕ) (horizontal : Bool) : IsOpen (connectorStageDomain d horizontal) := by
  have hlast : Continuous (fun x : Space (connectorDimension d + 4 + 1) => x (Fin.last _)) := continuous_apply _
  have hinit : Continuous (Fin.init : Space (connectorDimension d + 4 + 1) → Space (connectorDimension d + 4)) :=
    continuous_pi fun _ => continuous_apply _
  exact (isOpen_lt continuous_const hlast).inter
    (isOpen_ne_fun ((continuous_iff_continuousAt.mpr fun x =>
      (connectorVelocity_analytic d horizontal x).continuousAt).comp hinit) continuous_const)

theorem connectorLiftedValues_analytic (d : ℕ) (horizontal : Bool) (sign : ℝ) :
    AnalyticOnNhd ℝ (connectorLiftedValues d horizontal sign) (connectorStageDomain d horizontal) := by
  intro x hx
  apply AnalyticAt.pi
  intro j
  exact Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (connectorLiftedComponentExpression_regular d horizontal sign Fin.castSucc (Fin.last _) j x hx.2 hx.1)

abbrev connectorAuxiliary (d : ℕ) := 1 + (connectorDimension d + 1 + 1)

def connectorGraphExpression (d : ℕ) (horizontal : Bool) (sign : ℝ) :
    Fin (connectorAuxiliary d) → EmptyTerminalExpression ((connectorDimension d + 4) + connectorAuxiliary d) :=
  Fin.append (fun _ : Fin 1 => Literal.sub (.coordinate (Fin.natAdd _ 0))
    (.mul (.constant sign) (connectorDeltaExpression d horizontal (Fin.castAdd _))))
    (fun j => Literal.sub (.coordinate (Fin.natAdd _ (Fin.natAdd 1 j)))
      (connectorLiftedComponentExpression d horizontal sign (Fin.castAdd _) (Fin.natAdd _ 0) j))

theorem scalarStageInput_eq (n q : ℕ) (z : Space (n + (1 + q))) :
    scalarStageInput n q z = Fin.snoc (firstBlockCLM n (1 + q) z) (lastBlockCLM n (1 + q) z 0) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [scalarStageInput, firstBlockCLM, lastBlockCLM]

/-- The signed clock increment is a genuine first graph coordinate; every
later coefficient and endpoint output uses that independent coordinate.
Source: 11-counting.tex:315–338. -/
theorem exists_connector_lifted_graph (htri : vectorTriangularGraphClaim)
    (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    ∃ G : RegularGraph (connectorDimension d + 4) (connectorAuxiliary d),
      G.base = connectorBase d K horizontal sign ∧
      (∀ x, G.branch x = Fin.append (fun _ : Fin 1 => sign * connectorDelta d horizontal x)
        (Fin.snoc (connectorArguments d horizontal sign x) (connectorOutput d horizontal sign x))) ∧
      G.ambient = {z | firstBlockCLM _ _ z ∈ connectorBase d K horizontal sign ∧
        scalarStageInput _ _ z ∈ connectorStageDomain d horizontal} ∧
      (∀ z, G.equation z = fun j => (connectorGraphExpression d horizontal sign j).eval z) ∧
      ∀ z ∈ G.ambient, ∀ j, (connectorGraphExpression d horizontal sign j).RegularAt z := by
  obtain ⟨G, hbase, hbranch, hambient, heq⟩ := htri (connectorDimension d + 4)
    (connectorDimension d + 1 + 1) (connectorBase d K horizontal sign)
    (connectorBase_open d K horizontal sign) (fun x => sign * connectorDelta d horizontal x)
    (fun x _ => analyticAt_const.mul (connectorDelta_analytic d horizontal x))
    (connectorStageDomain d horizontal) (connectorStageDomain_open d horizontal)
    (connectorLiftedValues d horizontal sign) (connectorLiftedValues_analytic d horizontal sign)
    (by intro x hx; exact ⟨by simpa using hx.1.1, by simpa using hx.1.2⟩)
  refine ⟨G, hbase, ?_, hambient, ?_, ?_⟩
  · intro x
    rw [hbranch x, connectorLiftedValues_tied]
  · intro z
    rw [heq z]
    ext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp [connectorGraphExpression, TerminalExpression.eval, firstBlockCLM, lastBlockCLM]
    · intro i
      simp only [Fin.append_right, connectorGraphExpression, Literal.eval_sub, TerminalExpression.eval]
      rw [connectorLiftedComponentExpression_projection, scalarStageInput_eq]
      rfl
  · intro z hz j
    rw [hambient] at hz
    change firstBlockCLM _ _ z ∈ connectorBase d K horizontal sign ∧
      scalarStageInput _ _ z ∈ connectorStageDomain d horizontal at hz
    rw [scalarStageInput_eq] at hz
    have hv : connectorVelocity d horizontal (firstBlockCLM _ _ z) ≠ 0 := hz.1.1.2
    have hs : 0 < lastBlockCLM _ _ z 0 := by simpa only [Fin.snoc_last] using hz.2.1
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp [connectorGraphExpression, connectorDeltaExpression, connectorClockExpression,
        Literal.sub, TerminalExpression.RegularAt]
    · intro i
      simp only [connectorGraphExpression, Fin.append_right]
      exact (Literal.regular_sub _ _ _).mpr ⟨trivial,
        connectorLiftedComponentExpression_regular d horizontal sign (Fin.castAdd _) (Fin.natAdd _ 0) i z hv hs⟩

#print axioms exists_connector_lifted_graph

end Hilbert16.TerminalModels
