import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.TerminalModels.ConnectorCoordinateExpressions
import Hilbert16.TerminalModels.ConnectorHomogeneityStatement
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorLiftedGraphs
import Hilbert16.TerminalModels.ConnectorPresentation
import Hilbert16.TerminalModels.ConnectorPresentations
import Hilbert16.TerminalModels.ConnectorSystemCoordinates
import Hilbert16.TerminalModels.ConnectorSystemDomains
import Hilbert16.TerminalModels.LiteralArithmetic
import Hilbert16.TerminalModels.VectorTriangularGraphStatement
/-! # Finite literal systems for normalized ordinary connector letters -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.Graphs Set
open scoped Topology

def connectorSystemGraphExpression (d : ℕ) (horizontal : Bool) (sign : ℝ) :
    Fin (connectorAuxiliary d) → EmptyTerminalExpression (connectorSystemDimension d) :=
  Fin.append (fun _ : Fin 1 => Literal.sub (.coordinate (connectorSystemExtraSlot d 0))
    (.mul (.constant sign) (connectorDeltaExpression d horizontal (connectorSystemBaseSlot d))))
    (fun j => Literal.sub (.coordinate (connectorSystemExtraSlot d (Fin.natAdd 1 j)))
      (connectorLiftedComponentExpression d horizontal sign (connectorSystemBaseSlot d)
        (connectorSystemExtraSlot d 0) j))

theorem connectorSystemGraphExpression_eval (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (z : Space (connectorSystemDimension d)) (j : Fin (connectorAuxiliary d)) :
    (connectorSystemGraphExpression d horizontal sign j).eval z =
      (connectorGraphExpression d horizontal sign j).eval (connectorSystemRegroup d z) := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [connectorSystemGraphExpression, connectorGraphExpression, TerminalExpression.eval,
      connectorSystemRegroup, connectorSystemBaseSlot]
  · intro i
    simp only [connectorSystemGraphExpression, connectorGraphExpression, Fin.append_right, Literal.eval_sub,
      TerminalExpression.eval, connectorLiftedComponentExpression_projection]
    simp [connectorSystemRegroup]

theorem connectorSystemGraphExpression_regular (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (z : Space (connectorSystemDimension d))
    (hz : z ∈ connectorSystemDomain d K horizontal sign) (j : Fin (connectorAuxiliary d)) :
    (connectorSystemGraphExpression d horizontal sign j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [connectorSystemGraphExpression, connectorDeltaExpression, connectorClockExpression,
      Literal.sub, TerminalExpression.RegularAt]
  · intro i
    simp only [connectorSystemGraphExpression, Fin.append_right, Literal.regular_sub]
    exact ⟨trivial, connectorLiftedComponentExpression_regular d horizontal sign
      (connectorSystemBaseSlot d) (connectorSystemExtraSlot d 0) i z hz.1.1.2 hz.2.1⟩

theorem connectorSystem_maps_graph (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ)
    (G : RegularGraph (connectorDimension d + 4) (connectorAuxiliary d))
    (hambient : G.ambient = {z | firstBlockCLM _ _ z ∈ connectorBase d K horizontal sign ∧
      scalarStageInput _ _ z ∈ connectorStageDomain d horizontal})
    (z : Space (connectorSystemDimension d)) (hz : z ∈ connectorSystemDomain d K horizontal sign) :
    connectorSystemRegroup d z ∈ G.ambient := by
  rw [hambient]
  change firstBlockCLM _ _ (connectorSystemRegroup d z) ∈ connectorBase d K horizontal sign ∧
    scalarStageInput _ _ (connectorSystemRegroup d z) ∈ connectorStageDomain d horizontal
  simp only [firstBlock_connectorSystemRegroup, scalarStageInput_eq, lastBlock_connectorSystemRegroup]
  exact ⟨hz.1, by simpa [connectorStageDomain] using And.intro hz.2.1 hz.1.1.2⟩

def connectorOpenSystem (hhom : connectorSquaredHomogeneityClaim)
    (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ)
    (G : RegularGraph (connectorDimension d + 4) (connectorAuxiliary d))
    (hambient : G.ambient = {z | firstBlockCLM _ _ z ∈ connectorBase d K horizontal sign ∧
      scalarStageInput _ _ z ∈ connectorStageDomain d horizontal}) :
    OpenSystem (connectorDimension d) (4 + connectorAuxiliary d) (1 + connectorAuxiliary d) where
  domain := connectorSystemDomain d K horizontal sign
  domain_open := connectorSystemDomain_open d K horizontal sign
  equation := fun z => Fin.append
    (fun _ : Fin 1 => connectorSystemExtra d z (connectorOutputSlot d) - K.kernel.transfer (connectorSystemArguments d z))
    (G.equation (connectorSystemRegroup d z))
  equation_analytic := by
    have hg : AnalyticOnNhd ℝ (fun z => G.equation (connectorSystemRegroup d z))
        (connectorSystemDomain d K horizontal sign) :=
      G.equation_analytic.comp ((connectorSystemRegroup d).analyticOnNhd _)
        (connectorSystem_maps_graph d K horizontal sign G hambient)
    have hk : AnalyticOnNhd ℝ (fun z => K.kernel.transfer (connectorSystemArguments d z))
        (connectorSystemDomain d K horizontal sign) :=
      K.kernel.transfer_analytic.comp ((connectorSystemArguments d).analyticOnNhd _) (fun _ hz => hz.2.2)
    intro z hz
    apply AnalyticAt.pi
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [Fin.append_left] using!
        (analyticAt_pi_iff.mp ((connectorSystemExtra d).analyticAt z) (connectorOutputSlot d)).sub (hk z hz)
    · intro i
      simpa only [Fin.append_right] using analyticAt_pi_iff.mp (hg z hz) i
  marginCount := connectorSystemMarginCount d
  margin := connectorSystemMargin d K horizontal sign
  margin_analytic := fun j z hz => connectorSystemMargin_analytic d K horizontal sign j z hz.1.1.2
  margin_positive := fun z hz j => (connectorSystemDomain_iff_positive_margins hhom d K horizontal sign z).mp hz j
  positive_margin_complete := connectorSystem_positive_margin_complete hhom d K horizontal sign

def connectorSystemEquationExpression (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    Fin (1 + connectorAuxiliary d) → EmptyTerminalExpression (connectorSystemDimension d) :=
  Fin.append (fun _ : Fin 1 => Literal.sub (.coordinate (connectorSystemExtraSlot d (connectorOutputSlot d)))
    (.analytic (connectorDimension d + 1) K.operation
      (fun j => .coordinate (connectorSystemExtraSlot d (connectorArgumentSlot d j)))))
    (connectorSystemGraphExpression d horizontal sign)

def connectorLiteralSystem (hhom : connectorSquaredHomogeneityClaim)
    (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ)
    (G : RegularGraph (connectorDimension d + 4) (connectorAuxiliary d))
    (hambient : G.ambient = {z | firstBlockCLM _ _ z ∈ connectorBase d K horizontal sign ∧
      scalarStageInput _ _ z ∈ connectorStageDomain d horizontal})
    (heq : ∀ z, G.equation z = fun j => (connectorGraphExpression d horizontal sign j).eval z) :
    TerminalSystem (connectorOpenSystem hhom d K horizontal sign G hambient) where
  callCount := 0
  call := Fin.elim0
  equation := connectorSystemEquationExpression d K horizontal sign
  margin := connectorSystemMarginExpression d K horizontal sign
  equation_identity := by
    intro z hz
    ext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [connectorOpenSystem, connectorSystemEquationExpression, Fin.append_left, Literal.eval_sub,
        TerminalExpression.eval, K.operation_identity]
      rfl
    · intro i
      simp only [connectorOpenSystem, connectorSystemEquationExpression, Fin.append_right, heq,
        ← connectorSystemGraphExpression_eval]
  margin_identity := fun z _ j => (connectorSystemMarginExpression_eval d K horizontal sign j z).symm
  equation_regular := by
    intro z hz j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [connectorSystemEquationExpression, Fin.append_left, Literal.regular_sub]
      refine ⟨trivial, (fun _ => trivial), ?_⟩
      rw [K.operation_center, K.operation_radius, ← K.domain]
      exact hz.2.2
    · intro i
      simpa only [connectorSystemEquationExpression, Fin.append_right] using
        connectorSystemGraphExpression_regular d K horizontal sign z hz i
  margin_regular := fun z hz j => connectorSystemMarginExpression_regular d K horizontal sign j z hz.1.1.2

/-- Every original argument-ball restriction is retained as a literal
positive margin. The ordinary transfer is evaluated on its fixed smaller
ball, with its larger analytic operation room.
Source: 11-counting.tex:315–434. -/
def connectorExpressionSystem (htri : vectorTriangularGraphClaim) (hhom : connectorSquaredHomogeneityClaim)
    (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    TerminalLetterSystem (connectorPresentation d K horizontal sign) := by
  let G := Classical.choose (exists_connector_lifted_graph htri d K horizontal sign)
  have hG := Classical.choose_spec (exists_connector_lifted_graph htri d K horizontal sign)
  obtain ⟨hbase, hbranch, hambient, heq, _⟩ := hG
  change ∀ x, G.branch x = Fin.append (fun _ : Fin 1 => sign * connectorDelta d horizontal x)
    (Fin.snoc (connectorArguments d horizontal sign x) (connectorOutput d horizontal sign x)) at hbranch
  exact {
    auxiliary := connectorAuxiliary d
    graph := G
    base := hbase.trans (connectorArgumentGraph_base d K horizontal sign).symm
    argumentSlot := connectorArgumentSlot d
    outputSlot := connectorOutputSlot d
    argument_identity := by
      intro x hx
      have hxbase : x ∈ connectorBase d K horizontal sign := hbase ▸ hx
      change (fun j => G.branch x (connectorArgumentSlot d j)) =
        (connectorArgumentGraph d K horizontal sign).branch x
      rw [connectorArgumentGraph_branch d K horizontal sign x hxbase, hbranch x]
      ext j
      simp
    output_identity := by
      intro x hx
      change G.branch x (connectorOutputSlot d) = connectorOutput d horizontal sign x
      rw [hbranch x]
      simp only [connectorOutputSlot, Fin.append_right, Fin.snoc_last]
    system := connectorOpenSystem hhom d K horizontal sign G hambient
    terminal := connectorLiteralSystem hhom d K horizontal sign G hambient heq
    domain_graph := by
      intro p e extra hz
      simpa only [connectorSystemRegroup_append] using
        connectorSystem_maps_graph d K horizontal sign G hambient _ hz
    kernel_admissible := by
      intro p e extra hz
      simpa only [connectorSystemArguments_append, connectorPresentation_kernel] using hz.2.2
    graph_points := by
      intro p e hx
      have hxbase : Fin.append p e ∈ connectorBase d K horizontal sign := hbase ▸ hx
      change _ ∈ connectorSystemDomain d K horizontal sign
      simp only [connectorSystemDomain, Set.mem_setOf_eq, connectorSystemBase_append,
        connectorSystemExtra_append, connectorSystemArguments_append]
      refine ⟨hxbase, ?_, ?_⟩
      · rw [hbranch]
        change 0 < Fin.append (fun _ : Fin 1 => sign * connectorDelta d horizontal (Fin.append p e))
          (Fin.snoc (connectorArguments d horizontal sign (Fin.append p e))
            (connectorOutput d horizontal sign (Fin.append p e)))
          (Fin.castAdd (connectorDimension d + 1 + 1) (0 : Fin 1))
        simpa only [Fin.append_left] using hxbase.1.1
      · rw [hbranch]
        simp only [connectorArgumentSlot_apply, Fin.append_right, Fin.snoc_castSucc]
        exact hxbase.2
    equations := by
      intro p e extra hz
      simp only [connectorOpenSystem, connectorSystemExtra_append, connectorSystemArguments_append,
        connectorSystemRegroup_append, connectorPresentation_kernel] }

#print axioms connectorExpressionSystem

end Hilbert16.TerminalModels
