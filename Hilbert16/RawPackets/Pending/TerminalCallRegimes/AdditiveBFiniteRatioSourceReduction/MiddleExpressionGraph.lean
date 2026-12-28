import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionBase
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # The same source-backed middle call on its actual regular graph

Literal graph equations retain all original coordinates, signed controls
and the ordinary initial-state transfer. The actual independent primitive
and its full normalized room are transported by exact argument equality.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

def embeddedSegmentCall {a : ℕ} {S : AdditiveBSpec} {reference M δ : ℝ}
    {χ : Space S.slow.count} {η : Space S.ordinaryDimension}
    {R : SegmentFieldRoom S reference χ η δ M} (Q : SegmentKernel R) :
    PrimitiveCall (a + segmentCount S) where
  argumentCount := segmentCount S
  primitive := Q.primitive
  slot := Fin.natAddEmb a

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (T reference : ℝ)
  (op : BoundedAnalyticOperation (segmentCount S))
  {χ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ₀ : ℝ}
  {R : SegmentFieldRoom S reference χ η δ₀ M} (Q : SegmentKernel R)

theorem embeddedSegmentCall_arguments (x : Space a) (y : Space (segmentCount S)) :
    (embeddedSegmentCall (a := a) Q).arguments (Fin.append x y) = y := by
  ext i
  exact Fin.append_right x y i

theorem middleExpressionGraph_equations :
    ∀ z ∈ (middleExpressionGraph C δ M hδ hM T reference op Q).ambient, ∀ k,
      (terminalExplicitGraphExpression (fun _ : Fin 1 => embeddedSegmentCall (a := a) Q)
        (middleArgumentExpressions C δ M hδ hM T reference op) k).RegularAt z ∧
      (terminalExplicitGraphExpression (fun _ : Fin 1 => embeddedSegmentCall (a := a) Q)
        (middleArgumentExpressions C δ M hδ hM T reference op) k).eval z =
          (middleExpressionGraph C δ M hδ hM T reference op Q).equation z k := by
  intro z hz k
  refine ⟨terminalExplicitGraphExpression_regular _ _ z k (hz.1.1.2 k), ?_⟩
  rw [terminalExplicitGraphExpression_eval]
  rfl

def middleExpressionGraph_room (hT : 0 ≤ T)
    (hidentity : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
      op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ middleExpressionBase C δ M hδ hM T reference op Q)
    (room : LargeTerminalCallRoom Q.call (fun n => segmentPoint C (x n) reference T
      (additiveBActionLength C (x n) - 2 * T))) :
    LargeTerminalCallRoom (embeddedSegmentCall (a := a) Q) (fun n => Fin.append (x n)
      ((middleExpressionGraph C δ M hδ hM T reference op Q).branch (x n))) := by
  let G := middleExpressionGraph C δ M hδ hM T reference op Q
  let P := embeddedSegmentCall (a := a) Q
  have hargs : ∀ n, P.arguments (Fin.append (x n) (G.branch (x n))) =
      Q.call.arguments (segmentPoint C (x n) reference T (additiveBActionLength C (x n) - 2 * T)) := by
    intro n
    rw [embeddedSegmentCall_arguments]
    exact middleExpressionBase_arguments C δ M hδ hM T reference op Q hT hidentity (hx n)
  refine {
    ordinaryLimit := room.ordinaryLimit
    radius := room.radius
    radius_positive := room.radius_positive
    ordinary_converges := ?_
    constraintCount := room.constraintCount
    coefficient := room.coefficient
    lower := room.lower
    admitted := room.admitted
    margin := ?_
    regime := ?_ }
  · change Tendsto (fun n => Q.primitive.model.withoutClocks
      (P.arguments (Fin.append (x n) (G.branch (x n))))) atTop (𝓝 room.ordinaryLimit)
    simp only [hargs]
    exact room.ordinary_converges
  · intro i
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hmargin] with n hn
    change room.lower i + ε ≤ ∑ j, room.coefficient i j *
      Q.primitive.model.clock j (P.arguments (Fin.append (x n) (G.branch (x n))))
    rw [hargs]
    exact hn
  · have h := room.regime
    change Tendsto (fun n => Q.primitive.model.clock 0
      (Q.call.arguments (segmentPoint C (x n) reference T (additiveBActionLength C (x n) - 2 * T)))) atTop atTop at h
    change Tendsto (fun n => Q.primitive.model.clock 0 (P.arguments (Fin.append (x n) (G.branch (x n))))) atTop atTop
    simpa only [hargs] using h

end Hilbert16.RawPackets.AdditiveBActionNormalization
