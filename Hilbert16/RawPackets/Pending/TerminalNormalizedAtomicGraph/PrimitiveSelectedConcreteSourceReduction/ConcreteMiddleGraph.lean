import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointPair
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionBase
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRoomRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddleRegime
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # The actual middle argument graph from original additive data

The original sequence constructs its scalar controls, endpoint operations,
literal regular graph and independent source-backed middle call internally.
Source: 10-terminal.tex:530–555,890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem original_middle_forward_expression_graph {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (M : ℝ) (hMlim : Tendsto (fun n => additiveBActionLength C (x n) /
      (C.layout (x n)).1) atTop (𝓝 M)) :
    ∃ (σ : ℕ → ℕ) (reference : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension)
      (δ₀ : ℝ) (R : SegmentFieldRoom S reference χ η δ₀ M) (Q : SegmentKernel R) (T : ℝ),
      StrictMono σ ∧ PrimitiveLibraryForwardPlanSources Q.library ∧ 0 < T ∧
      ∃ (δ : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
        (leftOp rightOp : BoundedAnalyticOperation (segmentCount S)),
        let G := middleExpressionGraph C δ M hδ hM T reference leftOp Q
        (∀ n, x (σ n) ∈ G.base) ∧
        Nonempty (LargeTerminalCallRoom (embeddedSegmentCall (a := a) Q)
          (fun n => Fin.append (x (σ n)) (G.branch (x (σ n))))) ∧
        Tendsto (fun n => controlArguments C (x (σ n)) T) atTop (𝓝 (controlCenter δ M)) ∧
        Tendsto (fun n => segmentPoint C (x (σ n)) 0 0 T) atTop (𝓝 leftOp.center) ∧
        Tendsto (fun n => segmentPoint C (x (σ n)) 0
          (additiveBActionLength C (x (σ n)) - T) T) atTop (𝓝 rightOp.center) ∧
        (∀ op ∈ [leftOp, rightOp], ∀ y ∈ K.domain, ∀ u : ℝ,
          0 ≤ u → u + T ≤ additiveBActionLength C y →
          segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
          op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T)) ∧
        ∀ n, (∀ t ∈ Icc (0 : ℝ) 1,
          |additiveBActionState C (x (σ n))
            (T + (additiveBActionLength C (x (σ n)) - 2 * T) * t) - reference| <
              R.spec.base.stateBound) ∧
          Q.room.kernel.transfer (segmentPoint C (x (σ n)) reference T
            (additiveBActionLength C (x (σ n)) - 2 * T)) =
          additiveBActionState C (x (σ n)) (additiveBActionLength C (x (σ n)) - T) - reference := by
  obtain ⟨σ, hσ, reference, χ, η, δ₀, R, Q, T, hQ, hT, hrate, hp, hroom, hm⟩ :=
    middle_kernel_forward_regime C workingRoom x hx hq M hMlim
  obtain ⟨τ, leftOp, rightOp, hτ, hleft, hright, hidentity⟩ :=
    endpoint_pair_operations C workingRoom (fun n => x (σ n)) (fun n => hx _)
      (hq.comp hσ.tendsto_atTop) T hT.le (by filter_upwards [hm] with n hn; exact hn.1.le)
  obtain ⟨ζ, δ, hζ, hδ, hM, hc⟩ := control_sequence_subsequence C (fun n => x (σ (τ n)))
    (fun n => hx _) (hq.comp (hσ.comp hτ).tendsto_atTop) M
    (hMlim.comp (hσ.comp hτ).tendsto_atTop) T
  let α := fun n => σ (τ (ζ n))
  have hα : StrictMono α := hσ.comp (hτ.comp hζ)
  have hmα := hζ.tendsto_atTop.eventually (hτ.tendsto_atTop.eventually hm)
  have hleftα := hleft.comp hζ.tendsto_atTop
  have hrightα := hright.comp hζ.tendsto_atTop
  have hleftId := hidentity leftOp (by simp)
  have hb := middleExpressionBase_eventually C δ M hδ hM T reference leftOp Q hT.le hleftId
    (fun n => x (α n)) (fun n => hx _) hc (hmα.mono fun _ hn => hn.1) hleftα
    (hmα.mono fun _ hn => hn.2.1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and hmα)
  have hshift : StrictMono (fun n : ℕ => n + N) := fun i j hij => Nat.add_lt_add_right hij N
  let β := fun n => α (n + N)
  have hβ : StrictMono β := hα.comp hshift
  have hbase : ∀ n, x (β n) ∈ middleExpressionBase C δ M hδ hM T reference leftOp Q :=
    fun n => (hN (n + N) (Nat.le_add_left _ _)).1
  have hroomβ : Nonempty (LargeTerminalCallRoom Q.call (fun n => segmentPoint C (x (β n)) reference T
      (additiveBActionLength C (x (β n)) - 2 * T))) := by
    exact hroom.map (fun r => Q.restrict_room r (fun n => τ (ζ (n + N))) (hτ.comp (hζ.comp hshift)))
  refine ⟨β, reference, χ, η, δ₀, R, Q, T, hβ, hQ, hT, δ, hδ, hM, leftOp, rightOp,
    hbase, ?_, hc.comp hshift.tendsto_atTop, hleftα.comp hshift.tendsto_atTop,
    hrightα.comp hshift.tendsto_atTop, hidentity, ?_⟩
  · exact hroomβ.map (fun r => middleExpressionGraph_room C δ M hδ hM T reference leftOp Q hT.le
      hleftId (fun n => x (β n)) hbase r)
  · intro n
    exact ⟨(hN (n + N) (Nat.le_add_left _ _)).2.2.2.1,
      (hN (n + N) (Nat.le_add_left _ _)).2.2.2.2.2⟩

theorem original_middle_concrete_expression_graph {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (M : ℝ) (hMlim : Tendsto (fun n => additiveBActionLength C (x n) /
      (C.layout (x n)).1) atTop (𝓝 M)) :
    ∃ (σ : ℕ → ℕ) (reference : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension)
      (δ₀ : ℝ) (R : SegmentFieldRoom S reference χ η δ₀ M) (Q : SegmentKernel R) (T : ℝ),
      StrictMono σ ∧ PrimitiveLibraryConcretePlanSources Q.library ∧ 0 < T ∧
      ∃ (δ : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
        (leftOp rightOp : BoundedAnalyticOperation (segmentCount S)),
        let G := middleExpressionGraph C δ M hδ hM T reference leftOp Q
        (∀ n, x (σ n) ∈ G.base) ∧
        Nonempty (LargeTerminalCallRoom (embeddedSegmentCall (a := a) Q)
          (fun n => Fin.append (x (σ n)) (G.branch (x (σ n))))) ∧
        Tendsto (fun n => controlArguments C (x (σ n)) T) atTop (𝓝 (controlCenter δ M)) ∧
        Tendsto (fun n => segmentPoint C (x (σ n)) 0 0 T) atTop (𝓝 leftOp.center) ∧
        Tendsto (fun n => segmentPoint C (x (σ n)) 0
          (additiveBActionLength C (x (σ n)) - T) T) atTop (𝓝 rightOp.center) ∧
        (∀ op ∈ [leftOp, rightOp], ∀ y ∈ K.domain, ∀ u : ℝ,
          0 ≤ u → u + T ≤ additiveBActionLength C y →
          segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
          op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T)) ∧
        ∀ n, (∀ t ∈ Icc (0 : ℝ) 1,
          |additiveBActionState C (x (σ n))
            (T + (additiveBActionLength C (x (σ n)) - 2 * T) * t) - reference| <
              R.spec.base.stateBound) ∧
          Q.room.kernel.transfer (segmentPoint C (x (σ n)) reference T
            (additiveBActionLength C (x (σ n)) - 2 * T)) =
          additiveBActionState C (x (σ n)) (additiveBActionLength C (x (σ n)) - T) - reference := by
  obtain ⟨σ, reference, χ, η, δ₀, R, Q, T, hσ, hQ, hrest⟩ :=
    original_middle_forward_expression_graph C workingRoom x hx hq M hMlim
  exact ⟨σ, reference, χ, η, δ₀, R, Q, T, hσ, hQ.concretePlans, hrest⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
