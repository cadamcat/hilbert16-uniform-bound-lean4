import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAEndpointResidual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalMixedRatioRegimes
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plans on the middle source and both endpoint residuals

The middle chamber already carries its concrete plan. Each endpoint
residual is chosen before the fast cut and keeps its own plan.
Source: 10-terminal.tex:333–347,890–945,973–1029;
11-counting.tex:724–778,838–871; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem additiveA_middle_endpoint_concrete_sources {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a)
    (middle :
      ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
        (Q : AdditiveAMiddleSource
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
        PrimitiveLibraryConcretePlanSources Q.library ∧
        ∃ (A δ₀ : ℝ) (χ₀ : Space S.slow.count) (v : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
          8 < A ∧ Q.room.thr < A * C.threshold ∧
          |δ₀| < Q.room.amp / 2 ∧ ‖χ₀‖ < Q.room.amp / 2 ∧ |v| ≤ Q.room.amp / 2 ∧
          Tendsto (fun n => additiveAMiddleInput C A (sequence (σ n))) atTop (𝓝 v) ∧
          Tendsto (fun n => additiveMiddleDelta A (C.layout (sequence (σ n))).2.2.1) atTop (𝓝 δ₀) ∧
          Tendsto (fun n => additiveReanchoredSlow S.slow (C.layout (sequence (σ n))).1
            (C.layout (sequence (σ n))).2.1 (additiveMiddleInner A (C.layout (sequence (σ n))).1)
            (additiveMiddleOuter A (C.layout (sequence (σ n))).1 (C.layout (sequence (σ n))).2.1
              (C.layout (sequence (σ n))).2.2.1) (C.layout (sequence (σ n))).2.2.2.1) atTop (𝓝 χ₀) ∧
          Tendsto (fun n => (C.layout (sequence (σ n))).2.2.2.2.2) atTop (𝓝 η₀) ∧
          Nonempty (LargeTerminalCallRoom Q.call
            (fun n => additiveAMiddleArguments C Q A (sequence (σ n))
              (additiveAMiddleInput C A (sequence (σ n))))) ∧
          (∀ᶠ n in atTop, ∀ w : ℝ, |w| < Q.room.amp →
            additiveAMiddleArguments C Q A (sequence (σ n)) w ∈ Q.room.kernel.domain) ∧
          IsOpen (additiveAMiddleCommonDomain C Q A) ∧
          AnalyticOnNhd ℝ (fun x => additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x))
            (additiveAMiddleCommonDomain C Q A) ∧
          (∀ x ∈ additiveAMiddleCommonDomain C Q A,
            Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) =
              additiveAMiddleOutput C A x) ∧
          ∀ᶠ n in atTop, sequence (σ n) ∈ additiveAMiddleCommonDomain C Q A ∧
            |additiveAMiddleInput C A (sequence (σ n))| < Q.room.amp / 2 ∧
            ∀ t ∈ Icc (0 : ℝ) 1,
              Q.room.kernel.solution (additiveAMiddleArguments C Q A (sequence (σ n))
                (additiveAMiddleInput C A (sequence (σ n)))) t =
                  additiveAMiddleState C A (sequence (σ n)) t) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      PrimitiveLibraryConcretePlanSources Q.library ∧
      ∃ (A : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ 8 < A ∧
        Nonempty (LargeTerminalCallRoom Q.call
          (fun n => additiveAMiddleArguments C Q A (sequence (σ n))
            (additiveAMiddleInput C A (sequence (σ n))))) ∧
        IsOpen (additiveAMiddleCommonDomain C Q A) ∧
        AnalyticOnNhd ℝ (fun x => additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x))
          (additiveAMiddleCommonDomain C Q A) ∧
        (∀ x ∈ additiveAMiddleCommonDomain C Q A,
          Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) =
            additiveAMiddleOutput C A x) ∧
        (∀ᶠ n in atTop, ∀ w : ℝ, |w| < Q.room.amp →
          additiveAMiddleArguments C Q A (sequence (σ n)) w ∈ Q.room.kernel.domain) ∧
        (∀ n, sequence (σ n) ∈ additiveAMiddleCommonDomain C Q A ∧
          |additiveAMiddleInput C A (sequence (σ n))| < Q.room.amp / 2 ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            Q.room.kernel.solution (additiveAMiddleArguments C Q A (sequence (σ n))
              (additiveAMiddleInput C A (sequence (σ n)))) t =
                additiveAMiddleState C A (sequence (σ n)) t) ∧
        ∃ p : Bool → AdditiveAEndpointTuple S, ∀ right : Bool,
          |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
          ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
          |(p right).2.2.1| < S.stateRadius ∧
          Tendsto (fun n => additiveAEndpointTuple C A right (sequence (σ n))) atTop (𝓝 (p right)) ∧
          Tendsto (fun n => additiveAEndpointTupleSlow
            (additiveAEndpointTuple C A right (sequence (σ n)))) atTop
              (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
          Tendsto (fun n => additiveAEndpointActionState C A right (sequence (σ n)) 0) atTop
            (𝓝 (p right).2.2.1) ∧
          ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
            ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
              ∃ Qr : StableResidualSource B, PrimitiveLibraryConcretePlanSources Qr.library := by
  obtain ⟨η₀, hη₀, Q, hQ, A, δ₀, χ₀, v, σ, hσ, hA, _, _, _, _, _, _, _, _,
    ⟨room⟩, hindependent, hopen, hanalytic, hidentity, htail⟩ := middle
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let base := fun n => sequence (σ (n + N))
  have hbase (n : ℕ) : base n ∈ additiveAMiddleCutDomain C A :=
    (hN (n + N) (Nat.le_add_left N n)).1.1
  obtain ⟨τ, hτ, p, hp⟩ := additiveAEndpoint_common_limits C working A hA.le base hbase
  let φ := fun n => τ n + N
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  let κ := σ ∘ φ
  have hκ : StrictMono κ := hσ.comp hφ
  have hcut (n : ℕ) : sequence (κ n) ∈ additiveAMiddleCutDomain C A := hbase (τ n)
  refine ⟨η₀, hη₀, Q, hQ, A, κ, hκ, hA, ⟨room.reindex φ hφ⟩, hopen, hanalytic, hidentity,
    hφ.tendsto_atTop.eventually hindependent, ?_, p, ?_⟩
  · intro n
    exact hN (φ n) (Nat.le_add_left N (τ n))
  · intro right
    obtain ⟨hd, hM, hη, hv, ht, hs, hi⟩ := hp right
    refine ⟨hd, hM, hη, hv, ht, hs, hi, ?_⟩
    exact additiveA_endpoint_residual_concrete_source C working A hA.le right
      (sequence ∘ κ) hcut (p right) hd hM hη hs

theorem additiveA_middle_endpoint_forward_sources {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a)
    (middle :
      ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
        (Q : AdditiveAMiddleSource
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
        PrimitiveLibraryForwardPlanSources Q.library ∧
        ∃ (A δ₀ : ℝ) (χ₀ : Space S.slow.count) (v : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
          8 < A ∧ Q.room.thr < A * C.threshold ∧
          |δ₀| < Q.room.amp / 2 ∧ ‖χ₀‖ < Q.room.amp / 2 ∧ |v| ≤ Q.room.amp / 2 ∧
          Tendsto (fun n => additiveAMiddleInput C A (sequence (σ n))) atTop (𝓝 v) ∧
          Tendsto (fun n => additiveMiddleDelta A (C.layout (sequence (σ n))).2.2.1) atTop (𝓝 δ₀) ∧
          Tendsto (fun n => additiveReanchoredSlow S.slow (C.layout (sequence (σ n))).1
            (C.layout (sequence (σ n))).2.1 (additiveMiddleInner A (C.layout (sequence (σ n))).1)
            (additiveMiddleOuter A (C.layout (sequence (σ n))).1 (C.layout (sequence (σ n))).2.1
              (C.layout (sequence (σ n))).2.2.1) (C.layout (sequence (σ n))).2.2.2.1) atTop (𝓝 χ₀) ∧
          Tendsto (fun n => (C.layout (sequence (σ n))).2.2.2.2.2) atTop (𝓝 η₀) ∧
          Nonempty (LargeTerminalCallRoom Q.call
            (fun n => additiveAMiddleArguments C Q A (sequence (σ n))
              (additiveAMiddleInput C A (sequence (σ n))))) ∧
          (∀ᶠ n in atTop, ∀ w : ℝ, |w| < Q.room.amp →
            additiveAMiddleArguments C Q A (sequence (σ n)) w ∈ Q.room.kernel.domain) ∧
          IsOpen (additiveAMiddleCommonDomain C Q A) ∧
          AnalyticOnNhd ℝ (fun x => additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x))
            (additiveAMiddleCommonDomain C Q A) ∧
          (∀ x ∈ additiveAMiddleCommonDomain C Q A,
            Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) =
              additiveAMiddleOutput C A x) ∧
          ∀ᶠ n in atTop, sequence (σ n) ∈ additiveAMiddleCommonDomain C Q A ∧
            |additiveAMiddleInput C A (sequence (σ n))| < Q.room.amp / 2 ∧
            ∀ t ∈ Icc (0 : ℝ) 1,
              Q.room.kernel.solution (additiveAMiddleArguments C Q A (sequence (σ n))
                (additiveAMiddleInput C A (sequence (σ n)))) t =
                  additiveAMiddleState C A (sequence (σ n)) t) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      PrimitiveLibraryForwardPlanSources Q.library ∧
      ∃ (A : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ 8 < A ∧
        Nonempty (LargeTerminalCallRoom Q.call
          (fun n => additiveAMiddleArguments C Q A (sequence (σ n))
            (additiveAMiddleInput C A (sequence (σ n))))) ∧
        IsOpen (additiveAMiddleCommonDomain C Q A) ∧
        AnalyticOnNhd ℝ (fun x => additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x))
          (additiveAMiddleCommonDomain C Q A) ∧
        (∀ x ∈ additiveAMiddleCommonDomain C Q A,
          Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) =
            additiveAMiddleOutput C A x) ∧
        (∀ᶠ n in atTop, ∀ w : ℝ, |w| < Q.room.amp →
          additiveAMiddleArguments C Q A (sequence (σ n)) w ∈ Q.room.kernel.domain) ∧
        (∀ n, sequence (σ n) ∈ additiveAMiddleCommonDomain C Q A ∧
          |additiveAMiddleInput C A (sequence (σ n))| < Q.room.amp / 2 ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            Q.room.kernel.solution (additiveAMiddleArguments C Q A (sequence (σ n))
              (additiveAMiddleInput C A (sequence (σ n)))) t =
                additiveAMiddleState C A (sequence (σ n)) t) ∧
        ∃ p : Bool → AdditiveAEndpointTuple S, ∀ right : Bool,
          |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
          ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
          |(p right).2.2.1| < S.stateRadius ∧
          Tendsto (fun n => additiveAEndpointTuple C A right (sequence (σ n))) atTop (𝓝 (p right)) ∧
          Tendsto (fun n => additiveAEndpointTupleSlow
            (additiveAEndpointTuple C A right (sequence (σ n)))) atTop
              (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
          Tendsto (fun n => additiveAEndpointActionState C A right (sequence (σ n)) 0) atTop
            (𝓝 (p right).2.2.1) ∧
          ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
            ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
              ∃ Qr : StableResidualSource B, PrimitiveLibraryForwardPlanSources Qr.library := by
  obtain ⟨η₀, hη₀, Q, hQ, A, δ₀, χ₀, v, σ, hσ, hA, _, _, _, _, _, _, _, _,
    ⟨room⟩, hindependent, hopen, hanalytic, hidentity, htail⟩ := middle
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let base := fun n => sequence (σ (n + N))
  have hbase (n : ℕ) : base n ∈ additiveAMiddleCutDomain C A :=
    (hN (n + N) (Nat.le_add_left N n)).1.1
  obtain ⟨τ, hτ, p, hp⟩ := additiveAEndpoint_common_limits C working A hA.le base hbase
  let φ := fun n => τ n + N
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  let κ := σ ∘ φ
  have hκ : StrictMono κ := hσ.comp hφ
  have hcut (n : ℕ) : sequence (κ n) ∈ additiveAMiddleCutDomain C A := hbase (τ n)
  refine ⟨η₀, hη₀, Q, hQ, A, κ, hκ, hA, ⟨room.reindex φ hφ⟩, hopen, hanalytic, hidentity,
    hφ.tendsto_atTop.eventually hindependent, ?_, p, ?_⟩
  · intro n
    exact hN (φ n) (Nat.le_add_left N (τ n))
  · intro right
    obtain ⟨hd, hM, hη, hv, ht, hs, hi⟩ := hp right
    refine ⟨hd, hM, hη, hv, ht, hs, hi, ?_⟩
    exact additiveA_endpoint_residual_forward_source C working A hA.le right
      (sequence ∘ κ) hcut (p right) hd hM hη hs

end Hilbert16.RawPackets
