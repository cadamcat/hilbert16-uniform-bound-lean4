import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAEndpointInitial
/-! # Endpoint clocks on the concrete middle subsequence

The middle library and both residual libraries keep their concrete plans
while each endpoint clock becomes finite or enters its fast source.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem additiveA_middle_endpoint_initial_with_sources
    (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)
    {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a)
    (middle :
      ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
        (Q : AdditiveAMiddleSource
          (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
        planSource Q.library ∧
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
            Tendsto (fun n => additiveAEndpointTuple C A right (sequence (σ n))) atTop
              (𝓝 (p right)) ∧
            Tendsto (fun n => additiveAEndpointTupleSlow
              (additiveAEndpointTuple C A right (sequence (σ n)))) atTop
                (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
            Tendsto (fun n => additiveAEndpointActionState C A right (sequence (σ n)) 0) atTop
              (𝓝 (p right).2.2.1) ∧
            ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
              ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
                ∃ Qr : StableResidualSource B, planSource Qr.library) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
      planSource Q.library ∧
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
          Tendsto (fun n => additiveAEndpointTuple C A right (sequence (σ n))) atTop
            (𝓝 (p right)) ∧
          Tendsto (fun n => additiveAEndpointTupleSlow
            (additiveAEndpointTuple C A right (sequence (σ n)))) atTop
              (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
          Tendsto (fun n => additiveAEndpointActionState C A right (sequence (σ n)) 0) atTop
            (𝓝 (p right).2.2.1) ∧
          ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
            ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
              ∃ Qr : StableResidualSource B, planSource Qr.library ∧
                ((∃ T : ℝ, 0 ≤ T ∧ Tendsto
                  (fun n => additiveAEndpointActionLength C A right (sequence (σ n))) atTop (𝓝 T)) ∨
                  AdditiveAEndpointFastControls C A right (sequence ∘ σ) (p right) b B Qr) := by
  obtain ⟨η₀, hη₀, Q, hQ, A, σ, hσ, hA, ⟨room⟩, hopen, hanalytic, hidentity,
    hindependent, hall, sources⟩ := middle
  have hcut (n : ℕ) : sequence (σ n) ∈ additiveAMiddleCutDomain C A := (hall n).1.1
  obtain ⟨τ, hτ, hinitial⟩ := additiveA_endpoint_initial_with_sources planSource C working A hA.le
    (sequence ∘ σ) hcut sources
  let κ := σ ∘ τ
  have hκ : StrictMono κ := hσ.comp hτ
  exact ⟨η₀, hη₀, Q, hQ, A, κ, hκ, hA, ⟨room.reindex τ hτ⟩, hopen, hanalytic, hidentity,
    hτ.tendsto_atTop.eventually hindependent, fun n => hall (τ n), hinitial⟩

theorem additiveA_middle_endpoint_initial_forward_sources :
    type_of% (@additiveA_middle_endpoint_initial_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)) :=
  @additiveA_middle_endpoint_initial_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)

end Hilbert16.RawPackets
