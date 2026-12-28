import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleChamber
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleStrict
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plan on the strict middle chamber

The independent chamber is built after the source and the cut. The same
library keeps its concrete plan.
Source: 10-terminal.tex:316–330,890–945,973–1029;
11-counting.tex:724–778,838–871; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Original admission, working bounds and selected original limits
produce a strict independent chamber on the same canonical middle source.
Compactness is used only after that source and the fixed cut are chosen;
the limiting actual input stays inside its spare half-radius.
Source: 10-terminal.tex:316–330,890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem additiveA_original_middle_forward_chamber_controls {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop)
    (selected : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 q)) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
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
          (fun n => additiveAMiddleArguments C Q A (sequence (σ n)) (additiveAMiddleInput C A (sequence (σ n))))) ∧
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
              (additiveAMiddleInput C A (sequence (σ n)))) t = additiveAMiddleState C A (sequence (σ n)) t := by
  obtain ⟨η₀, hη₀, Q, hQ, A, δ₀, χ₀, hA, hthr, hη, hδ, hχ, hδlt, hχlt,
    hratio, hindependent, hsmall⟩ :=
    additiveA_original_middle_forward_strict_controls C working sequence admitted limit converges ratio
  have hAone : 1 < A := by linarith only [hA]
  have hApos := zero_lt_one.trans hAone
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  have inside (n : ℕ) : additiveAMiddleInput C A (sequence (n + N)) ∈
      Metric.closedBall (0 : ℝ) (Q.room.amp / 2) := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using
      (hN (n + N) (Nat.le_add_left N n)).le
  obtain ⟨v, hv, τ, hτ, hinput⟩ :=
    (isCompact_closedBall (0 : ℝ) (Q.room.amp / 2)).tendsto_subseq inside
  let σ := fun n => τ n + N
  have hσ : StrictMono σ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  have hvbound : |v| ≤ Q.room.amp / 2 := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hv
  let y := fun n => additiveAMiddleArguments C Q A (sequence (σ n))
    (additiveAMiddleInput C A (sequence (σ n)))
  have hlayout (n : ℕ) : Q.room.certificate.layout (y n) =
      additiveAMiddleTuple C A (sequence (σ n)) (additiveAMiddleInput C A (sequence (σ n))) :=
    additiveAMiddleArguments_layout C Q A _ _
  have hnewratio : Tendsto (fun n => (Q.room.certificate.layout (y n)).2.1 /
      (Q.room.certificate.layout (y n)).1) atTop atTop := by
    simpa only [hlayout, additiveAMiddleTuple, Function.comp_def] using hratio.comp hσ.tendsto_atTop
  have hnewinner : Tendsto (fun n => (Q.room.certificate.layout (y n)).1) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (Q.room.certificate.layout (y n)).1) atTop (𝓝 q) := by
    rcases selected with hlarge | ⟨q, hq, hfinite⟩
    · left
      simpa only [hlayout, additiveAMiddleTuple, additiveMiddleInner, Function.comp_def, mul_comm A]
        using (hlarge.comp hσ.tendsto_atTop).atTop_mul_const hApos
    · right
      refine ⟨A * q, by nlinarith only [hAone, hq], ?_⟩
      simpa only [hlayout, additiveAMiddleTuple, additiveMiddleInner, Function.comp_def]
        using (hfinite.comp hσ.tendsto_atTop).const_mul A
  have hnewδ : Tendsto (fun n => (Q.room.certificate.layout (y n)).2.2.1) atTop (𝓝 δ₀) := by
    simpa only [hlayout, additiveAMiddleTuple, Function.comp_def] using hδ.comp hσ.tendsto_atTop
  have hnewχ : Tendsto (fun n => (Q.room.certificate.layout (y n)).2.2.2.1) atTop (𝓝 χ₀) := by
    simpa only [hlayout, additiveAMiddleTuple, Function.comp_def] using! hχ.comp hσ.tendsto_atTop
  have hnewv : Tendsto (fun n => (Q.room.certificate.layout (y n)).2.2.2.2.1) atTop (𝓝 v) := by
    simpa only [hlayout, additiveAMiddleTuple, σ, Function.comp_def] using hinput
  have hnewη : Tendsto (fun n => (Q.room.certificate.layout (y n)).2.2.2.2.2) atTop (𝓝 η₀) := by
    simpa only [hlayout, additiveAMiddleTuple, Function.comp_def] using! hη.comp hσ.tendsto_atTop
  have hthreshold : 1 < A * C.threshold := by nlinarith only [hAone, C.threshold_large]
  have hinner (n : ℕ) : A * C.threshold < (Q.room.certificate.layout (y n)).1 := by
    rw [hlayout]
    exact mul_lt_mul_of_pos_left (((C.admitted _).mp (admitted (σ n))).1) hApos
  have hroom := additiveA_middle_independent_room Q y δ₀ χ₀ v (A * C.threshold)
    hthreshold hthr hinner hnewratio hnewinner hnewδ hnewχ hnewv hnewη
    (hδlt.trans (half_lt_self Q.room.amp_pos)) (hχlt.trans (half_lt_self Q.room.amp_pos))
    (hvbound.trans_lt (half_lt_self Q.room.amp_pos))
  refine ⟨η₀, hη₀, Q, hQ, A, δ₀, χ₀, v, σ, hσ, hA, hthr, hδlt, hχlt, hvbound,
    hinput, hδ.comp hσ.tendsto_atTop, hχ.comp hσ.tendsto_atTop, hη.comp hσ.tendsto_atTop,
    hroom, hσ.tendsto_atTop.eventually hindependent,
    additiveAMiddleCommonDomain_open C Q A hAone,
    (additiveAMiddleArguments_analytic C Q A hAone).mono inter_subset_left,
    additiveA_middle_open_transfer_identity C Q A hAone, ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually hindependent, hσ.tendsto_atTop.eventually hsmall] with n hn hs
  have hy := hn _ (hs.trans (half_lt_self Q.room.amp_pos))
  exact ⟨⟨⟨admitted (σ n), additiveAMiddleArguments_clock_guard C Q A _ _ hy⟩, hy⟩,
    hs, additiveA_middle_flow_identity C Q (admitted (σ n)) A hAone hy⟩

theorem additiveA_original_middle_concrete_chamber_controls {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop)
    (selected : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 q)) :
    ∃ (η₀ : Space S.ordinaryDimension) (hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack)
      (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀)),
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
          (fun n => additiveAMiddleArguments C Q A (sequence (σ n)) (additiveAMiddleInput C A (sequence (σ n))))) ∧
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
              (additiveAMiddleInput C A (sequence (σ n)))) t = additiveAMiddleState C A (sequence (σ n)) t := by
  obtain ⟨η₀, hη₀, Q, hQ, ready⟩ :=
    additiveA_original_middle_forward_chamber_controls C working sequence admitted limit converges ratio selected
  exact ⟨η₀, hη₀, Q, hQ.concretePlans, ready⟩

def additiveA_remaining_middle_chamber {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) /
      (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop)
    (selected : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n))
        atTop (𝓝 q)) := by
  have hratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop :=
    ratio.congr' (Filter.Eventually.of_forall fun n => additiveA_layout_clock_ratio C (sequence n))
  have hselected : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 q) := by
    rcases selected with hlarge | ⟨q, hq, hfinite⟩
    · exact Or.inl (hlarge.congr' (Filter.Eventually.of_forall fun n =>
        additiveA_layout_inner_clock C (sequence n)))
    · exact Or.inr ⟨q, hq, hfinite.congr' (Filter.Eventually.of_forall fun n =>
        additiveA_layout_inner_clock C (sequence n))⟩
  exact additiveA_original_middle_concrete_chamber_controls C working sequence admitted limit
    converges hratio hselected


def additiveA_remaining_forward_middle_chamber {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) /
      (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop)
    (selected : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n))
        atTop (𝓝 q)) := by
  have hratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop atTop :=
    ratio.congr' (Filter.Eventually.of_forall fun n => additiveA_layout_clock_ratio C (sequence n))
  have hselected : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (C.layout (sequence n)).1) atTop (𝓝 q) := by
    rcases selected with hlarge | ⟨q, hq, hfinite⟩
    · exact Or.inl (hlarge.congr' (Filter.Eventually.of_forall fun n =>
        additiveA_layout_inner_clock C (sequence n)))
    · exact Or.inr ⟨q, hq, hfinite.congr' (Filter.Eventually.of_forall fun n =>
        additiveA_layout_inner_clock C (sequence n))⟩
  exact additiveA_original_middle_forward_chamber_controls C working sequence admitted limit
    converges hratio hselected

end Hilbert16.RawPackets
