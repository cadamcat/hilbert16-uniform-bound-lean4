import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentAdmission
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Positive.UniformPositivePacketBounds
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Common finite derivative bounds for the analytic operation -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Metric

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- Every finite derivative order has one common bound on a fixed closed
argument ball inside the operation's actual domain. -/
theorem exists_argument_jet_bounds (H : RegularPacketOperation A B) (N : ℕ) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      closedBall (packetLimitTuple B (fun j => (b j : ℂ))) δ ⊆ H.domain ∧
      ∀ (p : ℕ), p ≤ N → ∀ (color : Fin p → Fin s) z,
        z ∈ closedBall (packetLimitTuple B (fun j => (b j : ℂ))) δ →
        ‖analyticCoordinateJet (List.ofFn color) H.value z‖ ≤ M := by
  classical
  let z₀ := packetLimitTuple B (fun j => (b j : ℂ))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp H.domain_open z₀ H.limiting_tuple
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsub : closedBall z₀ δ ⊆ H.domain := by
    intro z hz
    apply hball
    exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by dsimp [δ]; linarith))
  let Index := Σ p : Fin (N + 1), Fin p.val → Fin s
  let J : ComplexSpace s → (Index → ℂ) := fun z q =>
    analyticCoordinateJet (List.ofFn q.2) H.value z
  have hJ : ContinuousOn J (closedBall z₀ δ) :=
    continuousOn_pi.mpr fun q =>
      (analyticCoordinateJet_on (List.ofFn q.2) H.analytic).continuousOn.mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ δ).exists_bound_of_continuousOn hJ
  refine ⟨δ, max M 1, hδ, by positivity, hsub, ?_⟩
  intro p hp color z hz
  let q : Index := ⟨⟨p, by omega⟩, color⟩
  exact (norm_le_pi_norm (J z) q).trans ((hM z hz).trans (le_max_left M 1))

/-- On one supplied common controlled family, all finite operation jets
are bounded after one ordinary radius and one finite numerical threshold.
The assertion is on the usable part of each original band. -/
theorem analytic_jets_of_common_bounds (H : RegularPacketOperation A B) (N : ℕ)
    {R : PacketRequest m n k b} {ι : Type}
    (tests : ControlledPacketTests F b R ι)
    (E : ∀ i q, PacketEvaluation (A.core i) (tests.test q))
    (bounds : ∀ i, UniformPositivePacketBounds (A.core i) (B i).zero.value tests (E i))
    (hzero : [] ∈ R.derivatives) :
    ∃ radius M : ℝ, 0 < radius ∧ 0 < M ∧ ∃ threshold : RateThreshold m,
      (∀ e ∈ threshold.comparisons,
        ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign j z, z ∈ usablePacketBand (tests.test q) sign j →
        dist ((tests.test q).ordinary.value z) (fun j => (b j : ℂ)) < radius →
        (tests.test q).workingAnchor ≤ z.re → threshold.Ready (tests.test q).path z.re →
        (fun i => ((E i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ H.domain ∧
          ∀ (p : ℕ), p ≤ N → ∀ (color : Fin p → Fin s),
            ‖analyticCoordinateJet (List.ofFn color) H.value
              (fun i => ((E i q).raw sign ⟨j.castSucc, 0⟩).jet [] z)‖ ≤ M := by
  let base : ComplexSpace n := fun j => (b j : ℂ)
  let limit : ComplexSpace s := packetLimitTuple B base
  obtain ⟨δ, M, hδ, hM, hdomain, hjets⟩ := exists_argument_jet_bounds H N
  have htuple : ContinuousAt (packetLimitTuple B) base :=
    continuousAt_pi.mpr fun i => ((B i).zero.analytic base (B i).zero.contains_germ).continuousAt
  obtain ⟨radius, hradius, hnear⟩ :=
    Metric.continuousAt_iff.mp htuple (δ / 2) (by positivity)
  have hconvergence : ∀ i, ∃ threshold : RateThreshold m,
      (∀ e ∈ threshold.comparisons,
        ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign j z, z ∈ usablePacketBand (tests.test q) sign j →
        (tests.test q).workingAnchor ≤ z.re → threshold.Ready (tests.test q).path z.re →
        ‖((E i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
          (B i).zero.value ((tests.test q).ordinary.value z)‖ ≤ δ / 2 := by
    intro i
    obtain ⟨threshold, hexpressions, hbound⟩ :=
      (bounds i).ordinary_convergence [] hzero (by simp [OrdinaryDerivativeWord])
        (δ / 2) (by positivity)
    refine ⟨threshold, hexpressions, ?_⟩
    intro q sign j z hz ha ht
    simpa [complexIndependentJet, ordinaryCoefficientExtension, PacketTest.input] using
      hbound q sign j z hz ha ht
  choose thresholds hexpressions hbounds using hconvergence
  let threshold : RateThreshold m :=
    ⟨(List.finRange s).flatMap fun i => (thresholds i).comparisons⟩
  have hmem : ∀ i e, e ∈ (thresholds i).comparisons → e ∈ threshold.comparisons :=
    fun i e he => List.mem_flatMap.mpr ⟨i, by simp, he⟩
  refine ⟨radius, M, hradius, hM, threshold, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
    exact hexpressions i e hi
  · intro q sign j z hz hordinary ha ht
    let actual : ComplexSpace s :=
      fun i => ((E i q).raw sign ⟨j.castSucc, 0⟩).jet [] z
    let current : ComplexSpace s := packetLimitTuple B ((tests.test q).ordinary.value z)
    have hclose : dist actual current ≤ δ / 2 := by
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ / 2)).mpr
      intro i
      exact hbounds i q sign j z hz ha (fun e he => ht e (hmem i e he))
    have hcurrent : dist current limit < δ / 2 := hnear hordinary
    have hactual : actual ∈ closedBall limit δ := by
      apply mem_closedBall.mpr
      calc
        dist actual limit ≤ dist actual current + dist current limit := dist_triangle _ _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add hclose hcurrent.le
        _ = δ := by ring
    exact ⟨hdomain hactual, fun p hp color => hjets p hp color actual hactual⟩

end Hilbert16.AnalyticOperations
