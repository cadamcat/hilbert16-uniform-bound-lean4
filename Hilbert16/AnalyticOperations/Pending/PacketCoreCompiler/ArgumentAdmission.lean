import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Positive.UniformPositivePacketBounds
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Argument admission from common positive packet estimates -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- On a common controlled family, positive convergence admits the actual
input tuple in the analytic argument domain. The ordinary room is chosen
once and the finite numerical threshold uses only existing expressions.
Admission is asserted on the usable part of the band. -/
theorem analytic_argument_of_common_bounds (H : RegularPacketOperation A B)
    {R : PacketRequest m n k b} {ι : Type}
    (tests : ControlledPacketTests F b R ι)
    (E : ∀ i p, PacketEvaluation (A.core i) (tests.test p))
    (bounds : ∀ i, UniformPositivePacketBounds (A.core i) (B i).zero.value tests (E i))
    (hzero : [] ∈ R.derivatives) :
    ∃ radius : ℝ, 0 < radius ∧ ∃ threshold : RateThreshold m,
      (∀ e ∈ threshold.comparisons,
        ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ p sign j z, z ∈ usablePacketBand (tests.test p) sign j →
        dist ((tests.test p).ordinary.value z) (fun j => (b j : ℂ)) < radius →
        (tests.test p).workingAnchor ≤ z.re → threshold.Ready (tests.test p).path z.re →
        (fun i => ((E i p).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ H.domain := by
  let base : ComplexSpace n := fun j => (b j : ℂ)
  let limit : ComplexSpace s := packetLimitTuple B base
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp H.domain_open limit H.limiting_tuple
  have htuple : ContinuousAt (packetLimitTuple B) base :=
    continuousAt_pi.2 fun i => ((B i).zero.analytic base (B i).zero.contains_germ).continuousAt
  obtain ⟨radius, hradius, hnear⟩ :=
    Metric.continuousAt_iff.mp htuple (ε / 2) (by positivity)
  have hconvergence : ∀ i, ∃ threshold : RateThreshold m,
      (∀ e ∈ threshold.comparisons,
        ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ p sign j z, z ∈ usablePacketBand (tests.test p) sign j →
        (tests.test p).workingAnchor ≤ z.re → threshold.Ready (tests.test p).path z.re →
        ‖((E i p).raw sign ⟨j.castSucc, 0⟩).jet [] z -
          (B i).zero.value ((tests.test p).ordinary.value z)‖ ≤ ε / 2 := by
    intro i
    obtain ⟨threshold, hexpressions, hbound⟩ :=
      (bounds i).ordinary_convergence [] hzero (by simp [OrdinaryDerivativeWord])
        (ε / 2) (by positivity)
    refine ⟨threshold, hexpressions, ?_⟩
    intro p sign j z hz ha ht
    simpa [complexIndependentJet, ordinaryCoefficientExtension, PacketTest.input] using
      hbound p sign j z hz ha ht
  choose thresholds hexpressions hbounds using hconvergence
  let threshold : RateThreshold m :=
    ⟨(List.finRange s).flatMap fun i => (thresholds i).comparisons⟩
  have hmem : ∀ i e, e ∈ (thresholds i).comparisons → e ∈ threshold.comparisons :=
    fun i e he => List.mem_flatMap.mpr ⟨i, by simp, he⟩
  refine ⟨radius, hradius, threshold, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
    exact hexpressions i e hi
  · intro p sign j z hz hordinary ha ht
    let actual : ComplexSpace s :=
      fun i => ((E i p).raw sign ⟨j.castSucc, 0⟩).jet [] z
    let current : ComplexSpace s := packetLimitTuple B ((tests.test p).ordinary.value z)
    have hclose : dist actual current ≤ ε / 2 := by
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).2
      intro i
      exact hbounds i p sign j z hz ha (fun e he => ht e (hmem i e he))
    have hcurrent : dist current limit < ε / 2 := hnear hordinary
    apply hball
    apply Metric.mem_ball.mpr
    calc
      dist actual limit ≤ dist actual current + dist current limit := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hclose hcurrent
      _ = ε := by ring

/-- The full open band always has points above its working side. A bound
restricted to the usable band therefore does not cover the full room. -/
theorem bandRoom_has_buffer_point {sign : Bool} (room : BandRoom sign)
    (u : ℝ) (hu : room.start < u) :
    ∃ z : ℂ, z.re = u ∧ z ∈ room.domain ∧ z ∉ room.belowSide := by
  let z := atHeight sign u (room.side u + room.sideWidth u)
  have hre : z.re = u := by simp [z, atHeight]
  have hheight : signedHeight sign z = room.side u + room.sideWidth u := by
    cases sign <;> simp [z, atHeight, signedHeight, lateralSign]
  have hside := room.side_positive u hu
  have hcollar := room.collar_positive u hu
  have hordered := room.ordered u hu
  have hdomain : z ∈ room.domain := by
    change room.start < z.re ∧ room.lower z.re < signedHeight sign z ∧
      signedHeight sign z < room.upper z.re
    rw [hre, hheight]
    exact ⟨hu, by linarith [hordered.1, hordered.2.1], hordered.2.2⟩
  refine ⟨z, hre, hdomain, ?_⟩
  intro hz
  have hle := hz.2
  rw [hre, hheight] at hle
  linarith

/-- Keeping the working side prevents a full new room from lying inside
the old usable band, even when the new start and buffer widths change. -/
theorem fullRoom_not_subset_usable_of_same_side {sign : Bool}
    (old new : BandRoom sign)
    (hside : ∀ u, new.start < u → old.start < u → new.side u = old.side u) :
    ¬ new.domain ⊆ old.belowSide := by
  let u := max new.start old.start + 1
  have hnew : new.start < u := by dsimp [u]; linarith [le_max_left new.start old.start]
  have hold : old.start < u := by dsimp [u]; linarith [le_max_right new.start old.start]
  obtain ⟨z, hre, hz, hn⟩ := bandRoom_has_buffer_point new u hnew
  intro hsub
  have hle := (hsub hz).2
  apply hn
  refine ⟨hz, ?_⟩
  rw [hre, hside u hnew hold]
  simpa only [hre] using hle

/-- A positive-estimate response retains the old working side, so its
full room cannot be admitted by inclusion into the old usable band. -/
theorem response_fullRoom_not_subset_usable
    {Q : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {tests : ControlledPacketTests F b R ι}
    {E : ∀ p, PacketEvaluation Q (tests.test p)}
    (response : PacketResponse tests E) (p : ι) (sign : Bool) (j : Fin m) :
    ¬ ((response.family.test p).geometry.room sign j).domain ⊆
      usablePacketBand (tests.test p) sign j := by
  apply fullRoom_not_subset_usable_of_same_side
  intro u hnew hold
  exact (response.contours p sign j u hnew hold).2

end Hilbert16.AnalyticOperations
