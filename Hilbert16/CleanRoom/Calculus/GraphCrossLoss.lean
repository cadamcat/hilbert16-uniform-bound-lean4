import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.OrdinaryProducers.SectionBackgroundTransition
import Hilbert16.CleanRoom.Calculus.GraphNumericalSourceEvents
/-! # Numerical cross losses on a common graph family -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {test : PacketTest F n b R}

section Family

variable {ι : Type} (T : ControlledPacketTests F b R ι)
  {E : ∀ i, PacketEvaluation C (T.test i)} {E' : ∀ i, PacketEvaluation C' (T.test i)}

/-- A nonzero join source lies in the collar of that same selected join.
Source: `03-separation.tex:187–204`; `04-calculus.tex:416–429`. -/
theorem graph_source_join_collar {B : UniformPacketBounds T E'}
    (src : PacketSourceIndex B) {j : Fin m} (join : src.term.mechanism.joinIndex = some j)
    {z : ℂ} (hz : z ∈ src.active) : z ∈ ((T.test src.member).geometry.room src.sign j).collar := by
  have supported := src.term.support (PacketSourceIndex.value_ne_zero_of_mem_active hz)
  cases mechanism : src.term.mechanism with
  | cutoff => simp [mechanism, SourceMechanism.joinIndex] at join
  | join l earlier =>
    simp only [mechanism, SourceMechanism.joinIndex, Option.some.injEq] at join
    subst j
    simpa only [mechanism, SourceMechanism.region] using supported

/-- Scalar factor estimates at the regions where sources are active. A cutoff is
at or below its side and a join is on its own collar.
Source: `03-separation.tex:149–158,174–204`; `04-calculus.tex:407–429`. -/
def GraphBandScaleDomination (B : DifferentiatedPacketBounds T E) : Prop :=
  ∃ κ c : ℝ, 0 ≤ κ ∧ 0 ≤ c ∧
    (∀ i sign j z V, z ∈ ((T.test i).geometry.room sign j).belowSide →
      B.threshold.Ready (T.test i).path z.re →
      (∀ sign' (p l : Fin m), p ≤ l → z ∈ ((T.test i).geometry.room sign' p).domain →
        |(((T.test i).geometry.determination sign' p).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' p).scale l z) ≤ V) →
      (∀ sign' p, z ∈ ((T.test i).geometry.room sign' p).belowSide →
        z ∉ ((T.test i).geometry.room sign' p).fringe → (T.test i).path.enteringExceptional p ≤ V) →
      NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData κ c i sign j z V) ∧
    (∀ i sign j z V, z ∈ ((T.test i).geometry.room sign j).collar →
      B.threshold.Ready (T.test i).path z.re →
      (∀ sign' (p l : Fin m), j < p → p ≤ l → z ∈ ((T.test i).geometry.room sign' p).domain →
        |(((T.test i).geometry.determination sign' p).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' p).scale l z) ≤ V) →
      (∀ sign' p, j < p → z ∈ ((T.test i).geometry.room sign' p).belowSide →
        z ∉ ((T.test i).geometry.room sign' p).fringe → (T.test i).path.enteringExceptional p ≤ V) →
      JoinFactorsBoundedAt T E i j z (κ * V + c))

/-- Full-room scale control gives the active-region factor estimates. -/
theorem GraphBandScaleDomination.of_full {B : DifferentiatedPacketBounds T E}
    (full : NumericalChartFrameScaleDomination T B) : GraphBandScaleDomination T B := by
  obtain ⟨κ, c, κpos, cpos, cutoff, join⟩ := full
  exact ⟨κ, c, κpos, cpos, fun i sign j z V below => cutoff i sign j z V below.1,
    fun i _ j z V _ => join i j z V⟩

/-- The entering constants at one numerical threshold, on the same cutoff and join sources
as the differentiated packet. Source: `03-separation.tex:149–158,174–204`; `04-calculus.tex:407–429`. -/
def GraphEnteringCostsAt (B : DifferentiatedPacketBounds T E') (ε K : ℝ) (H : RateThreshold m) : Prop :=
  (∀ (src : PacketSourceIndex B.toUniformPacketBounds), src.term.mechanism.joinIndex = none →
    ∀ z ∈ src.active, H.Ready (T.test src.member).path z.re → ∀ sign j,
      z ∈ ((T.test src.member).geometry.room sign j).belowSide →
      z ∉ ((T.test src.member).geometry.room sign j).fringe →
      (T.test src.member).path.enteringExceptional j ≤ ε * src.term.cost z + K) ∧
  (∀ (src : PacketSourceIndex B.toUniformPacketBounds) j₀, src.term.mechanism.joinIndex = some j₀ →
    ∀ z ∈ src.active, H.Ready (T.test src.member).path z.re → ∀ sign j, j₀ < j →
      z ∈ ((T.test src.member).geometry.room sign j).belowSide →
      z ∉ ((T.test src.member).geometry.room sign j).fringe →
      (T.test src.member).path.enteringExceptional j ≤ ε * (T.test src.member).path.joinCost j₀ z.re + K)

/-- When the entering and self-source estimates use additional rate and gap comparisons,
the cross loss uses only those comparisons beyond the two original baselines.
Source: `04-calculus.tex:59–77,115–122,407–429,1068–1087`. -/
def GraphRateEnteringCosts (B : DifferentiatedPacketBounds T E') : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (K : ℝ) (H : RateThreshold m), CommonFar T H ∧
    ∀ c G, K ≤ c → (∀ v ∈ H.comparisons, v ∈ G.comparisons) →
    (∀ v ∈ B.threshold.comparisons, v ∈ G.comparisons) → GraphEnteringCostsAt T B δ c G

end Family

end Hilbert16.CleanRoom
