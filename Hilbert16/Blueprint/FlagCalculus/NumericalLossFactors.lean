import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-!
# Numerical factor bounds at packet sources

Pointwise factor bounds and their common threshold event retain the same
source data and normalization functions at every positive loss level.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- Bounds for the finite factors at one cutoff point, with numerical loss
level and additive constant. Requested labels, words and domains are retained.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–415. -/
def NumericalLossFactorsAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U) (epsilon c : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ) : Prop :=
  (∀ sign' α, (A.test i).MainLossDemandAt R sign' α z → ∀ word ∈ R.derivatives,
    z ∈ (E i).lossDomain sign' α →
      logPlusNorm (((E i).raw sign' α).jet word z) ≤ epsilon * cost + c) ∧
  (∀ sign' (j' : Fin m) (α : Space j'.val) l,
    RequestedBackgroundLabel R sign' j' α l → ∀ word ∈ R.derivatives,
    (A.test i).BackgroundDemandAt R l sign' ⟨j'.castSucc, α⟩ z →
    z ∈ (E i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ →
      logPlusNorm (((E i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet word z) ≤
        epsilon * cost + c) ∧
  (∀ l word, word ∈ R.derivatives →
    logPlusNorm (((E i).background sign j l).jet word z) ≤ epsilon * cost + c) ∧
  (∀ r (hr : r ∈ R.normalizations), r.band = j → ∀ word,
    word ∈ R.derivatives →
      logPlusNorm ((D.normalization i sign r hr).jet word z) ≤ epsilon * cost + c)

/-- Current normalizations retain their fixed scale coefficient; later
normalizations and factors use the numerical join loss budget.
Source: 03-separation.tex:187–204; 04-calculus.tex:416–429. -/
def NumericalJoinLossFactorsAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U) (epsilon c w : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  (∀ r (hr : r ∈ R.normalizations), r.band = j → ∀ word ∈ R.derivatives,
    z ∈ ((A.test i).geometry.room sign j).collar →
    logPlusNorm ((D.normalization i sign r hr).jet word z) ≤
      w * (((A.test i).geometry.determination sign j).scale j z).re +
        epsilon * (A.test i).path.joinCost j z.re + c) ∧
  (∀ r (hr : r ∈ R.normalizations), j < r.band → ∀ word ∈ R.derivatives,
    z ∈ ((A.test i).geometry.room sign r.band).domain →
    logPlusNorm ((D.normalization i sign r hr).jet word z) ≤
      epsilon * (A.test i).path.joinCost j z.re + c) ∧
  JoinFactorsBoundedAt A E i j z (epsilon * (A.test i).path.joinCost j z.re + c)

/-- Numerical factor bounds of one packet at an active source of another,
ready at the additional threshold, with the source's own cost and join band.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–429. -/
def NumericalCrossLossAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C' (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U)
    {U' : UniformPacketBounds A E'} (src : PacketSourceIndex U')
    (H : RateThreshold m) (epsilon c w : ℝ) : Prop :=
  (src.term.mechanism.joinIndex = none → ∀ z ∈ src.active,
    H.Ready (A.test src.member).path z.re →
      NumericalLossFactorsAt U D epsilon c src.member src.sign src.band z (src.term.cost z)) ∧
    ∀ j, src.term.mechanism.joinIndex = some j → ∀ z ∈ src.active,
      H.Ready (A.test src.member).path z.re →
        NumericalJoinLossFactorsAt U D epsilon c w src.member src.sign j z

/-- Common numerical cross-loss tails for fixed source witnesses and a fixed
join weight. Both baseline thresholds are retained before a bound is used.
Source: 04-calculus.tex:59–70,407–429. -/
def FixedCrossLossEvent {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C' (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U)
    (U' : UniformPacketBounds A E') (weight : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → EventuallyInFamilyThreshold A (fun K H =>
    0 ≤ K ∧
    ((∀ e ∈ U.threshold.comparisons, e ∈ H.comparisons) →
      (∀ e ∈ U'.threshold.comparisons, e ∈ H.comparisons) →
      ∀ src : PacketSourceIndex U', NumericalCrossLossAt U D src H epsilon K weight))


/-- A fixed linear numerical factor transport on fixed input and output
witnesses. Its coefficients precede all later loss levels and constants;
current join weights are retained. Source: 04-calculus.tex:407–429. -/
def NumericalCrossFactorTransport {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {R R' : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {A' : ControlledPacketTests F b R' ι}
    {E' : ∀ i, PacketEvaluation C' (A'.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U)
    (U' : UniformPacketBounds A' E') (D' : FixedSourceLossData A' E' U') : Prop :=
  ∃ kappa c0 : ℝ, 0 ≤ kappa ∧ 0 ≤ c0 ∧
    (∀ eta c etaS cS : ℝ, 0 ≤ eta → 0 ≤ c → 0 ≤ etaS → 0 ≤ cS →
      ∀ i sign (j : Fin m) z cost,
        z ∈ ((A.test i).geometry.room sign j).domain →
        (∀ sign' (j' l : Fin m), j' ≤ l →
          z ∈ ((A.test i).geometry.room sign' j').domain →
          |(((A.test i).geometry.determination sign' j').scale l z).re| +
              logPlusNorm (((A.test i).geometry.determination sign' j').scale l z) ≤
            etaS * cost + cS) →
        NumericalLossFactorsAt U D eta c i sign j z cost →
        NumericalLossFactorsAt U' D' (kappa * (eta + etaS))
          (kappa * (c + cS) + c0) i sign j z cost) ∧
    (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ w i sign (j : Fin m) z,
      NumericalJoinLossFactorsAt U D eta c w i sign j z →
      NumericalJoinLossFactorsAt U' D' (kappa * eta) (kappa * c + c0) w i sign j z)

/-- Cross losses at one fixed ordered pair, with the current join losses paid
from the precision of the packet supplying the source. The weight and its
reserve inequality precede every numerical loss cut.
Source: 03-separation.tex:187–204; 04-calculus.tex:416–429. -/
structure SourceCrossLossBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C' (A.test i)}
    (B : SourceControlledPacketBounds A E) (B' : SourceControlledPacketBounds A E') where
  joinWeight : ℝ
  joinWeight_nonnegative : 0 ≤ joinWeight
  join_precision_room : ∀ (src : PacketSourceIndex B'.toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
      joinWeight * (A.test src.member).geometry.constant *
          (A.test src.member).geometry.epsilon j ≤
        B'.fixedSourceLossData.joinReserve * (src.term.precision * src.term.costLower)
  event : FixedCrossLossEvent B.toUniformPacketBounds B.fixedSourceLossData
    B'.toUniformPacketBounds joinWeight

end Hilbert16.Blueprint
