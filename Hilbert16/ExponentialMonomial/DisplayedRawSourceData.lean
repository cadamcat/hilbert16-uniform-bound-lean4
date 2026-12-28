import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCount
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Certified raw decompositions with the original common constants -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- One raw decomposition carries all certificates required by the original
raw-source input, with a common threshold and retained precision fraction.
Source: 03-separation.tex:174–205; 04-calculus.tex:95–109,407–452. -/
structure DisplayedRawSourceData {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    {kappa kappa' : ℝ}
    (hL : DisplayedRawLoss F C gamma scaleCoeff scaleRep h_src A E B kappa kappa')
    (i : ι) (sign : Bool) (band : Fin m) (rawSign : Bool) (label : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (H : RateThreshold m) (lambda K : ℝ) where
  /-- The actual raw defect is exactly the sum of these supported terms.
  Source: 03-separation.tex:174–205; 04-calculus.tex:407–452. -/
  decomposition : SourceDecomposition
    (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i))
    sign band (PacketAtom.raw rawSign label) word direction H
  /-- All literal source positions fit the common original finite request.
  Source: 04-calculus.tex:95–109,407–452. -/
  count_le : decomposition.count ≤ displayedSourceExpansionCount C gamma
    (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q) * B.sourceCount
  /-- One common positive precision fraction is retained in every term.
  Source: 03-separation.tex:197–205; 04-calculus.tex:407–452. -/
  precision_le : ∀ q, lambda * B.sourcePrecision ≤ (decomposition.source q).precision
  /-- Each original cost lower comparison dominates the retained fraction.
  Source: 03-separation.tex:187–205; 04-calculus.tex:407–452. -/
  costLower_le : ∀ q, lambda * B.sourcePrecision ≤ (decomposition.source q).costLower
  /-- Every original prefactor pays the same coefficient constant.
  Source: 04-calculus.tex:407–452. -/
  prefactor_le : ∀ q, (decomposition.source q).prefactor ≤ B.constant * Real.exp K
  /-- One numerical certificate at a common cut controls every fixed term.
  Source and coefficient choices precede all loss levels.
  Source: 03-separation.tex:187–205; 04-calculus.tex:407–452. -/
  losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ cut : RateThreshold m,
    NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c cut →
    ∀ q, DisplayedTermLosses F C gamma scaleCoeff scaleRep h_src A E i
      (.raw rawSign label) (decomposition.source q) (kappa * eta) (kappa * c + kappa')
      B.joinWeight (B.joinReserve / lambda) cut
  /-- Every cutoff term keeps its actual original base source and cost.
  Source: 03-separation.tex:174–205; 04-calculus.tex:407–452. -/
  base : ∀ q, (decomposition.source q).mechanism.joinIndex = none →
    ∃ sb : PacketSourceIndex B.toUniformPacketBounds,
      sb.term.mechanism.joinIndex = none ∧ sb.member = i ∧ sb.sign = sign ∧ sb.band = band ∧
      ∀ z ∈ ((A.test i).geometry.room sign band).domain,
        H.Ready (A.test i).path z.re → (decomposition.source q).value z ≠ 0 →
        z ∈ sb.active ∧ (decomposition.source q).cost z = sb.term.cost z
  /-- Every join term keeps its original base source and exact reserve bound.
  Source: 03-separation.tex:197–205; 04-calculus.tex:407–452. -/
  join_base : ∀ q (j : Fin m), (decomposition.source q).mechanism.joinIndex = some j →
    ∃ sb : PacketSourceIndex B.toUniformPacketBounds,
      sb.term.mechanism.joinIndex = some j ∧ sb.member = i ∧ sb.sign = sign ∧ sb.band = band ∧
      B.joinReserve * (sb.term.precision * sb.term.costLower) ≤
        (B.joinReserve / lambda) *
          ((decomposition.source q).precision * (decomposition.source q).costLower) ∧
      ∀ z ∈ ((A.test i).geometry.room sign band).domain,
        H.Ready (A.test i).path z.re → (decomposition.source q).value z ≠ 0 → z ∈ sb.active

end Hilbert16.ExponentialMonomial
