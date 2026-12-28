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
import Hilbert16.ExponentialMonomial.DisplayedRawSourceData
import Hilbert16.ExponentialMonomial.DisplayedSourceCount
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Original source identities of displayed raw decompositions

Source: 03-separation.tex:174–204; 04-calculus.tex:407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A retained product records its actual input source, both numerical factors,
the unchanged cost, join index and active-domain inclusion. -/
def DisplayedSourceOrigin {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (i : ι) (sign : Bool) (band : Fin m) (H : RateThreshold m) (lambda : ℝ)
    {C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E' : PacketEvaluation C' T}
    (t : PacketSource E' sign band H) : Prop :=
  ∃ sb : PacketSourceIndex B,
    sb.member = i ∧ sb.sign = sign ∧ sb.band = band ∧
    t.mechanism.joinIndex = sb.term.mechanism.joinIndex ∧
    t.cost = sb.term.cost ∧ t.precision = lambda * sb.term.precision ∧
    t.costLower = sb.term.costLower ∧
    ∀ z ∈ ((A.test i).geometry.room sign band).domain,
      H.Ready (A.test i).path z.re → t.value z ≠ 0 → z ∈ sb.active

/-- Raw decompositions and their original-source certificates are selected together. -/
structure DisplayedRawSourceDataWithOrigins
    (C : PacketCore Tag F n b) (gamma : Space m)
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
    (H : RateThreshold m) (lambda K : ℝ)
    extends DisplayedRawSourceData C gamma scaleCoeff scaleRep h_src A E B hL
      i sign band rawSign label word direction H lambda K where
  origin : ∀ q, DisplayedSourceOrigin B.toUniformPacketBounds i sign band H lambda
    (decomposition.source q)

end Hilbert16.ExponentialMonomial
