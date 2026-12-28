import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Selected anchor families under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Keep the exact subsequence, family, input paths and evaluations.
Source: 03-separation.tex:78–112; 04-calculus.tex:704–794. -/
def IndependentAnchorTests.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTargets C R}
    {expressions : List (RateExpression m)} (I : IndependentAnchorTests T expressions) :
    IndependentAnchorTests (T.ofOriginalRealLift C L hL) expressions where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := I.family
  evaluation := fun q => (I.evaluation q).reselectRealLift C L hL
  comparisons := I.comparisons
  coverage := I.coverage
  anchor_input := I.anchor_input
  anchor_room := I.anchor_room
  anchor_lift := I.anchor_lift
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree

/-- Preserve the selected uniform controls of the same anchor family.
Source: 02-flags.tex:581–727; 03-separation.tex:91–112,1335–1374. -/
def UniformAnchorGeometry.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTargets C R}
    {expressions : List (RateExpression m)} {I : IndependentAnchorTests T expressions}
    (G : UniformAnchorGeometry I) : UniformAnchorGeometry (I.reselectRealLift C L hL) where
  start := G.start
  path_bound := G.path_bound
  polylogPower := G.polylogPower
  polylog_bound := G.polylog_bound
  bufferPower := G.bufferPower
  buffer_bound := G.buffer_bound
  sideWeight := G.sideWeight
  side_weight_bound := G.side_weight_bound
  epsilon := G.epsilon
  epsilon_positive := G.epsilon_positive
  epsilon_fixed := G.epsilon_fixed

/-- Keep the scalar profile selected with the original input family.
Source: 04-calculus.tex:717–729,743–784. -/
def OrdinaryAnchorProfileData.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTargets C R}
    {expressions : List (RateExpression m)} {I : IndependentAnchorTests T expressions}
    (P : OrdinaryAnchorProfileData I) :
    OrdinaryAnchorProfileData (I.reselectRealLift C L hL) where
  scalar := P.scalar
  domain := P.domain
  start := P.start
  anchor := P.anchor
  range := P.range
  values := P.values
  control := P.control
  scalar_deriv := P.scalar_deriv
  scalar_taylor := P.scalar_taylor
  scalar_complex_jets := P.scalar_complex_jets

end Hilbert16.Blueprint
