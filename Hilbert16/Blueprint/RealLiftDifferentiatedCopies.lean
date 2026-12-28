import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FixedSourceLossEventRealLift
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceLossData
import Hilbert16.Blueprint.Systems
/-! # Literal differentiated bounds under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Keep the exact original finite bounds, fixed source data and numerical
loss events. All estimates refer to the same copied original source.
Source: 03-separation.tex:187–204; 04-calculus.tex:101–127,147–158,407–489. -/
def DifferentiatedPacketBounds.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (fun i => (E i).reselectRealLift C L hL) where
  toUniformPacketBounds := B.toUniformPacketBounds.reselectRealLift C L hL
  fixedSourceLossData := B.fixedSourceLossData.reselectRealLift C L hL
  sourceLossEvent := fixedSourceLossEvent_reselectRealLift C L hL
    B.toUniformPacketBounds B.fixedSourceLossData B.sourceLossEvent
  background_transition := fun l sign j t ht hm =>
    (B.background_transition l sign j t ht hm).reselectRealLift C L hL
  background_label_transition := fun l sign j α t ht hα hreq =>
    (B.background_label_transition l sign j α t ht hα hreq).reselectRealLift C L hL
  differentiated_background_join := B.differentiated_background_join

/-- Keep the exact finite request, family, evaluation and differentiated bounds.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,101–158. -/
def PacketPathState.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (S : PacketPathState C) : PacketPathState (C.reselectRealLift L hL) where
  request := S.request
  family := S.family
  evaluation := fun u => (S.evaluation u).reselectRealLift C L hL
  bounds := S.bounds.reselectRealLift C L hL

/-- Keep the same selected narrowed response, paths, domains and common controls.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,90–158. -/
def FlagPacketResponse.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketFlagEvaluation C (A.test i)} (P : FlagPacketResponse A E) :
    FlagPacketResponse A (fun i => (E i).reselectRealLift C L hL) where
  family := P.family
  evaluation := fun i => (P.evaluation i).reselectRealLift C L hL
  bounds := P.bounds.reselectRealLift C L hL
  same_inputs := P.same_inputs
  domain_subset := P.domain_subset
  side_weight := P.side_weight
  side_power := P.side_power
  epsilon := P.epsilon
  contours := P.contours
  side_defining := P.side_defining
  cutoff_overlap := P.cutoff_overlap
  threshold := P.threshold
  threshold_expressions := P.threshold_expressions
  seed_coverage := P.seed_coverage
  retained_threshold_expressions := P.retained_threshold_expressions
  family_threshold_expressions := P.family_threshold_expressions
  family_ready := P.family_ready
  family_logarithm := P.family_logarithm
  full_forward_ray := P.full_forward_ray
  lifts := P.lifts

end Hilbert16.Blueprint
