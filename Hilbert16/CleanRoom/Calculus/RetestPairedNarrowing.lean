import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Tools.JointLawSampleLocalRawDomains
import Hilbert16.CleanRoom.Calculus.RateFamily
/-! # Retaining a pair of reached ordinary room restrictions -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def Endpoint.narrowTo (E : Endpoint source)
    (U : Set (Space E.n)) (W : Set (Space E.k)) (cut : Stage.cuttable E.slots U W)
    (anchors : ∀ a, E.anchors.point a ∈ productSet U W) : Endpoint source :=
  (StageChain.narrow E.history.chain U W cut anchors).endpoint

variable {E D : Endpoint source} (p : Retention E D)
  {U : Set (Space E.n)} {W : Set (Space E.k)} {U' : Set (Space D.n)} {W' : Set (Space D.k)}
  (oldCut : Stage.cuttable E.slots U W) (newCut : Stage.cuttable D.slots U' W')
  (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U W)
  (newAnchors : ∀ a, D.anchors.point a ∈ productSet U' W')

private def Retention.narrow :
    Retention (E.narrowTo U W oldCut oldAnchors) (D.narrowTo U' W' newCut newAnchors) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

end Hilbert16.CleanRoom
