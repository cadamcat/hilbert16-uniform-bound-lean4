import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ModifiedTargets
import Hilbert16.CleanRoom.Calculus.RealLimitRadius
import Hilbert16.CleanRoom.Calculus.UniformOrdinaryJets
/-! # Product rooms for the real branch

The independent inputs of a solved chart run in the product of an ordinary neighbourhood and an open free
set. The product lies in the source of the real branch and all chosen targets reach it. The free factor can
be taken to contain every free point over which one ordinary neighbourhood lies in the source.
Source: `04-calculus.tex:561–586,675–687,825–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- A product room for a real branch: an ordinary neighbourhood inside a given one and an open free set
whose product lies in the source of the branch and is reached by all chosen targets.
Source: `04-calculus.tex:675–687,825–855`. -/
structure GraphProductRoom (R : PacketRealImplicitRoom S) (D : Set (Space n)) where
  ordinary : Set (Space n)
  free : Set (Space k)
  ordinary_open : IsOpen ordinary
  contains : b ∈ ordinary
  inside : ordinary ⊆ D
  free_open : IsOpen free
  source : ∀ y : Space (n + k), packetOrdinaryInput y ∈ ordinary → packetFreeInput y ∈ free → y ∈ R.problem.sourceDomain
  cofinal : ∀ Q : PacketRequest m (n + q) k (Fin.append b u), ∃ Q', Q.Refines Q' ∧
    ∀ T : PacketTargets S.context Q', ∀ᶠ a in atTop,
      packetOrdinaryInput (eraseGraphState (T.point a)) ∈ ordinary ∧
        packetFreeInput (eraseGraphState (T.point a)) ∈ free

end Hilbert16.CleanRoom
