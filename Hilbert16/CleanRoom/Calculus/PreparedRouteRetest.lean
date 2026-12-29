import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.RetestSeries
/-! # Retaining the names and positions of a prepared calculation -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.FlagSequences Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {later : LaterWordsFamily} {source : RootCertificate P A}

/-- The selected insertion identifies the old scale, ordinary, free
and scalar names. The old dependent nodes use the original triangular
coefficients. Source: `02-flags.tex:94–130`; `04-calculus.tex:1107–1137`. -/
structure PreparedRetention (E D : PreparedEndpoint later source) where
  node : Fin E.m ↪o Fin D.m
  free : Fin E.k ↪o Fin D.k
  ordinary : Fin E.n ↪ Fin D.n
  slot : Fin (E.d + 1) ↪o Fin (D.d + 1)
  zero : slot 0 = 0
  base : ∀ i, D.b (ordinary i) = E.b i
  original : ∀ i, node (E.chain.rootMap.oldNode i) = D.chain.rootMap.oldNode i
  originalFree : ∀ i, free (E.oldFree i) = D.oldFree i
  freeNode : ∀ i, node (E.F.freeNode i) = D.F.freeNode (free i)
  dependent : ∀ i, i ∉ range E.F.freeNode → node i ∉ range D.F.freeNode
  coefficients : ∀ i, i ∉ range E.F.freeNode → ∀ j,
    D.F.coefficient (node i) (node j) = E.F.coefficient i j
  unused : ∀ i, i ∉ range E.F.freeNode → ∀ j, j ∉ range node → D.F.coefficient (node i) j = 0

namespace PreparedRetention

variable {E D : PreparedEndpoint later source} (p : PreparedRetention E D)

end PreparedRetention

end Hilbert16.CleanRoom
