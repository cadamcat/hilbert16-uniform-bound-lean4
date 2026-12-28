import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The inverse graph of the actual regular square of a stage -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}
  {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- The regular square of the stage, formed from its indexed positive slots, has a
real branch and a fixed lifted graph, with orders fixed before every later finite
request, that serves every such request whose box lies in the graph room, on comparison
tubes at every forward target of every admitted controlled family, with any two servings
agreeing. The new backgrounds and the solved
coordinates are packet cores on this graph whose planned responses are uniform on full
forward domains: this pays their differentiated estimates, including the anti-CR source
precision of the new sheets.
Source: `04-calculus.tex:46–77,210–241,662–694,795–1004,1068–1087`. -/
def InverseGraphOnComparisonTubes (H : StageHistory origin Y B)
    (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices) : Prop :=
  ∃ (room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg))
    (branch : RealOrdinaryBranch room.problem)
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    (previous broadOrder identify : ℕ) (marking : ComparisonMarking F b graph.Lift),
    ComparisonGraphMarked graph previous broadOrder identify marking ∧
    ∃ (tails : AmbientCoefficientTails (Stage.system Y indices H.ready reg))
      (basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg))
      (library : OldImplicitTailLibrary (Stage.system Y indices H.ready reg) tails basis)
      (atlas : ImplicitTailAtlases library graph) (packet : ImplicitGraphPacketAtlases atlas),
      UniformDatumLaw packet.context ∧ (∀ j, UniformDatumLaw (packet.coordinate j)) ∧
      ComparisonPacketRequests graph broadOrder identify marking packet

#print axioms InverseGraphOnComparisonTubes

end Hilbert16.CleanRoom
