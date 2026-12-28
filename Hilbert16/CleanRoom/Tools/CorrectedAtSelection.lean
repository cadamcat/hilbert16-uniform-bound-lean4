import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Restricting the corrected-input tests to a common clock

All earlier corrections continue to be tested at the same primitive
points after a further cofinal selection. Source: `04-calculus.tex:1109–1117`,
`05-elimination.tex:636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {V Y : Endpoint source}

/-- Keep each actual corrected test on a further common selection. -/
theorem correctedAt.select {g : Retention V.first Y} {v t u : ℕ → ℕ}
    (h : correctedAt g v t) (hu : StrictMono u) : correctedAt g (v ∘ u) (t ∘ u) := by
  intro C start later adjust
  obtain ⟨y,read,added,⟨B,hB⟩,r,hr,room⟩ := h C start later adjust
  refine ⟨y ∘ u,fun a => read (u a),fun a i fresh => added (u a) i fresh,?_,r,hr,?_⟩
  · exact ⟨reindex B u hu,congrArg (fun f => f ∘ u) hB⟩
  · exact hu.tendsto_atTop.eventually room

#print axioms correctedAt.select

end Hilbert16.CleanRoom.FloorPlan
