import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Tracking under a genuine retained start -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {p : Retention X I} {clock : ℕ → ℕ}

theorem Retention.Starts.cofinal_clock (h : p.Starts clock) : Tendsto clock atTop atTop := by
  rcases h with ⟨eq,same,rfl⟩ | ⟨matched,_⟩
  · exact tendsto_id
  · exact matched.1.1.tendsto_atTop

/-- Coordinate retention at a genuine start sends every admitted
tracking sequence to a tracking sequence on the physical chart. -/
theorem Retention.Starts.project_tracks_PhysicalTracks (h : p.Starts clock)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ}
    (track : Tracks I.anchors.point I.b x s) :
    Tracks X.anchors.point X.b (p.project ∘ x) (clock ∘ s) := by
  refine ⟨h.cofinal_clock.comp track.1,?_ ,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro j
    have read := tendsto_pi_nhds.mp track.2.1 (p.ordinary j)
    simpa only [Retention.project, Function.comp_apply, Fin.append_left,p.base] using read
  · intro ε he
    filter_upwards [track.2.2 ε he,track.1.eventually h.project_anchors] with a ha hit j
    have value := congrFun hit (Fin.natAdd X.n j)
    simp only [Retention.project,Function.comp_apply,Fin.append_right] at value ⊢
    rw [← value]
    exact ha (p.free j)

/-- Actual segment input maps preserve tracking, including before
their final physical inverse correction has imposed exact hits. -/
theorem Segment.input_tracks (C : Segment X I E)
    {x : ℕ → Space (E.n+E.k)} {s : ℕ → ℕ}
    (track : Tracks E.anchors.point E.b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ E.field.core.realDomain) :
    Tracks X.anchors.point X.b (C.input ∘ x) (C.index ∘ s) :=
  C.initial.project_tracks_PhysicalTracks (C.earlier.tracks track inside)

#print axioms Retention.Starts.cofinal_clock
#print axioms Retention.Starts.project_tracks_PhysicalTracks
#print axioms Segment.input_tracks

end Hilbert16.CleanRoom
