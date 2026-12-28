import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # A decrease of the leading order after selection -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- The immediate exits and the smaller-order case of the
directional induction. Source: `05-elimination.tex:790–816`. -/
def ScheduledBelow (D : ScheduledPreparedEndpoint source) (i : Fin (D.d+1)) (p : ℕ) :=
  (D.slots i).core.tree.array.IsZero ∨
    ∃ G : ScheduledLeading D i, G.germ D.b ≠ 0 ∨ ∃ r < p, G.Order r

theorem ScheduledBelow.select {i : Fin (D.d+1)} {p : ℕ} (h : ScheduledBelow D i p)
    (s : ℕ → ℕ) (hs : StrictMono s) : ScheduledBelow (D.selectAnchors s hs) i p := by
  rcases h with van | ⟨G, alt⟩
  · exact Or.inl van
  exact Or.inr ⟨⟨G.exponent, G.first, G.germ, G.analytic, G.coefficient⟩, alt⟩

#print axioms ScheduledBelow.select

end Hilbert16.CleanRoom.Route
