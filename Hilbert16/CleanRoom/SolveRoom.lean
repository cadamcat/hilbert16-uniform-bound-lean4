import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # Rooms after a regular solve at displaced free inputs

The room of the solved chart contains the erased points of every old
regime along a tail. Displaced points of the old room near the anchors
form such a regime along a subsequence, so the solved room retains
them at once. Source: `04-calculus.tex:223–241,998–1105`,
`05-elimination.tex:96–98,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage.Solution

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y indices}
  (J : Solution Y indices ready reg)

theorem eraseGraphState_append (v : Space k) :
    eraseGraphState (Fin.append (Fin.append b u) v : Space ((n + q) + k)) = Fin.append b v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [eraseGraphState, Fin.append_left]
  · simp only [eraseGraphState, Fin.append_right]

/-- The solved room contains the erased point of every old room point on
a fixed ordinary ball about the base whose free inputs lie within a fixed
distance of those of the anchors. -/
theorem room_near (A : PacketRegimeWitness (Y 0).core) (E : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ (Y 0).core.realDomain,
      (∀ j, dist (x (Fin.castAdd k j)) (Fin.append b u j) < r) →
      (∀ i, |x (Fin.natAdd (n + q) i) - A.point a (Fin.natAdd (n + q) i)| ≤ E) →
      eraseGraphState x ∈ (J.scalar 0).core.realDomain := by
  refine ordinary_free_box A (fun x => eraseGraphState x ∈ (J.scalar 0).core.realDomain)
    (fun B => ?_) E
  obtain ⟨O', _, targets⟩ := (J.2.2.2.property.2.1 0).cofinal (PacketRequest.nonempty m (n + q) k (Fin.append b u)).some
  refine packetRegime_eventually_of_targets B O'
    (fun x => eraseGraphState x ∈ (J.scalar 0).core.realDomain) (fun T => ?_)
  exact targets T

/-- The solved free domain retains every old free point within a fixed
distance of the free inputs of the anchors. -/
theorem free_near (A : PacketRegimeWitness (Y 0).core) (E : ℝ) :
    ∀ᶠ a in atTop, ∀ v ∈ (Y 0).core.freeDomain,
      (∀ i, |v i - A.point a (Fin.natAdd (n + q) i)| ≤ E) →
      v ∈ (J.scalar 0).core.freeDomain := by
  obtain ⟨r, hr, room⟩ := J.room_near A E
  filter_upwards [room] with a ha v hv near
  have hx : (Fin.append (Fin.append b u) v : Space ((n + q) + k)) ∈ (Y 0).core.realDomain := by
    refine ((Y 0).core.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [Fin.append_left] using (Y 0).core.ordinary_contains
    · simpa only [Fin.append_right] using hv
  have mem := ha _ hx (fun j => by simpa only [Fin.append_left, dist_self] using hr)
    (fun i => by simpa only [Fin.append_right] using near i)
  rw [eraseGraphState_append] at mem
  simpa only [Fin.append_right] using
    (((J.scalar 0).core.real_domain_product _).mp mem).2

#print axioms eraseGraphState_append
#print axioms room_near
#print axioms free_near

end Hilbert16.CleanRoom.Stage.Solution
