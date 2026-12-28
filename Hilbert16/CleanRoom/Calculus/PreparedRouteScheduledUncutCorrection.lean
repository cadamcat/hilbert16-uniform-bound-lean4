import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeDisplacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAdjust
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Lifting vanishing displacements without separate cuts -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D R S : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}

theorem step.noCut {i j : Instruction} (h : p.step i j) (old : i.NoCut) : j.NoCut := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩ |
    ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, _⟩ |
    ⟨_, _, _, _, rfl, rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact True.intro | exact old

private theorem noCut_of_matches {sub : ℕ → ℕ} {compare : SlotComparison source}
    {ps : List (ScheduledPreparedPosition source (E.n + E.k))}
    {qs : List (ScheduledPreparedPosition source (D.n + D.k))}
    (pairs : List.Forall₂ (fun x y => p.PositionMatch sub x y compare) ps qs)
    (recipe : ScheduledPreparedPosition.AllSteps ps Instruction.NoCut) :
    ScheduledPreparedPosition.AllSteps qs Instruction.NoCut := by
  induction pairs with
  | nil => intro i hi; exact (List.not_mem_nil hi).elim
  | @cons a b xs ys pair _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | later
    · obtain ⟨g, seq, _, _, action, _, _⟩ := pair
      exact action.noCut (recipe _ List.mem_cons_self)
    · exact ih (fun q hq => recipe q (List.mem_cons_of_mem _ hq)) i later

/-- The matched calculation is again of the same kind. A possible
extra initial cofinal selection changes no ordinary variable.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:254–269`. -/
theorem Chronological.noCut {sub : ℕ → ℕ} {compare : SlotComparison source}
    (paired : p.Chronological sub compare) (recipe : E.NoCut) : D.NoCut := by
  obtain ⟨_, _, skip, bound, selected, matched⟩ := paired
  have rest := noCut_of_matches matched recipe
  have cases : skip = 0 ∨ skip = 1 := by omega
  rcases cases with rfl | rfl
  · exact rest
  · have first := selected rfl
    unfold ScheduledPreparedEndpoint.NoCut
    unfold ScheduledPreparedEndpoint.instructions at first
    cases path : D.path with
    | nil => intro i hi; exact (List.not_mem_nil hi).elim
    | cons a xs =>
      rw [path] at rest first
      have head : a.instruction = .select := by simpa using first
      intro i hi
      rcases List.mem_cons.mp hi with rfl | later
      · rw [head]
        exact True.intro
      · exact rest i later

/-- All automatically selected storage restrictions and regular solves
retain enough room in the free directions added since the original
chart. Only the original coordinates must be fixed by the correction.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400`. -/
theorem replayAt_adjust_uncut (g : ScheduledPreparedRetention R S) {u v : ℕ → ℕ}
    (formation : Route.ScheduledPreparedFormationOn source) (uncut : E.NoCut)
    (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (prior : g.ReplayAt E u v) : g.ReplayAt (E.adjustCoordinates offset small fixed old) u v := by
  obtain ⟨D, p, w, hw, ins, paired, _, keep⟩ := prior
  exact p.replayAt_adjust_admitted g formation offset small fixed old hw ins paired keep
    (p.correctionRoom_of_free_rooms paired.1 (E.chain.free_room uncut)
      (D.chain.free_room (paired.noCut uncut)) offset small fixed)

#print axioms Chronological.noCut
#print axioms replayAt_adjust_uncut

end Hilbert16.CleanRoom.ScheduledPreparedRetention
