import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # A correction on an already selected chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U J : Endpoint source} {s : ℕ → ℕ}
  {x : ℕ → Space (U.n+U.k)}

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the prescribed points already form an admitted tracking regime
on the selected clock, one actual correction suffices. No additional
selection instruction is needed. -/
theorem SelectedFields.adjust_to (sel : U.SelectedFields J s)
    (track : Tracks U.anchors.point U.b x s)
    (fixed : ∀ a i, x a (Fin.natAdd U.n (U.oldFree i)) =
      U.anchors.point (s a) (Fin.natAdd U.n (U.oldFree i)))
    (regime : RegimeAt U.field.core x) :
    ∃ (J' : Endpoint source) (h : J.Earlier J'), U.FieldsAt J' x s ∧
      J'.instructions = J.instructions ++ [.adjust] ∧
      HEq J'.input J.input ∧ HEq J'.oldNode J.oldNode ∧
      HEq (J.inputAt J' h) (@id (Space (J.n+J.k))) ∧ J.indexAt J' h = id := by
  obtain ⟨B',H',rfl,free,points,time⟩ := sel
  let off : ℕ → Space (U.n+U.k) := fun a => x a - B'.point a
  have small : Tendsto off atTop (𝓝 0) := by
    change Tendsto (fun a => x a - B'.point a) atTop (𝓝 0)
    rw [points]
    exact track.tendsto_sub U.anchors.ordinary_converges
  have fixed' (a : ℕ) (i : Fin k) : off a (Fin.natAdd U.n (H'.oldFree i)) = 0 := by
    rw [free]
    change x a (Fin.natAdd U.n (U.oldFree i)) - B'.point a (Fin.natAdd U.n (U.oldFree i)) = 0
    rw [points]
    exact sub_eq_zero.mpr (fixed a i)
  have eq : (fun a => B'.point a + off a) = x := by
    funext a
    change B'.point a + (x a - B'.point a) = x a
    abel
  let ok : RegimeAt U.field.core (fun a => B'.point a + off a) := eq.symm ▸ regime
  let H := H'.adjust off small fixed' ok
  let h := H'.adjust_earlier off small fixed' ok
  have maps := (Endpoint.at_last_step (D := H'.endpoint) (E := H.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  have receipt : U.FieldsAt H.endpoint x s := by
    refine ⟨ok.choose,H,rfl,free,ok.choose_spec.trans eq,?_⟩
    rw [h.index_eq,maps.2,Function.comp_id,time]
  exact ⟨H.endpoint,h,receipt,H'.adjust_instructions off small fixed' ok,HEq.rfl,HEq.rfl,
    heq_of_eq maps.1,maps.2⟩

#print axioms SelectedFields.adjust_to

end Hilbert16.CleanRoom.Endpoint
