import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.MonotoneRooms
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Passive.Words
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Set Filter
open scoped Topology

private theorem passiveInsertC_continuous {n q : ℕ} (r : Space q) :
    Continuous (passiveInsertC r : ComplexSpace n → ComplexSpace (n + q)) := by
  apply continuous_pi
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [passiveInsertC] using
      (continuous_apply j : Continuous fun t : ComplexSpace n => t j)
  · intro j
    simpa [passiveInsertC] using
      (continuous_const : Continuous fun _t : ComplexSpace n => (r j : ℂ))

/-- Inserting the passive germ maps the closed source room into the closed
working room of the same selecting request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,1089–1144. -/
/- The pushed planning larger set is the original smaller slice.
The supplied refinement puts W.larger inside that slice. Inserting r
therefore lands in the full working larger set, with passive distance zero.
Use continuity of the insertion to pass to closures. -/
theorem passiveWorkingRequest_sourceClosure
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R).Refines W) :
    Set.MapsTo (passiveInsertC r) (closure W.ordinary.larger)
      (closure (passiveWorkingRequest r R W).ordinary.larger) := by
  rcases refines with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩
  have hslice : ∀ t ∈ W.ordinary.larger, passiveInsertC r t ∈ R.ordinary.smaller := by
    intro t ht
    have htPlan : t ∈ passivePlanningLarger r R.ordinary := by
      simpa [passivePushRequest, requestWithWordsRoom, passivePushRoom, passivePlanningRoom,
        roomOfFacts] using hlarger ht
    simpa [passivePlanningLarger, passivePushSmaller] using htPlan
  have hmaps : Set.MapsTo (passiveInsertC r) W.ordinary.larger
      (passiveWorkingRequest r R W).ordinary.larger := by
    intro t ht
    have hsmall : passiveInsertC r t ∈ R.ordinary.smaller := hslice t ht
    have hlarge : passiveInsertC r t ∈ R.ordinary.larger :=
      R.ordinary.closure_inside (subset_closure hsmall)
    have hproj : passiveOrdinaryProjection (𝕜 := ℂ) n q (passiveInsertC r t) = t := by
      funext j
      simp [passiveOrdinaryProjection, coordinateSelector_apply, passiveInsertC, Fin.append_left]
    have hpart : passivePartC (passiveInsertC r t) = fun j => (r j : ℂ) := by
      funext j
      simp [passivePartC, passiveInsertC, Fin.append_right]
    have hdist : dist (passivePartC (passiveInsertC r t)) (fun j => (r j : ℂ)) <
        R.ordinary.slack / 2 := by
      rw [hpart, dist_self]
      exact half_pos R.ordinary.slack_positive
    have hmem : passiveInsertC r t ∈ passiveWorkingLarger r R.ordinary W.ordinary := by
      simp only [passiveWorkingLarger, mem_ofPred_eq]
      exact ⟨hlarge, by rw [hproj]; exact ht, hdist⟩
    simpa [passiveWorkingRequest, requestWithWordsRoom, passiveWorkingRoom, roomOfFacts] using hmem
  intro x hx
  exact map_mem_closure (passiveInsertC_continuous r) hx hmaps

end Hilbert16.OrdinaryPacketPackages
