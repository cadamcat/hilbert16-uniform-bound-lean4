import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestedSuffixMapsOnRooms
/-! # The retained-domain test on a power-sized room

The projection of a passive retest preserves the original frozen
free inputs and does not increase distance from the reference.
Consequently the old power room tests the projected new points on
the same clock. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:495–526,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The selected coordinate projection does not increase the
sup-norm distance of two independent input tuples. -/
theorem project_dist_le (x y : Space (D.n+D.k)) : dist (p.project x) (p.project y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  simp only [p.project_eq,coordinateSelector_apply]
  exact dist_le_pi_dist x y (p.position i)

/-- A ball at the matched refined anchors has the old-domain room
on its retained original free slice, with the same power. -/
theorem old_room_pullback {s : ℕ → ℕ} (same : p.SameStage s) (ρ : ℕ → ℝ) (pw : ℕ)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice E.oldFree E.anchors.point) E.field.core.realDomain) :
    RoomIn D.anchors.point (ρ ∘ s) pw (frozenSlice D.oldFree D.anchors.point)
      (p.project ⁻¹' E.field.core.realDomain) := by
  obtain ⟨c,hc,old⟩ := room
  refine ⟨c,hc,?_⟩
  filter_upwards [same.1.tendsto_atTop.eventually old,same.2.1] with a ha hit x close
  apply ha
  constructor
  · apply mem_ball.mpr
    rw [← hit]
    exact (p.project_dist_le x (D.anchors.point a)).trans_lt (mem_ball.mp close.1)
  · intro j
    rw [← hit]
    change p.project x (Fin.natAdd E.n (E.oldFree j)) = p.project (D.anchors.point a) (Fin.natAdd E.n (E.oldFree j))
    simp only [p.project_eq,coordinateSelector_apply,Retention.position,Fin.addCases_right,p.oldFree]
    exact close.2 j

#print axioms project_dist_le
#print axioms old_room_pullback

end Hilbert16.CleanRoom.Retention
