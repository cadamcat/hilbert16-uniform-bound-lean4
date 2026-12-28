import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestedProjectedRoom
import Hilbert16.CleanRoom.Tools.RetestedSuffixMapsOnRooms
/-! # The bounded residual partial on the paired real room

The fixed real neighborhood of the retained cut compares the
actual background partials. The retained projection selects
the same residual before either partial is taken.
Source: `02-flags.tex:159–188`, `05-elimination.tex:103–117,138–155,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Each retained background and its residual partial agree
on the common real room of the paired calculation. -/
theorem MatchesAlongFree.background_germs (cmp : p.MatchesAlongFree) (i : Fin E.m)
    (dep : i ∉ range E.F.freeNode) :
    p.AlongFree (fun x =>
      p.project x ∈ E.field.core.realDomain ∧
        (fun y => D.field.core.realBackgroundFunction y (p.node i)) =ᶠ[𝓝 x]
          (fun y => E.field.core.realBackgroundFunction (p.project y) i)) := by
  intro W
  filter_upwards [cmp W] with a compare admitted
  have germ := compare admitted
  filter_upwards [germ,germ.eventually_nhds] with x hx germAtX
  exact ⟨hx.2.1,germAtX.mono fun y hy => p.matched_background_value_RetestBackgroundSeries hy.1 hy.2.1 hy.2.2.2 i dep⟩

set_option backward.isDefEq.respectTransparency false in
/-- An absent bounded residual edge is still absent on the matched
chart if its nearby real points satisfy the retained free test. -/
theorem MatchesAlongFree.no_background_edge_of_matched_cut (cmp : p.MatchesAlongFree)
    (same : p.SameStage s) (i : Fin E.m) (dep : i ∉ range E.F.freeNode) (ξ : Fin (E.n+E.k))
    (admission : ∃ t : ℝ, 0 < t ∧ ∀ᶠ a in atTop, ∀ x ∈ D.field.core.realDomain,
      dist x (D.anchors.point a) < t → p.FreeAdmitted x)
    (old : noBackgroundEdge E.anchors.point E.field.core.realDomain ξ
      (fun x => E.field.core.realBackgroundFunction x i)) :
    noBackgroundEdge D.anchors.point D.field.core.realDomain (p.position ξ)
      (fun x => D.field.core.realBackgroundFunction x (p.node i)) := by
  obtain ⟨t,ht,admitted⟩ := admission
  obtain ⟨q,hq,radius⟩ := (cmp.background_germs i dep).uniform_radius
  obtain ⟨r,hr,edge⟩ := old
  let e := min t (min q r)
  refine ⟨e,lt_min ht (lt_min hq hr),?_⟩
  filter_upwards [admitted,radius,same.2.1,same.1.tendsto_atTop.eventually edge]
    with a adm near anchor absent x hx close
  have et : e ≤ t := min_le_left _ _
  have eq : e ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have er : e ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hy,germ⟩ := near x hx (close.trans_le eq) (adm x hx (close.trans_le et))
  have read := p.derivative
    (f := fun y => D.field.core.realBackgroundFunction y (p.node i))
    (g := fun y => E.field.core.realBackgroundFunction y i) germ ξ
  rw [read]
  apply absent _ hy
  rw [← anchor]
  exact (p.project_dist_le x (D.anchors.point a)).trans_lt (close.trans_le er)

#print axioms MatchesAlongFree.background_germs
#print axioms MatchesAlongFree.no_background_edge_of_matched_cut

end Hilbert16.CleanRoom.Retention
