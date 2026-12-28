import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFreeComponent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRoomIn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
/-! # A common room for the lifted expressions and the earlier positions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

/-- The component meeting the current anchor in the intersection
of the two real domains. -/
def component (a : ℕ) : Set (Space (D.n + D.k)) :=
  connectedComponentIn (D.field.core.realDomain ∩ p.project ⁻¹' E.field.core.realDomain)
    (D.anchors.point a)

theorem component_open (a : ℕ) : IsOpen (p.component a) :=
  (D.field.core.realDomain_open.inter (E.field.core.realDomain_open.preimage
    (continuous_iff_continuousAt.mpr fun x => (p.project_analytic x).continuousAt))).connectedComponentIn

theorem component_preconnected (a : ℕ) : IsPreconnected (p.component a) :=
  isPreconnected_connectedComponentIn

theorem component_domain (a : ℕ) : p.component a ⊆
    D.field.core.realDomain ∩ p.project ⁻¹' E.field.core.realDomain :=
  connectedComponentIn_subset _ _

theorem component_anchor (same : p.SameStage sub compare) :
    ∀ᶠ a in atTop, D.anchors.point a ∈ p.component a := by
  filter_upwards [same.anchors] with a hit
  apply mem_connectedComponentIn
  refine ⟨D.anchors.admissible _, ?_⟩
  change p.project (D.anchors.point a) ∈ E.field.core.realDomain
  rw [hit]
  exact E.anchors.admissible _

theorem component_readings (same : p.SameStage sub compare) :
    ∀ᶠ a in atTop, ∀ x ∈ p.component a, ∀ᶠ z in 𝓝 x, p.AtPoint z := by
  filter_upwards [p.component_anchor same, SameStage.atPoint_near_anchors p same] with a here germ
  have on := p.atPoint_on_preconnected_of_germ (p.component_preconnected a) here
    (fun _ hx => (p.component_domain a hx).1) (fun _ hx => (p.component_domain a hx).2) germ
  intro x hx
  have inside : ∀ᶠ z in 𝓝 x, z ∈ p.component a := (p.component_open a).mem_nhds hx
  exact inside.mono on

theorem project_dist (x y : Space (D.n + D.k)) :
    dist (p.project x) (p.project y) ≤ dist x y := by
  rw [p.project_eq]
  exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist x y (p.position i)

/-- The same radius works for every derivative word and for every
formula at the matched pair. Only the original free inputs are fixed
at the points of the ball. The component is open in all variables.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:84–98,254–269,495–506`. -/
theorem component_room (same : p.SameStage sub compare) (uncut : E.NoCut) (refined : D.NoCut) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop,
      ball (D.anchors.point a) r ∩ frozenSlice D.oldFree D.anchors.point a ⊆ p.component a := by
  obtain ⟨r, hr, old⟩ := uncut.room (fun _ => 1)
  obtain ⟨s, hs, new⟩ := refined.room (fun _ => 1)
  refine ⟨min r s, lt_min hr hs, ?_⟩
  filter_upwards [same.anchors, same.strict.tendsto_atTop.eventually old, new] with a hit low high
  let W := ball (D.anchors.point a) (min r s) ∩ frozenSlice D.oldFree D.anchors.point a
  have here : D.anchors.point a ∈ W := ⟨mem_ball_self (lt_min hr hs), fun _ => rfl⟩
  have convex : Convex ℝ W := by
    apply (convex_ball _ _).inter
    intro x hx y hy c d hc hd sum i
    change c * x (Fin.natAdd D.n (D.oldFree i)) + d * y (Fin.natAdd D.n (D.oldFree i)) = _
    rw [hx i, hy i, ← add_mul, sum, one_mul]
  have inside : W ⊆ D.field.core.realDomain ∩ p.project ⁻¹' E.field.core.realDomain := by
    intro x hx
    obtain ⟨near, small⟩ := lt_min_iff.mp (mem_ball.mp hx.1)
    refine ⟨high ⟨?_, hx.2⟩, low ⟨?_, ?_⟩⟩
    · simpa only [pow_zero, mul_one] using (mem_ball.mpr small)
    · rw [pow_zero, mul_one, ← hit]
      exact mem_ball.mpr ((p.project_dist x _).trans_lt near)
    · intro i
      rw [← hit]
      simp only [project, Fin.append_right, p.originalFree i]
      exact hx.2 i
  exact convex.isPreconnected.subset_connectedComponentIn here inside

#print axioms component_open
#print axioms component_readings
#print axioms project_dist
#print axioms component_room

end Hilbert16.CleanRoom.ScheduledPreparedRetention
