import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AffineRowDerivative
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedBackgroundPartial
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestedProjectedRoom
/-! # The background edge test along a closed start

A closed stage comparison admits every regime of its new chart and compares
the two charts near each late point of such a regime. There the retained scales
agree, hence the dependent backgrounds agree. A comparison along every regime
holds on a ball of fixed radius around the anchors. So a bounded background
which the old chart does not reach in a retained input is not reached by the
new chart in the position of that input.
Source: `02-flags.tex:159–188`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:138–155,254–262,295–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A property along every regime holds on a ball of fixed radius around the
points of a given regime. -/
theorem uniform_of_regimes {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketRegimeWitness C) (P : Space (n+k) → Prop)
    (test : ∀ W : PacketRegimeWitness C, ∀ᶠ a in atTop, P (W.point a)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ y ∈ C.realDomain, dist y (A.point a) < r → P y := by
  obtain ⟨s,hs,eq⟩ := ordinary_free_box A P test 1
  let r := min (s/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hs) (by norm_num)
  refine ⟨r,hr,?_⟩
  filter_upwards [eq,A.ordinary_converges.eventually (ball_mem_nhds b (half_pos hs))] with a ha ho y hy near
  apply ha y hy
  · intro j
    calc dist (y (Fin.castAdd k j)) (b j) ≤
        dist (y (Fin.castAdd k j)) (A.point a (Fin.castAdd k j)) +
          dist (A.point a (Fin.castAdd k j)) (b j) := dist_triangle _ _ _
      _ < r + s/2 := add_lt_add ((dist_le_pi_dist y (A.point a) _).trans_lt near)
        ((dist_le_pi_dist (fun j => A.point a (Fin.castAdd k j)) b j).trans_lt ho)
      _ ≤ s := by have := min_le_left (s/2) (1/2 : ℝ); change r ≤ s/2 at this; linarith
  · intro j
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist y (A.point a) _).trans near.le).trans
      ((min_le_right (s/2) (1/2 : ℝ)).trans (by norm_num))

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

/-- A comparison which matches near every late point of every regime of its new
chart, and admits every such regime, carries the background edge test of a
dependent node to its retained node, in the position of the input.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–155,254–262,295–332`. -/
theorem noBackgroundEdge_of_matches {U V : Endpoint source} {g : Retention U V} {t : ℕ → ℕ}
    (same : g.SameStage t) (compared : g.MatchesAlongFree) (admits : g.AdmitsAll)
    {k : Fin U.m} (dep : k ∉ range U.F.freeNode) (ξ : Fin (U.n+U.k))
    (old : noBackgroundEdge U.anchors.point U.field.core.realDomain ξ
      (fun x => U.field.core.realBackgroundFunction x k)) :
    noBackgroundEdge V.anchors.point V.field.core.realDomain (g.position ξ)
      (fun x => V.field.core.realBackgroundFunction x (g.node k)) := by
  let Q : Space (V.n+V.k) → Prop := fun y => g.project y ∈ U.field.core.realDomain ∧
    V.field.core.realBackgroundFunction y (g.node k) =
      U.field.core.realBackgroundFunction (g.project y) k
  have test : ∀ W : PacketRegimeWitness V.field.core, ∀ᶠ a in atTop, Q (W.point a) := by
    intro W
    filter_upwards [compared W, admits W] with a hm ha
    obtain ⟨hV, hU, _, hmatch⟩ := (hm ha).self_of_nhds
    exact ⟨hU, g.matched_background_value hV hU hmatch k dep⟩
  obtain ⟨r₁, hr₁, box⟩ := uniform_of_regimes V.anchors Q test
  obtain ⟨r₀, hr₀, oldNear⟩ := old
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  have late := same.1.tendsto_atTop.eventually oldNear
  filter_upwards [box, late, same.2.1] with a hbox hlate hhit y hy hdist
  have near₁ : dist y (V.anchors.point a) < r₁ := lt_of_lt_of_le hdist (min_le_right _ _)
  have germ : (fun x => V.field.core.realBackgroundFunction x (g.node k)) =ᶠ[𝓝 y]
      (fun z => U.field.core.realBackgroundFunction z k) ∘ g.project := by
    filter_upwards [V.field.core.realDomain_open.mem_nhds hy, isOpen_ball.mem_nhds near₁] with x hx hb
    exact (hbox x hx hb).2
  rw [g.derivative germ ξ]
  apply hlate (g.project y) (hbox y hy near₁).1
  calc dist (g.project y) (U.anchors.point (t a))
      = dist (g.project y) (g.project (V.anchors.point a)) := by rw [hhit]
    _ ≤ dist y (V.anchors.point a) := g.project_dist_le _ _
    _ < r₀ := lt_of_lt_of_le hdist (min_le_left _ _)

/-- A closed stage comparison carries the background edge test of a dependent
node to its retained node, in the position of the input.
Source: `02-flags.tex:159–188`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:138–155,254–262,295–332`. -/
theorem Closed.noBackgroundEdge {flag : StoreFlag} (solved : SolvedRoomCofinal source)
    {U V : Endpoint source} {g : Retention U V} {t : ℕ → ℕ} {strict : Bool} (cl : g.Closed t strict)
    {k : Fin U.m} (dep : k ∉ range U.F.freeNode) (ξ : Fin (U.n+U.k))
    (old : noBackgroundEdge U.anchors.point U.field.core.realDomain ξ
      (fun x => U.field.core.realBackgroundFunction x k)) :
    noBackgroundEdge V.anchors.point V.field.core.realDomain (g.position ξ)
      (fun x => V.field.core.realBackgroundFunction x (g.node k)) := by
  have admits := Closed.admitsAll solved _ le_rfl cl
  cases cl with
  | unchanged _ =>
    rw [Retention.identity_position]
    exact old
  | stage here _ =>
    exact noBackgroundEdge_of_matches here.sameStage here.matchesAlongFree admits dep ξ old

/-- The bounded backgrounds of the paired stages of a prefix replayed on a
closed start are those of the old stages.
Source: `05-elimination.tex:100–118,233–269,295–332`. -/
theorem stageBackgroundsAlong (solved : SolvedRoomCofinal source) {E K : Endpoint source}
    (p : Retention E K) {X I J : Endpoint source} (B : Segment X I E) (C : Segment X J K)
    (σ : ℕ → ℕ) : p.StageBackgroundsAlong B C σ := by
  intro i g s cl _ _ k dep ξ old
  exact cl.noBackgroundEdge solved dep ξ old

end Retention

#print axioms uniform_of_regimes
#print axioms Retention.noBackgroundEdge_of_matches
#print axioms Retention.Closed.noBackgroundEdge
#print axioms Retention.stageBackgroundsAlong

end Hilbert16.CleanRoom
