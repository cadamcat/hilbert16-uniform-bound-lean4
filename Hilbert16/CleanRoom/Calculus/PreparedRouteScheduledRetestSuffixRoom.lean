import Mathlib.Analysis.Analytic.Uniqueness
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # The common analytic room of the earlier matched positions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

/-- An earlier position equality extends from its selected germ to the
connected product of real balls inside the common prepared room.
The ordinary radius is that of the preceding stage comparison.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,410–435`. -/
theorem position_read_on_common_box
    {U : ScheduledPreparedPosition source (E.n + E.k)} {V : ScheduledPreparedPosition source (D.n + D.k)}
    (g : ScheduledPreparedRetention U.before V.before)
    (old : U ∈ E.path) (new : V ∈ D.path)
    {r : ℝ} (positive : 0 < r)
    (room : ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x, dist (D.field.ordinaryInput x) D.b < r →
        dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε → p.AtPoint x)
    (read : ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
      g.project (V.input x) = U.input (p.project x)) :
    ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x, dist (D.field.ordinaryInput x) D.b < r →
        dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε →
        g.project (V.input x) = U.input (p.project x) := by
  have converge : Tendsto (fun a => D.field.ordinaryInput (D.anchors.point a)) atTop (𝓝 D.b) :=
    D.anchors.ordinary_converges
  have near := converge.eventually (ball_mem_nhds _ positive)
  filter_upwards [room, read, near] with a hasRoom germ hasOrdinary
  obtain ⟨ε, hε, test⟩ := hasRoom
  let w := D.field.freeInput (D.anchors.point a)
  let meet : Space D.n × Space D.k → Space (D.n + D.k) := Fin.appendIsometry (α := ℝ) D.n D.k
  let W := meet '' (ball D.b r ×ˢ ball w ε)
  have connected : IsPreconnected W :=
    (isPreconnected_ball.prod isPreconnected_ball).image meet
      (Fin.appendIsometry (α := ℝ) D.n D.k).continuous.continuousOn
  have roomOf (x : Space (D.n + D.k)) (hx : x ∈ W) : p.AtPoint x := by
    obtain ⟨⟨t, v⟩, ⟨ord, free⟩, rfl⟩ := hx
    apply test
    · change dist (fun j => Fin.append t v (Fin.castAdd D.k j)) D.b < r
      simpa only [Fin.append_left] using (mem_ball.mp ord)
    · change dist (fun j => Fin.append t v (Fin.natAdd D.n j)) w < ε
      simpa only [Fin.append_right] using (mem_ball.mp free)
  have newMap : AnalyticOnNhd ℝ (fun x => g.project (V.input x)) W := by
    intro x hx
    rw [g.project_eq]
    exact ((coordinateSelector g.position).analyticAt _).comp (D.position_analytic new x (roomOf x hx).target)
  have oldMap : AnalyticOnNhd ℝ (fun x => U.input (p.project x)) W := by
    intro x hx
    have inside := (roomOf x hx).original
    have proj : AnalyticAt ℝ (p.project (𝕜 := ℝ)) x := by
      rw [p.project_eq]
      exact (coordinateSelector (𝕜 := ℝ) p.position).analyticAt x
    exact (E.position_analytic old (p.project x) inside).comp proj
  have mem (x : Space (D.n + D.k)) (ord : D.field.ordinaryInput x ∈ ball D.b r)
      (free : D.field.freeInput x ∈ ball w ε) : x ∈ W :=
    ⟨(D.field.ordinaryInput x, D.field.freeInput x), ⟨ord, free⟩, Fin.append_castAdd_natAdd⟩
  have on := newMap.eqOn_of_preconnected_of_eventuallyEq oldMap connected
    (mem _ hasOrdinary (mem_ball_self hε)) germ
  exact ⟨ε, hε, fun x ord free => on (mem x (mem_ball.mpr ord) (mem_ball.mpr free))⟩

#print axioms position_read_on_common_box

end Hilbert16.CleanRoom.ScheduledPreparedRetention
