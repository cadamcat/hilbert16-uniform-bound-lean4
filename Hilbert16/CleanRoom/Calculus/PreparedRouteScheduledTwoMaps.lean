import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionGrowth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionMaps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReweight
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Transport of a paired estimate through two nearby input maps -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {δ : Space E.m} {β : Space D.m}
  {u v : Space (E.n + E.k) → Space (D.n + D.k)}

/-- Both maps are evaluated at the same independent inputs.
The first gives the new graph, the second the center graph in
the same input positions. The two maps have identical free parts.
Source: `05-elimination.tex:319–337,490–556`. -/
structure TwoMaps (D E : ScheduledPreparedEndpoint source) (β : Space D.m) (δ : Space E.m)
    (u v : Space (E.n + E.k) → Space (D.n + D.k)) where
  uncut : E.NoCut
  positive : 0 < exponentOfCoordinates E.m δ
  clock : ℕ → ℕ
  strict : StrictMono clock
  maps : E.SendsBalls D u clock
  fixed : ∀ x i, u x (Fin.natAdd D.n (D.oldFree i)) = x (Fin.natAdd E.n (E.oldFree i))
  fixed' : ∀ x i, v x (Fin.natAdd D.n (D.oldFree i)) = x (Fin.natAdd E.n (E.oldFree i))
  width : ∀ᶠ x in E.sourceFilter, monomialValue D.field β (u x) = monomialValue E.field δ x
  smooth : ∀ᶠ x in E.sourceFilter, AnalyticAt ℝ u x ∧ AnalyticAt ℝ v x
  forward : ∀ order, E.ForwardJets u order ∧ E.ForwardJets v order

namespace TwoMaps

variable (R : TwoMaps D E β δ u v)
  {s : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)} {p order target loss B : ℕ}
  {f g : Space (D.n + D.k) → ℝ}

include R in
theorem small_gap (close : ∀ i, E.Compares δ 0 3 (fun x => u x i) (fun x => v x i)) :
    Tendsto (fun x => dist (v x) (u x) / monomialValue E.field δ x) E.sourceFilter (𝓝 0) := by
  have bound := eventually_all.mpr fun i => (close i).value R.uncut R.positive
  refine squeeze_zero_norm' ?_ (R.uncut.monomial_zero R.positive)
  filter_upwards [bound] with x hx
  have pos : 0 < monomialValue E.field δ x := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg dist_nonneg pos.le), div_le_iff₀ pos, ← sq,
    dist_comm, dist_eq_norm, pi_norm_le_iff_of_nonneg (sq_nonneg _)]
  exact fun i => by rw [Pi.sub_apply, Real.norm_eq_abs]; exact hx i

include R in
theorem compare (close : ∀ i, E.Compares δ 0 3 (fun x => u x i) (fun x => v x i))
    (jets : ∀ i, E.Compares δ (order + 1) (target + loss) (fun x => u x i) (fun x => v x i))
    (fields : D.Compares β order target f g)
    (old : D.Grows β (order + 2) loss g) (cost : D.Grows β order B g) :
    E.Compares δ order target (f ∘ u) (g ∘ v) ∧ E.Grows δ order B (g ∘ v) := by
  have both {s : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)} {p : ℕ}
      (near : E.NearSamples s z) (hs : StrictMono s) (power : 1 ≤ p) :
      let W := monomialValue E.field δ ∘ z
      let cut := frozenSlice E.oldFree z
      NearIn z W p cut order target (fun _ => f ∘ u) (fun _ => g ∘ v) ∧
        GrowIn z W p cut order B (fun _ => g ∘ v) := by
    intro W cut
    have reach := near.tendsto_source hs
    have lim : Tendsto W atTop (𝓝 0) := (R.uncut.monomial_zero R.positive).comp reach
    have pos : ∀ᶠ a in atTop, 0 < W a := Eventually.of_forall fun _ => Real.exp_pos _
    have unit := pos.and (lim.eventually (ge_mem_nhds one_pos))
    have same : monomialValue D.field β ∘ (u ∘ z) =ᶠ[atTop] W := reach.eventually R.width
    have aligned := R.maps.map_near near hs
    have clock := R.strict.comp hs
    let slice := frozenSlice D.oldFree (u ∘ z)
    have left := (R.forward 1).1.maps (R.smooth.mono fun _ h => h.1.differentiableAt)
      near hs power lim pos (u ∘ z) slice (by simp)
      (fun a x hx i => (R.fixed x i).trans ((hx i).trans (R.fixed (z a) i).symm))
    have right := (R.forward 1).2.maps (R.smooth.mono fun _ h => h.2.differentiableAt)
      near hs power lim pos (u ∘ z) slice ((R.small_gap close).comp reach)
      (fun a x hx i => (R.fixed' x i).trans ((hx i).trans (R.fixed (z a) i).symm))
    exact Route.scheduled_graph_composition unit (frozenSlice_convex _ _) left right
      ((R.forward order).1.growth (R.smooth.mono fun _ h => h.1.contDiffAt) near hs power lim)
      ((R.forward order).2.growth (R.smooth.mono fun _ h => h.2.contDiffAt) near hs power lim)
      (fun i => jets i near hs power)
      ((fields aligned clock le_rfl).same_width same)
      ((old aligned clock le_rfl).same_width same)
      ((cost aligned clock le_rfl).same_width same)
  constructor
  · intro s z p near hs power
    exact (both near hs power).1
  · intro s z p near hs power
    exact (both near hs power).2

#print axioms small_gap
#print axioms compare

end TwoMaps
end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
