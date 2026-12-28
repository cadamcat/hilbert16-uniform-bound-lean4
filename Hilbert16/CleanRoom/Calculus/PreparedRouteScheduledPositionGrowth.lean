import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionMaps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionFamilyD
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveRootSlices
import Hilbert16.CleanRoom.SolveScalarNear
/-! # Comparisons along nearby maps of the independent inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)}
  {W : ℕ → ℝ} {p order : ℕ} {f : Space (E.n + E.k) → Space N}

theorem ForwardJets.growth (jets : E.ForwardJets f order)
    (smooth : ∀ᶠ x in E.sourceFilter, ContDiffAt ℝ order f x)
    (near : E.NearSamples s z) (hs : StrictMono s) (power : 1 ≤ p)
    (small : Tendsto W atTop (𝓝 0)) (i : Fin N) :
    GrowDIn z W p (frozenSlice E.oldFree z) order 0 (fun _ x => f x i) := by
  obtain ⟨K, hK, bound⟩ := jets
  have radius : Tendsto (fun a => 1 * W a ^ p) atTop (𝓝 0) := by
    simpa only [one_mul, zero_pow (show p ≠ 0 by omega)] using small.pow p
  refine ⟨1, K, one_pos, hK, ?_⟩
  filter_upwards [near.on_balls hs radius (smooth.and bound)] with a h x hx
  obtain ⟨cd, test⟩ := h x hx
  refine ⟨contDiffAt_pi.mp cd i, fun j pos hj => ?_⟩
  rw [pow_zero, mul_one]
  exact (norm_iteratedFDeriv_apply_le (cd.of_le (by exact_mod_cast hj)) i).trans (test j pos hj)

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- At each step first compare both fields on the actual lifted
graph. Then compare the same center field on the two graphs.
The latter term pays the fixed loss of the center field derivatives
and allows reciprocals among the operands.
Source: `05-elimination.tex:264–281,307–332,490–556`. -/
theorem scheduled_graph_composition {N M order p q target loss B : ℕ}
    {z : ℕ → Space N} {y : ℕ → Space M} {W : ℕ → ℝ}
    {slice : ℕ → Set (Space N)} {cut : ℕ → Set (Space M)}
    {F G : Space N → Space M} {f g : Space M → ℝ}
    (unit : ∀ᶠ a in atTop, 0 < W a ∧ W a ≤ 1) (convex : ∀ i, Convex ℝ (cut i))
    (maps : MapsRegions z W p slice y q cut (fun _ => F))
    (maps' : MapsRegions z W p slice y q cut (fun _ => G))
    (left : ∀ i, GrowDIn z W p slice order 0 (fun _ x => F x i))
    (right : ∀ i, GrowDIn z W p slice order 0 (fun _ x => G x i))
    (close : ∀ i, NearIn z W p slice (order + 1) (target + loss) (fun _ x => F x i) (fun _ x => G x i))
    (fields : NearIn y W q cut order target (fun _ => f) (fun _ => g))
    (old : GrowIn y W q cut (order + 2) loss (fun _ => g))
    (cost : GrowIn y W q cut order B (fun _ => g)) :
    NearIn z W p slice order target (fun _ => f ∘ F) (fun _ => g ∘ G) ∧
    GrowIn z W p slice order B (fun _ => g ∘ G) := by
  have first := fields.comp_right' left maps (by simp) unit
  have next := NearIn.comp_familyD (g := fun _ => g) close right old convex maps maps' (by simp) unit
  have growth := cost.comp_right' right maps' unit
  rw [mul_zero, Nat.sub_zero] at first
  rw [mul_zero, zero_add, Nat.add_sub_cancel] at next
  rw [mul_zero, add_zero] at growth
  exact ⟨first.trans next (unit.mono fun _ h => h.1.le), growth⟩

#print axioms ScheduledPreparedEndpoint.ForwardJets.growth
#print axioms scheduled_graph_composition

end Hilbert16.CleanRoom.Route
