import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionFamilyD
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
/-! # Mapping a cut power ball into an earlier product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)}
  {W : ℕ → ℝ} {p : ℕ} {f : Space (E.n + E.k) → Space N}

/-- The center of the target ball may differ from the actual
image by a smaller order than the width. The source exponent
can be any positive exponent.
Source: `05-elimination.tex:319–332,383–400,495–506`. -/
theorem ForwardJets.maps (jets : E.ForwardJets f 1)
    (smooth : ∀ᶠ x in E.sourceFilter, DifferentiableAt ℝ f x)
    (near : E.NearSamples s z) (hs : StrictMono s) (power : 1 ≤ p)
    (small : Tendsto W atTop (𝓝 0)) (positive : ∀ᶠ a in atTop, 0 < W a)
    (y : ℕ → Space N) (slice : ℕ → Set (Space N))
    (close : Tendsto (fun a => dist (f (z a)) (y a) / W a) atTop (𝓝 0))
    (fixed : ∀ a, MapsTo f (frozenSlice E.oldFree z a) (slice a)) :
    MapsRegions z W p (frozenSlice E.oldFree z) y 1 slice (fun _ => f) := by
  obtain ⟨K, hK, bound⟩ := jets
  intro c hc
  let r := c / 2 / K
  have hr : 0 < r := div_pos (half_pos hc) hK
  have radius : Tendsto (fun a => r * W a ^ p) atTop (𝓝 0) := by
    simpa only [zero_pow (show p ≠ 0 by omega), mul_zero] using (small.pow p).const_mul r
  refine ⟨r, hr, ?_⟩
  filter_upwards [near.on_balls hs radius (smooth.and bound), positive, small.eventually (ge_mem_nhds one_pos),
    close.eventually (gt_mem_nhds (half_pos hc))] with a on pos unit shift x hx
  let V := region z W p (frozenSlice E.oldFree z) r a
  have start : z a ∈ V := ⟨mem_ball_self (mul_pos hr (pow_pos pos _)), fun _ => rfl⟩
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have derivative (u) (hu : u ∈ V) : ‖fderiv ℝ f u‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one]
    exact (on u hu).2 1 le_rfl le_rfl
  have short : dist (f x) (f (z a)) ≤ K * dist x (z a) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact convex.norm_image_sub_le_of_norm_fderiv_le (fun u hu => (on u hu).1) derivative start hx
  have size : dist x (z a) < r * W a :=
    (mem_ball.mp hx.1).trans_le (mul_le_mul_of_nonneg_left (pow_le_of_le_one pos.le unit (by omega)) hr.le)
  have left := short.trans_lt (mul_lt_mul_of_pos_left size hK)
  rw [← mul_assoc, show K * r = c / 2 from mul_div_cancel₀ _ hK.ne'] at left
  refine ⟨mem_ball.mpr ?_, fixed a hx.2⟩
  rw [pow_one]
  exact (dist_triangle _ (f (z a)) _).trans_lt ((add_lt_add left ((div_lt_iff₀ pos).mp shift)).trans_eq
    (by rw [← add_mul, add_halves]))

#print axioms ForwardJets.maps

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
