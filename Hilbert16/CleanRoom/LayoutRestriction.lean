import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
/-! # Power estimates on a restricted layout

When the square and record maps agree, restriction of the domain costs
only a smaller forward radius constant. A strict power margin for the
inverse source ball puts the very same inverse inside the new room.
Source: `05-elimination.tex:413–418,495–506,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I U W : Endpoint source}
  {B : Segment X I U} {C : Segment X I W}
  {time prior : ℕ → ℕ} {z : ℕ → Space (X.n + e)} {ρ : ℕ → ℝ} {pw order : ℕ}

theorem domain_of_cut_room (M : Layout C e r) {q : ℕ → Space (W.n + W.k)}
    (center : ∀ᶠ i in atTop, M.assemble (time i) (z i) = q i)
    (room : RoomIn q ρ pw (frozenSlice C.oldFree q) W.field.core.realDomain) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ball (z i) (c * ρ i ^ pw) ⊆ M.domain (time i) := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, center] with i hi eq x hx
  apply hi
  constructor
  · rw [mem_ball, ← eq]
    exact lt_of_le_of_lt (M.assemble_dist (time i) x (z i)) hx
  · intro j
    rw [← eq]
    exact M.assemble_free (time i) x (z i) j

theorem boundsAt_restrict (L : Layout B e r) (M : Layout C e r) {powers : Powers}
    (bounds : L.boundsAt prior z ρ order powers none)
    (square_eq : ∀ i, M.square (time i) = L.square (prior i))
    (output_eq : ∀ i, M.output (time i) = L.output (prior i))
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (le : pw ≤ powers.availableSource) (margin : pw < powers.inverseSource)
    (domain : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ball (z i) (c * ρ i ^ pw) ⊆ M.domain (time i)) :
    M.boundsAt time z ρ order powers none := by
  obtain ⟨c, d, b, K, hc, hd, hb, hK, ev⟩ := bounds
  obtain ⟨a, ha, cover⟩ := domain
  have vanish : Tendsto (fun i => d * ρ i ^ (powers.inverseSource - pw)) atTop (𝓝 0) := by
    simpa only [zero_pow (show powers.inverseSource - pw ≠ 0 by omega), mul_zero] using
      (lim.pow (powers.inverseSource - pw)).const_mul d
  refine ⟨min c a, d, b, K, lt_min hc ha, hd, hb, hK, ?_⟩
  filter_upwards [ev, unit, cover, vanish.eventually (gt_mem_nhds ha)] with i hi hu inside small
  obtain ⟨_, _, jets, inv, norm, D, _⟩ := hi
  have inv_radius : d * ρ i ^ powers.inverseSource ≤ a * ρ i ^ pw := by
    have split : ρ i ^ powers.inverseSource = ρ i ^ (powers.inverseSource - pw) * ρ i ^ pw := by
      rw [← pow_add, Nat.sub_add_cancel margin.le]
    rw [split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right small.le (pow_nonneg hu.1.le _)
  have fwd_radius : min c a * ρ i ^ powers.availableSource ≤ a * ρ i ^ pw :=
    mul_le_mul (min_le_right _ _) (pow_le_pow_of_le_one hu.1.le hu.2 le)
      (pow_nonneg hu.1.le _) ha.le
  dsimp only
  rw [square_eq i, output_eq i]
  refine ⟨(ball_subset_ball fwd_radius).trans inside, (ball_subset_ball inv_radius).trans inside,
    ?_, inv, norm, D, fun _ h => nomatch h⟩
  exact fun y hy => jets y (ball_subset_ball
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hu.1.le _)) hy)

#print axioms domain_of_cut_room
#print axioms boundsAt_restrict

end Hilbert16.CleanRoom.Layout
