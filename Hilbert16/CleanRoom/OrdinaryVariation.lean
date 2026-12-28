import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Evaluating a positive formula after a small ordinary displacement

Work at the same independent free input throughout. The ordinary
argument may be any tracking point of the real chart. On a
fixed ordinary neighborhood there the bounded first derivative
pays for the displacement with one spare width power.
Source: `05-elimination.tex:264–281,319–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (J : Endpoint source)
  {x y : ℕ → Space (J.n + J.k)} {w : ℕ → ℝ} {s : ℕ → ℕ}

theorem ordinary_room_at (track : Tracks J.anchors.point J.b x s)
    (inside : ∀ᶠ i in atTop, x i ∈ J.field.core.realDomain)
    (units : ∀ᶠ i in atTop, 0 ≤ w i ∧ w i ≤ 1) :
    RoomIn x w 0 (frozenSlice id x) J.field.core.realDomain := by
  obtain ⟨c, hc, ev⟩ := RoomIn.of_lipschitz_open (a := x) (pw := 0)
    (slice := frozenSlice id x) J.field.ordinaryInput
    (fun z t => (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist z t (Fin.castAdd J.k j))
    J.field.core.ordinaryDomain_open J.field.core.ordinary_contains track.2.1 units
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, inside] with i hi hd z hz
  have eq : (fun j => z (Fin.natAdd J.n j)) = fun j => x i (Fin.natAdd J.n j) := funext hz.2
  apply (J.field.core.real_domain_product _).mpr
  rw [eq]
  exact ⟨hi hz, ((J.field.core.real_domain_product _).mp hd).2⟩

theorem ordinary_variation (track : Tracks J.anchors.point J.b x s)
    (inside : ∀ᶠ i in atTop, x i ∈ J.field.core.realDomain)
    (lim : Tendsto w atTop (𝓝 0)) (positive : ∀ᶠ i in atTop, 0 < w i)
    (fixed : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i)
    (move : ∀ᶠ i in atTop, dist (y i) (x i) ≤ w i ^ (accuracy + 1))
    (f : PacketFormula (J.d + 1) J.n J.m J.k)
    (ok : (J.history.packet f).isSome) (pos : ((J.history.packet f).get ok).Positive) :
    ∀ᶠ i in atTop, y i ∈ J.field.core.realDomain ∧
      |J.history.value f (y i) - J.history.value f (x i)| ≤ w i ^ accuracy := by
  have units := positive.and (lim.eventually (ge_mem_nhds one_pos))
  have weak := units.mono fun _ h => And.intro h.1.le h.2
  have room := J.ordinary_room_at track inside weak
  have cut := (J.history.packet_result f (Option.some_get ok).symm).1
  have sub := RoomIn.of_restriction_tracking cut J.anchors track room weak
  obtain ⟨c, K, hc, hK, bound⟩ := J.history.growIn_value_tracking f ok pos 1 track lim positive
    (frozenSlice id x) sub
  have small := lim.const_mul K
  rw [mul_zero] at small
  have move' : PowerMove x y w 0 :=
    PowerMove.of_power (Nat.zero_lt_succ accuracy) lim positive (K := 1) (by simpa using move)
  obtain ⟨d, hd, ev⟩ := room
  filter_upwards [bound, move, fixed, positive, small.eventually (ge_mem_nhds one_pos),
    move' c hc, move' d hd, ev] with i hi hm hf hp hs hr ht hu
  let S := region x w 0 (frozenSlice id x) c i
  have cvx : Convex ℝ S := (convex_ball _ _).inter (frozenSlice_convex _ _ i)
  have here : x i ∈ S := ⟨mem_ball_self (mul_pos hc (pow_pos hp _)), frozenSlice_anchor _ _ _⟩
  have there : y i ∈ S := ⟨hr, hf⟩
  have lip : ‖J.history.value f (y i) - J.history.value f (x i)‖ ≤ K * ‖y i - x i‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hi z hz).1.differentiableAt (by norm_num)) ?_ cvx here there
    intro z hz
    have e := (hi z hz).2 1 le_rfl
    rwa [pow_zero, mul_one, norm_iteratedFDeriv_one] at e
  rw [Real.norm_eq_abs, ← dist_eq_norm] at lip
  refine ⟨hu ⟨ht, hf⟩, lip.trans ((mul_le_mul_of_nonneg_left hm hK.le).trans ?_)⟩
  rw [pow_succ', ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hp.le _) hs

#print axioms ordinary_room_at
#print axioms ordinary_variation

end Hilbert16.CleanRoom.Endpoint
