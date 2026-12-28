import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledScaleJoined
import Hilbert16.CleanRoom.Calculus.ScheduledSideCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # The retained scales through the side of a fixed band

Correct the scale of the final band and every later scale on the
same domain. On a closed side the last piece gives the comparison
directly. The threshold is chosen before the individual left cuts.
Source: `03-separation.tex:270–294,315–411,435–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {p : Fin m} {a : ℝ} {S : Fin m → ℂ → ℂ}

structure SideScales (T : PacketTest F n b R) (p : Fin m) (a : ℝ) (S : Fin m → ℂ → ℂ) : Prop where
  regular : ∀ r, p ≤ r → DiffContOnCl ℂ (S r) (sideCut T p a)
  near : ∀ r, p ≤ r → ∀ z ∈ closure (sideCut T p a), ∀ j, j ≤ p →
    z ∈ (T.geometry.room (wedgeSign z) j).domain →
    (j < p → signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) j).good z.re) →
    ‖S r z - (T.geometry.determination (wedgeSign z) j).scale r z‖ ≤ 1

set_option maxHeartbeats 1700000 in
theorem sideScales (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold)
    (angular : O.family.InAngularRooms) (empty : [] ∈ R.derivatives) (p : Fin m) :
    ∃ H, CommonFar A H ∧ ∀ i a, (O.family.test i).geometry.commonStart < a →
      (∀ u, a ≤ u → H.Ready (A.test i).path u) →
      ∃ S, SideScales (O.family.test i) p a S := by
  classical
  obtain ⟨N, σ, J, K, common, pos, smooth⟩ := joinedScale_regular O rates angular empty p
  obtain ⟨start, correct⟩ := sideCorrection (F := F) (R := R) pos (show 0 < (1 / 2 : ℝ) by norm_num)
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family start
  refine ⟨⟨J.comparisons ++ L.comparisons⟩, common.append cl, ?_⟩
  intro i a past ready
  let T := O.family.test i
  have parts (u) (hu : a ≤ u) := (RateThreshold.ready_append J L).mp (ready u hu)
  have started := (time i a past ((O.ready_iff i L a).mpr (parts _ le_rfl).2)).late
  have chooseScale (r : Fin m) : ∃ Z : ℂ → ℂ, p ≤ r →
      DiffContOnCl ℂ Z (sideCut T p a) ∧ ∀ z, ‖Z z - joinedScale (σ i) r z‖ ≤ 1 / 2 := by
    by_cases keep : p ≤ r
    · obtain ⟨Z, reg, close⟩ := correct (σ i) (scalePieces T r) past started (by
        intro z inside late
        obtain ⟨reg, defect, thin, _⟩ := smooth i r keep z inside (parts _ late).1
        exact ⟨reg, defect, thin⟩) (by
        intro s z hit _
        let B := T.geometry.determination s p
        have near := B.domain_open.mem_nhds (T.geometry.domain_inside s p hit.1)
        exact ((B.logarithm_smooth r).contDiffAt near).cexp.continuousAt)
      exact ⟨Z, fun _ => ⟨reg, close⟩⟩
    exact ⟨0, fun yes => (keep yes).elim⟩
  choose S bounds using chooseScale
  refine ⟨S, fun r keep => (bounds r keep).1, ?_⟩
  intro r keep z hz j hj hit top
  obtain ⟨after, below⟩ := sideCut_closed hz
  have startZ := past.trans_le after
  have price := (bounds r keep).2 z
  rcases (below (wedgeSign z)).lt_or_eq with low|edge
  · have mem := mem_coupledDomain_of_nonneg_below_outer_side _ _ _ startZ (wedgeSign_height z) low
    have close := (smooth i r keep z mem (parts _ after).1).2.2.2 j hj hit top
    exact (norm_sub_le_norm_sub_add_norm_sub _ (joinedScale (σ i) r z) _).trans
      ((add_le_add price close).trans (by norm_num))
  have good := (wedgeSign_on_side (T := T) startZ edge).2
  have eq : j = p := hj.eq_or_lt.resolve_right fun lt =>
    good.not_ge ((top lt).trans (good_mono T _ startZ hj))
  subst j
  unfold joinedScale at price
  rw [(sideOuterPiece (σ i) (scalePieces T r _) startZ good.le edge.le).eq_of_nhds] at price
  exact price.trans (by norm_num)

#print axioms sideScales

end Hilbert16.CleanRoom.Route
