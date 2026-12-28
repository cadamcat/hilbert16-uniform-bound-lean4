import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledSideCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFamily
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeJet
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeJoined
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeProximity
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # Correction of a jet up to both side edges

Only earlier joins have to be crossed. At the final edge use
continuity of the outer piece instead of a gap there.
Source: `03-separation.tex:270–294,337–411,435–481,1197–1209`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {p : Fin m}
  {T : PacketTest F n b R} {H : RateThreshold m} {z : ℂ}
  {w : List (ComplexDerivativeSlot (n + k))} {lead η K : ℝ}

set_option maxHeartbeats 2400000 in
theorem JetWeight.sideJet (W : JetWeight F p)
    (rates : CommonFar A A.threshold) (angular : O.family.InAngularRooms)
    (hw : w ∈ Q.derivatives) (words : Q.derivatives ⊆ R.derivatives) (empty : [] ∈ R.derivatives)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (gaps : JetGapsBelow O w lead p.val)
    (tol : 0 < η) :
    ∃ H, CommonFar A H ∧ ∀ i a, (O.family.test i).geometry.commonStart < a →
      lead ≤ a - ((A.test i).workingAnchor - R.backstep) →
      (∀ u, a ≤ u → H.Ready (A.test i).path u) →
      ∃ g, DiffContOnCl ℂ g (sideCut (O.family.test i) p a) ∧ W.Near (O.evaluation i) w a η g := by
  obtain ⟨P, _, cp, _, piece⟩ := W.piecePrices O rates (words hw) labels coeff
  obtain ⟨N, σ, J, K, common, pos, smooth⟩ := W.joinedRegular rates angular hw words empty labels coeff presence gaps
  obtain ⟨start, correct⟩ := sideCorrection (F := F) (R := R) pos (half_pos tol)
  obtain ⟨G, named, jump⟩ := W.weightedGapBelow 0 (Nat.le_succ _) gaps rates (half_pos tol)
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family start
  refine ⟨⟨J.comparisons ++ G.comparisons ++ L.comparisons ++ P.comparisons⟩, ((common.append named).append cl).append cp, ?_⟩
  intro i a past late ready
  have rp (u) (hu : a ≤ u) := (RateThreshold.ready_append _ P).mp (ready u hu)
  have parts (u) (hu : a ≤ u) := (RateThreshold.ready_append _ L).mp (rp u hu).1
  have enough := (time i a past ((O.ready_iff i L a).mpr (parts _ le_rfl).2)).late
  have depth (z : ℂ) (hz : a ≤ z.re) : lead ≤ familyLead A i z := late.trans (sub_le_sub hz le_rfl)
  obtain ⟨g, hol, close⟩ := correct (σ i) (fun s j => W.error (O.evaluation i) s j w)
    past enough (fun z hz h => smooth i z hz ((RateThreshold.ready_append J G).mp (parts _ h).1).1 (depth z h))
    (fun s z hz h => (piece i s p le_rfl z hz (rp _ h).2).1.continuousAt)
  refine ⟨g, hol, ?_⟩
  intro j hj z after hit top
  let T := O.family.test i
  let s := wedgeSign z
  have near : ‖W.joined (σ i) (O.evaluation i) w z - W.error (O.evaluation i) s j w z‖ ≤ η / 2 := by
    apply glueProximity (σ i) (fun l => W.error (O.evaluation i) s l w) hj hit top (half_pos tol).le
    intro l eq collar
    have fringe : z ∈ (T.geometry.room s l).fringe :=
      ⟨collar.1, by linarith [(abs_lt.mp collar.2).1],
        (collar_inward_next T.geometry (by omega : l.val + 1 < m) collar).2.1.le⟩
    have small := jump i s l (by omega) z fringe ((RateThreshold.ready_append J G).mp (parts _ after).1).2
      (depth z after)
    rw [nextZeroPrefixJet_of_lt _ _ _ l j eq, zero_mul, neg_zero, Real.exp_zero, mul_one] at small
    unfold error jetError
    rwa [← mul_sub, sub_sub_sub_cancel_right]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (W.joined (σ i) (O.evaluation i) w z) _).trans
    ((add_le_add (close z) near).trans_eq (add_halves _))

#print axioms JetWeight.sideJet

end Hilbert16.CleanRoom.Route
