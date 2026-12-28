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
import Hilbert16.CleanRoom.Calculus.ScheduledLocalCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeJoined
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeProximity
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.Pending.InnerGoodSlab
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateSeams
/-! # The common analytic approximation of the weighted jet

Apply the area correction to the whole inner wedge once. Compare
with each band at its own points, including the incoming collar.
The start needed for a prescribed tolerance is a numerical threshold.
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

def goodCut (T : PacketTest F n b R) (p : Fin m) (a : ℝ) : Set ℂ :=
  innerGoodDomain T.geometry p ∩ {v : ℂ | a < v.re}

theorem wedgeCorrection (nonneg : 0 ≤ K) (tol : 0 < η) :
    ∃ start, ∀ {T : PacketTest F n b R} {p : Fin m} {a : ℝ} {f : ℂ → ℂ},
      T.geometry.commonStart < a → start < a →
      (∀ z, z ∈ coupledDomain T.geometry (wedgeSign z) p → a ≤ z.re →
        ContDiffAt ℝ 1 f z ∧ ‖pathDefect f z‖ ≤ K * Real.exp (-z.re) ∧ |z.im| ≤ 1) →
      ∃ g, DiffContOnCl ℂ g (goodCut T p a) ∧ ∀ z, ‖g z - f z‖ ≤ η := by
  obtain ⟨start, correct⟩ := localCorrection nonneg tol
  refine ⟨start, ?_⟩
  intro T p a f past late smooth
  have opened : IsOpen (goodCut T p a) :=
    (innerGoodDomain_isOpen _ _).inter (isOpen_Ioi.preimage Complex.continuous_re)
  have cut := (innerGoodDomain_slab_closure T.geometry p past).1
  have on (v) (hv : v ∈ closure (goodCut T p a)) :=
    smooth v (wedgePoint (T := T) (past.trans_le (cut v hv).1) ((cut v hv).2 _)) (cut v hv).1
  apply correct opened
  · exact fun v hv => (on v (subset_closure hv)).1.contDiffWithinAt
  · exact fun v hv => (on v hv).1.continuousAt.continuousWithinAt
  · exact fun v hv => ⟨late.trans hv.2, (on v (subset_closure hv)).2.2⟩
  · exact fun v hv => (on v (subset_closure hv)).2.1

set_option maxHeartbeats 2400000 in
theorem JetWeight.correct (W : JetWeight F p)
    (rates : CommonFar A A.threshold) (angular : O.family.InAngularRooms)
    (hw : w ∈ Q.derivatives) (words : Q.derivatives ⊆ R.derivatives) (empty : [] ∈ R.derivatives)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z))
    (tol : 0 < η) :
    ∃ H, CommonFar A H ∧ ∀ i a, (O.family.test i).geometry.commonStart < a →
      lead ≤ a - ((A.test i).workingAnchor - R.backstep) →
      (∀ u, a ≤ u → H.Ready (A.test i).path u) →
      ∃ g, DiffContOnCl ℂ g (goodCut (O.family.test i) p a) ∧
        ∀ j, j ≤ p → ∀ z : ℂ, a ≤ z.re →
          z ∈ ((O.family.test i).geometry.room (wedgeSign z) j).domain →
          (j < p → signedHeight (wedgeSign z) z ≤ ((O.family.test i).geometry.room (wedgeSign z) j).good z.re) →
          ‖g z - W.error (O.evaluation i) (wedgeSign z) j w z‖ ≤ η := by
  obtain ⟨N, σ, J, K, common, pos, smooth⟩ := W.joinedRegular rates angular hw words empty labels coeff presence (jetGapsBelow gaps hw _)
  obtain ⟨start, correct⟩ := wedgeCorrection (F := F) (R := R) pos (half_pos tol)
  obtain ⟨G, named, jump⟩ := W.weightedGap gaps rates hw (half_pos tol)
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family start
  refine ⟨⟨J.comparisons ++ G.comparisons ++ L.comparisons⟩, (common.append named).append cl, ?_⟩
  intro i a past late ready
  have parts (u) (hu : a ≤ u) := (RateThreshold.ready_append _ L).mp (ready u hu)
  have enough := (time i a past ((O.ready_iff i L a).mpr (parts _ le_rfl).2)).late
  have depth (z : ℂ) (hz : a ≤ z.re) : lead ≤ familyLead A i z := late.trans (sub_le_sub hz le_rfl)
  obtain ⟨g, hol, close⟩ := correct (T := O.family.test i) (p := p) (f := W.joined (σ i) (O.evaluation i) w)
    past enough (fun z hz h => smooth i z hz ((RateThreshold.ready_append J G).mp (parts _ h).1).1 (depth z h))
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
    rw [nextZeroPrefixJet_of_lt _ _ _ l j eq] at small
    unfold error jetError
    rwa [← mul_sub, sub_sub_sub_cancel_right]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (W.joined (σ i) (O.evaluation i) w z) _).trans
    ((add_le_add (close z) near).trans_eq (add_halves _))

#print axioms wedgeCorrection
#print axioms JetWeight.correct

end Hilbert16.CleanRoom.Route
