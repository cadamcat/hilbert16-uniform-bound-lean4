import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeInside
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # The last comparison of a weighted jet

An ordinary derivative runs to the last band. For a free word
one stops at its first differentiated free input. The next jet
and the ordinary terminal jet are then both zero. When the stop
is the first band the two-barrier estimate finishes the comparison.
Source: `03-separation.tex:435–481,1197–1209`,
`04-calculus.tex:494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {node : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {η lead : ℝ}

def LastJetAt (F : FlagSignature m k) (w : List (ComplexDerivativeSlot (n + k))) (node : Fin m) : Prop :=
  node.val + 1 = m ∨ ∃ l, F.freeNode l = node ∧ EarliestFreeDerivative (F := F) w l

theorem JetWeight.weightedLast (W : JetWeight F node) (stop : LastJetAt (n := n) F w node)
    (presence : ZeroPrefixPresence O)
    (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z))
    (rates : CommonFar A A.threshold) (hw : w ∈ Q.derivatives) (tol : 0 < η) :
    ∃ N, CommonFar A N ∧ ∀ i s z, z ∈ ((O.family.test i).geometry.room s node).fringe →
      N.Ready (A.test i).path z.re → lead ≤ familyLead A i z → ‖W.error (O.evaluation i) s node w z‖ ≤ η := by
  obtain ⟨H, common, estimate⟩ := W.weightedGap gaps rates hw tol
  obtain ⟨G, named, _, _, next⟩ := presence
  refine ⟨⟨H.comparisons ++ A.threshold.comparisons ++ G.comparisons⟩,
    (common.append rates).append named, ?_⟩
  intro i s z fringe ready late
  obtain ⟨left, rg⟩ := (RateThreshold.ready_append _ G).mp ready
  obtain ⟨rh, ra⟩ := (RateThreshold.ready_append H A.threshold).mp left
  have bound := estimate i s node le_rfl z fringe rh late
  by_cases earlier : node.val + 1 < m
  · obtain ⟨l, eq, free⟩ := stop.resolve_left (ne_of_lt earlier)
    have target : ForwardTarget A G i z :=
      ⟨(A.test i).cut_le_re_of_mem_room (O.domain_subset i s node fringe.1), RateThreshold.Ready.rateReady ra, rg⟩
    rw [nextZeroPrefixJet, dite_eq_left earlier, raw_jet_eq_zero_of_later (O.evaluation i) s _ l
      (show (F.freeNode l).val < node.val + 1 by rw [eq]; omega) w free.1
      (next i s node z fringe target earlier), sub_zero] at bound
    rw [error, free_terminal_zero _ free]
    exact bound
  rw [nextZeroPrefixJet, dite_eq_right earlier] at bound
  exact bound

set_option maxHeartbeats 1700000 in
theorem JetWeight.wedgeCost (W : JetWeight F node) (regime : PacketRegimeWitness C)
    (rates : CommonFar A A.threshold)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (short : R.safeIntervalLength ≤ 1) (first : node.val = 0)
    (stop : LastJetAt (n := n) F w node)
    (hw : w ∈ Q.derivatives) (words : Q.derivatives ⊆ R.derivatives)
    (labels : ∀ s, (s, (⟨node.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (lead0 : 0 ≤ lead)
    (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z)) (tol : 0 < η) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i s z, z ∈ ((O.family.test i).geometry.room s node).belowSide →
        z ∉ ((O.family.test i).geometry.room s node).fringe → 0 ≤ signedHeight s z →
        gate.Ready (A.test i).path z.re → lead + 2 * bandDelay ≤ familyLead A i z →
        W.cost (O.evaluation i) s node w z ≤ η := by
  let δ := η / Real.exp |W.power| / Real.exp 1
  have δ0 : 0 < δ := by unfold δ; positivity
  obtain ⟨N, named, edge⟩ := W.weightedLast stop presence gaps rates hw δ0
  obtain ⟨G, common, bound⟩ := W.wedgeInside regime O rates explicit short first
    (words hw) labels coeff δ0 lead0 named edge
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family 0
  refine ⟨⟨G.comparisons ++ L.comparisons⟩, common.append cl, ?_⟩
  intro i s z hit inside up ready late
  obtain ⟨go, clock⟩ := (RateThreshold.ready_append G L).mp ready
  have accurate := time i z.re ((O.family.test i).geometry.commonStart_lt_of_mem_room hit.1)
    ((O.ready_iff i _ _).mpr clock)
  refine (W.error_compare _ w le_rfl hit.1 accurate.accurate.le).2.trans
    ((mul_le_mul_of_nonneg_left (bound i s z hit inside up go late) (Real.exp_pos _).le).trans ?_)
  unfold δ
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne', mul_div_cancel₀ _ (Real.exp_pos _).ne']

#print axioms JetWeight.weightedLast
#print axioms JetWeight.wedgeCost

end Hilbert16.CleanRoom.Route
