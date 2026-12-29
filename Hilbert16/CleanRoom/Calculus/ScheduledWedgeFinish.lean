import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ScheduledWedgePrice
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeMaximum
/-! # The last comparison of a weighted jet

An ordinary derivative runs to the last band. For a free word
one stops at its first differentiated free input. The next jet
and the ordinary terminal jet are then both zero. When the stop
is the first band the two-barrier estimate finishes the comparison.
Source: `03-separation.tex:435–481,1197–1209`,
`04-calculus.tex:494–537,561–605`. -/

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

end Hilbert16.CleanRoom.Route
