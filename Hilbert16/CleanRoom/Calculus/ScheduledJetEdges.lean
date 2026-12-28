import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveGapTransfer
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledFringeEdge
import Hilbert16.CleanRoom.Calculus.ScheduledJetEstimates
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledPointGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledSlabInput
import Hilbert16.CleanRoom.Calculus.ScheduledUniformPoints
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # The estimates on both contours of a weighted jet

The ordinary and free terminal comparisons apply on the closed
fringe at its inner edge. The earlier edge needs continuity on
that earlier determination. The same cleaned gap gives both the
comparison in the overlap and the final ordinary transition.
Source: `03-separation.tex:115–172,1199–1209`,
`04-calculus.tex:494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
  {c : CoreConfiguration D S room words} {far : RateThreshold m}
  {s : Bool} {p j node : Fin m} {lead η : ℝ} {w : List (ComplexDerivativeSlot (n + k))}

namespace JetWeight

variable (W : JetWeight F node)

theorem atEdge (common : CommonFar c.A far) (retained : j ≤ node)
    (points : UniformOnPaid c far lead s j (fun i => W.cost (c.O.evaluation i) s j w))
    (tol : 0 < η) :
    ∃ H, CommonFar c.A H ∧ ∀ i z, BandEdge (c.O.family.test i) s j z →
      H.Ready (c.A.test i).path z.re → lead ≤ familyLead c.A i z →
        ‖W.error (c.O.evaluation i) s j w z‖ ≤ η := by
  obtain ⟨L, cl, time⟩ := bandClockThreshold c.O.family 0
  obtain ⟨d, bound⟩ := points (η / Real.exp |W.power|) (div_pos tol (Real.exp_pos _))
  let H := rateGapLevelThreshold m d
  refine ⟨⟨c.A.threshold.comparisons ++ far.comparisons ++ L.comparisons ++ H.comparisons⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact c.rateGap e h
    · exact common e h
    · exact cl e h
    · exact rateGapLevelThreshold_commonFar c.A d e h
  intro i z edge ready late
  obtain ⟨r, high⟩ := (RateThreshold.ready_append _ H).mp ready
  obtain ⟨r, low⟩ := (RateThreshold.ready_append _ L).mp r
  obtain ⟨base, enough⟩ := (RateThreshold.ready_append c.A.threshold far).mp r
  have clock := time i z.re ((c.O.family.test i).geometry.commonStart_lt_of_mem_room edge.1.1)
    ((c.O.ready_iff i _ _).mpr low)
  have cut := (c.A.test i).cut_le_re_of_mem_room (c.O.domain_subset i s j edge.1.1)
  have good := bound i z ⟨edge.1, edge.2.1, ⟨cut, RateThreshold.Ready.rateReady base, enough⟩,
    edge.2.2.1.le⟩ high late (Or.inl edge.2.2.2)
  exact (W.error_compare _ w retained edge.1.1 clock.accurate.le).1.trans
    ((mul_comm _ _).le.trans ((le_div_iff₀ (Real.exp_pos _)).mp good))

theorem edgeEstimates (common : CommonFar c.A far) (retained : j ≤ node) (next : p.val + 1 = j.val)
    (gaps : ZeroPrefixGapsOn c.request' c.O (fun i z => lead ≤ familyLead c.A i z))
    (points : ∀ l, l ≤ node → UniformOnPaid c far lead s l (fun i => W.cost (c.O.evaluation i) s l w))
    (hw : w ∈ c.request'.derivatives) (tol : 0 < η) :
    ∃ H, EdgeEstimates c.O s p j (fun i l => W.error (c.O.evaluation i) s l w) H lead η := by
  have earlier : p ≤ node := (Fin.le_def.mpr (by omega : p.val ≤ j.val)).trans retained
  have third : 0 < η / 3 := by positivity
  obtain ⟨A, ca, upper⟩ := W.atEdge common retained (points j retained) tol
  obtain ⟨B, cb, lower⟩ := W.atEdge common earlier (points p earlier) third
  obtain ⟨G, cg, gap⟩ := W.weightedGap gaps c.rateGap hw third
  obtain ⟨L, _, _, est⟩ := W.bandEstimates c.O c.rateGap earlier (c.working.2.2.1 hw)
    (c.labels s p) (c.coefficients true)
  let H : RateThreshold m := ⟨A.comparisons ++ B.comparisons ++ G.comparisons ++ L.comparisons⟩
  have parts (i : c.ι) (u : ℝ) (r : H.Ready (c.A.test i).path u) :
      A.Ready (c.A.test i).path u ∧ B.Ready (c.A.test i).path u ∧
        G.Ready (c.A.test i).path u ∧ L.Ready (c.A.test i).path u := by
    obtain ⟨r, l⟩ := (RateThreshold.ready_append _ L).mp r
    obtain ⟨r, g⟩ := (RateThreshold.ready_append _ G).mp r
    obtain ⟨a, b⟩ := (RateThreshold.ready_append A B).mp r
    exact ⟨a, b, g, l⟩
  refine ⟨H, ((ca.append cb).append cg).append est.common,
    fun i z edge r => upper i z edge (parts i _ r).1, ?_, ?_, ?_⟩
  · intro last i z fringe r late
    have d := gap i s j retained z fringe (parts i _ r).2.2.1 late
    rw [nextZeroPrefixJet, dite_eq_right (by omega : ¬ j.val + 1 < m)] at d
    exact d.trans (by linarith)
  · intro i z edge r late
    exact ⟨(est.smooth i z edge.1 (parts i _ r).2.2.2).continuousAt,
      lower i z edge (parts i _ r).2.1 late⟩
  · intro i z fringe r late
    have d := gap i s p earlier z fringe (parts i _ r).2.2.1 late
    rw [nextZeroPrefixJet_of_lt _ _ _ p j next] at d
    rw [norm_sub_rev]
    unfold error jetError
    rwa [← mul_sub, sub_sub_sub_cancel_right]

#print axioms edgeEstimates

end JetWeight
end Hilbert16.CleanRoom.Route
