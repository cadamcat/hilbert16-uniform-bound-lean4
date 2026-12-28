import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledBandControl
import Hilbert16.CleanRoom.Calculus.ScheduledBandGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledBandRegion
import Hilbert16.CleanRoom.Calculus.ScheduledLogDefect
import Hilbert16.CleanRoom.Calculus.ScheduledSlabEstimate
import Hilbert16.CleanRoom.Calculus.ScheduledSlabInput
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.RateDefects
/-! # Propagation from both edges through the interior of a band

The cleaned gaps are used a fixed distance before the column of
the estimate. The left end is chosen on the response itself.
The right end can depend on the member's exceptional constant
because only one finite subdomain is needed at each target.
Source: `03-separation.tex:149–172,435–499,1199–1209,1335–1374`,
`04-calculus.tex:46–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {s : Bool} {p j : Fin m}
  {f : ι → Fin m → ℂ → ℂ} {H N : RateThreshold m} {lead η price K : ℝ}

theorem verticalRightEnd (T : PacketTest F n b R) (j : Fin m) (u level : ℝ) :
    ∃ b : ℝ, u < b ∧ level ≤ T.path.referenceLog j b ∧
      T.path.enteringExceptional j ≤ T.path.scale j b := by
  obtain ⟨b, later, large, paid⟩ :=
    ((eventually_gt_atTop u).and (((T.geometry.reference_diverges j).eventually (eventually_ge_atTop level)).and
      ((T.geometry.reference_diverges j).eventually (eventually_ge_atTop (T.path.enteringExceptional j))))).exists
  exact ⟨b, later, large, paid.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩

def bandDelay : ℝ := bandSpan + 4

set_option maxHeartbeats 4500000 in
theorem BandEstimates.inside (est : BandEstimates O s j f H price K)
    (rates : CommonFar A A.threshold) (regime : PacketRegimeWitness C)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (short : R.safeIntervalLength ≤ 1) (empty : [] ∈ R.derivatives)
    (next : p.val + 1 = j.val) (pos : 0 < η) (lead0 : 0 ≤ lead)
    (edges : EdgeEstimates O s p j f N lead η) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i z, z ∈ ((O.family.test i).geometry.room s j).belowSide →
        z ∉ ((O.family.test i).geometry.room s j).fringe →
        gate.Ready (A.test i).path z.re → lead + bandDelay ≤ familyLead A i z →
        ‖f i j z‖ ≤ (2 * Real.exp 2 + 1) * η := by
  have numerical : CommonFar O.family O.family.threshold := by
    intro e he
    obtain ⟨t, ht, eq⟩ := O.family_threshold_expressions e he
    rw [eq]
    exact rates t ht
  obtain ⟨D, M, commonD, posM, logBound⟩ := logarithmDefectEstimate O.bounds numerical empty
  obtain ⟨start, maximum⟩ := BandSlab.estimate (est.nonnegative.trans (le_max_left K M)) pos
  obtain ⟨S, commonS, clock⟩ := bandClockThreshold O.family start
  let W : RateThreshold m := ⟨H.comparisons ++ N.comparisons ++ D.comparisons ++ S.comparisons⟩
  have common : CommonFar A W := by
    intro e he
    simp only [W, List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact est.common e h
    · exact edges.common e h
    · exact commonD e h
    · exact commonS e h
  obtain ⟨T, commonT, select⟩ := safeLeftColumn regime O rates explicit short common
  let depth := 3 * (Real.log (2 * (price + η⁻¹)) + 4)
  refine ⟨⟨T.comparisons ++ (rateGapLevelThreshold m depth).comparisons⟩, ?_, ?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (commonT e) (rateGapLevelThreshold_commonFar A depth e)
  intro i z below inside ready late
  obtain ⟨go, large⟩ := (RateThreshold.ready_append T (rateGapLevelThreshold m depth)).mp ready
  have past : (A.test i).geometry.commonStart + bandSpan + 3 < z.re := by
    rw [(A.test i).geometry_backstep]
    unfold familyLead bandDelay at late
    linarith
  obtain ⟨a, started, early, before, safe, small, after⟩ := select i z.re past go
  let U := O.family.test i
  have high : depth ≤ U.path.referenceLog j z.re :=
    rateGapLevelThreshold_log_ge ((O.ready_iff i _ _).mpr large) j
  obtain ⟨b, beyond, later, absorbs⟩ := verticalRightEnd U j z.re
    (6 * U.path.referenceLog j z.re + 5 * Real.log (2 * (price + η⁻¹)) + 30)
  let B := bandSlab U.geometry s j a b
  have leadAt : (A.test i).workingAnchor - R.backstep + lead ≤ a := by
    unfold familyLead bandDelay at late
    linarith
  have windows (u) (hu : a ≤ u) : H.Ready (A.test i).path u ∧ N.Ready (A.test i).path u ∧
      D.Ready U.path u ∧ S.Ready U.path u := by
    obtain ⟨h, r⟩ := (RateThreshold.ready_append _ _).mp (after u hu)
    obtain ⟨h, d⟩ := (RateThreshold.ready_append _ _).mp h
    obtain ⟨h, n⟩ := (RateThreshold.ready_append _ _).mp h
    exact ⟨h, n, (O.ready_iff i _ u).mpr d, (O.ready_iff i _ u).mpr r⟩
  have time (u) (hu : u ∈ Icc a b) := clock i u (started.trans_le hu.1) (windows u hu.1).2.2.2
  have points (w) (hw : w ∈ B.points) := bandSlab_points U.geometry s j started hw
  have controls : B.Controls (f i j) (centeredLog U.geometry s j) (U.path.referenceLog j) (max K M) start := by
    apply bandSlab_controls (by omega) started time
    · intro w hw
      exact est.smooth i w (points w hw) (windows _ hw.1.1).1
    · intro w hw
      exact (est.defect i w (points w hw) (windows _ hw.1.1).1).trans (le_max_left _ _)
    · intro w hw interval L nonneg
      exact (logBound i s j w hw (windows _ interval.1).2.2.1 nonneg).trans (le_max_right _ _)
  obtain ⟨bottom, top⟩ := edges.slab next pos i a b started leadAt (fun u hu => (windows u hu).2.1)
  have last : U.geometry.commonStart < b := started.trans (before.trans beyond)
  have nonneg (u : ℝ) (start : U.geometry.commonStart < u) : 0 ≤ U.path.referenceLog j u :=
    zero_le_one.trans (U.geometry.reference_positive s j j u (by rwa [U.geometry.common_start])).le
  have ends (w) (hw : w ∈ B.points) (vertical : w.re = B.left ∨ w.re = B.right) :
      ‖f i j w‖ ≤ Real.exp (price * Real.exp (U.path.referenceLog j w.re)) := by
    apply est.growth i w (points w hw) (windows _ hw.1.1).1
    rcases vertical with left | right
    · rw [left]; exact Or.inl safe
    · rw [right]; exact Or.inr absorbs
  exact maximum controls est.pos (nonneg a started) (nonneg b last) bottom top ends z
    (bandSlab_contains U.geometry s j ⟨before.le, beyond.le⟩ below inside) ⟨before, beyond⟩
    (small j) high later

#print axioms verticalRightEnd
#print axioms BandEstimates.inside

end Hilbert16.CleanRoom.Route
