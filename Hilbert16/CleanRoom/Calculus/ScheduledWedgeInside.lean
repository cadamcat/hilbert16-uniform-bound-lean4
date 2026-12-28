import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeMaximum
import Hilbert16.CleanRoom.Calculus.ScheduledWedgePrice
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # The interior of the first good contour

Apply the two-barrier estimate to the weighted difference on
the whole inner wedge. The same numerical threshold gives both
the lateral estimate and the vertical growth bound all the way
back to the selected left column.
Source: `03-separation.tex:435–481,1197–1209,1335–1374`,
`04-calculus.tex:34–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {s : Bool} {j node : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {a price η lead : ℝ} {z : ℂ}

private theorem wedgeRegular {f : ℂ → ℂ} {U : Set ℂ} (smooth : AnalyticOnNhd ℂ f (closure U)) :
    DiffContOnCl ℂ f U :=
  ⟨fun z hz => (smooth z (subset_closure hz)).differentiableAt.differentiableWithinAt, smooth.continuousOn⟩

set_option maxHeartbeats 2600000 in
theorem JetWeight.wedgeAtPoint (W : JetWeight F node) (E : PacketEvaluation C T)
    (first : j.val = 0) (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (started : T.geometry.commonStart < a) (pos : 0 < price) (tol : 0 < η)
    (growth : ∀ s v, v ∈ (T.geometry.room s j).belowSide → a ≤ v.re →
      BandClock T v.re 0 ∧ v ∈ E.domain s ⟨j.castSucc, 0⟩ ∧
      1 ≤ ((T.geometry.determination s j).scale j v).re ∧
      ‖W.error E s j w v‖ ≤ Real.exp (price * ((T.geometry.determination s j).scale j v).re))
    (edge : ∀ s v, v ∈ (T.geometry.room s j).fringe → a ≤ v.re → ‖W.error E s j w v‖ ≤ η)
    (hit : z ∈ (T.geometry.room s j).belowSide) (inside : z ∉ (T.geometry.room s j).fringe)
    (height : 0 ≤ signedHeight s z) (before : a < z.re)
    (early : 9 * T.path.referenceLog j a ≤ T.path.referenceLog j z.re)
    (deep : 3 * (Real.log (4 * ((price + η⁻¹) * Real.exp 1)) + 1) ≤ T.path.referenceLog j z.re) :
    ‖W.error E s j w z‖ ≤ Real.exp 1 * η := by
  let G := T.geometry
  let U := innerGoodDomain G j ∩ {v : ℂ | a < v.re}
  obtain ⟨closed, boundary⟩ := innerGoodDomain_slab_closure G j started
  have room (v : ℂ) (hv : v ∈ closure U) (t : Bool) (up : 0 ≤ signedHeight t v) :=
    firstBelowGood (G := G) first (started.trans_le (closed v hv).1) up ((closed v hv).2 t)
  have read (v : ℂ) (hv : v ∈ closure U) (t : Bool) (up : 0 ≤ signedHeight t v) :=
    growth t v (room v hv t up) (closed v hv).1
  have mark v hv := read v hv (wedgeSign v) (wedgeSign_height v)
  have raw v hv := room v hv (wedgeSign v) (wedgeSign_height v)
  have angle v hv := wedgeAngle (raw v hv).1 (wedgeSign_height v) ((closed v hv).2 _) (mark v hv).1.accurate
  have log : DiffContOnCl ℂ (wedgeLog T j) U :=
    wedgeRegular fun v hv => wedgeLog_analytic E first (fun t up => (room v hv t up).1)
  have hol : DiffContOnCl ℂ (W.wedge E j w) U :=
    wedgeRegular fun v hv => W.wedge_analytic E first coeff (fun t up => (room v hv t up).1)
      (fun t up => (read v hv t up).2.1) w
  have mono : MonotoneOn (T.path.referenceLog j) (Ici a) :=
    (referenceLog_strictMonoOn G j).monotoneOn.mono (Ici_subset_Ioi.mpr started)
  have rim (v : ℂ) (hv : v ∈ frontier U) : v.re = a ∨ ‖W.wedge E j w v‖ ≤ η := by
    rcases boundary v hv with left | ⟨t, eq⟩
    · exact Or.inl left
    right
    have cl := frontier_subset_closure hv
    have past : (G.room t j).start < v.re := by rw [G.common_start]; exact started.trans_le (closed v cl).1
    have up := eq.trans_gt ((G.room t j).collar_small _ past).1
    have sign : wedgeSign v = t := by
      cases t <;> simp [wedgeSign, signedHeight, lateralSign] at up ⊢ <;> linarith
    unfold wedge
    rw [sign]
    have h := room v cl t up.le
    exact edge t v ⟨h.1, by rw [eq]; exact sub_lt_self _ ((G.room t j).collar_positive _ past), h.2⟩
      (closed v cl).1
  have hz : z ∈ U := ⟨firstInsideWedge hit inside height, before⟩
  have result := wedgeMaximum hol log pos.le tol (wedgeTilt_pos G j) (fun v hv => (closed v hv).1)
    (fun v hv => (angle v hv).1) (fun v hv => (mark v hv).1.log_le (raw v hv).1 le_rfl) mono
    (fun v hv => (angle v hv).2) (fun v hv => (mark v hv).2.2.1) (fun v hv => (mark v hv).1.strip (raw v hv).1)
    (fun v hv => (mark v hv).2.2.2) rim hz early deep
  by_cases same : wedgeSign z = s
  · simpa only [wedge, same] using result
  have eq : z.im = 0 := by
    cases s <;> simp [wedgeSign, signedHeight, lateralSign] at same height <;> linarith
  have left := (read z (subset_closure hz) true (by simp [signedHeight, eq])).2.1
  have right := (read z (subset_closure hz) false (by simp [signedHeight, eq])).2.1
  unfold wedge error jetError at result
  unfold error jetError
  have choose : wedgeSign z = true := if_pos eq.ge
  rw [choose] at result
  cases s
  · rw [rootJet_eq E first left right w] at result
    exact result
  · exact result

set_option maxHeartbeats 2600000 in
theorem JetWeight.wedgeInside (W : JetWeight F node) (regime : PacketRegimeWitness C)
    (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (short : R.safeIntervalLength ≤ 1) (first : j.val = 0)
    (hw : w ∈ R.derivatives) (labels : ∀ s, (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (tol : 0 < η) (lead0 : 0 ≤ lead) {N : RateThreshold m} (named : CommonFar A N)
    (edge : ∀ i s v, v ∈ ((O.family.test i).geometry.room s j).fringe →
      N.Ready (A.test i).path v.re → lead ≤ familyLead A i v → ‖W.error (O.evaluation i) s j w v‖ ≤ η) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∀ i s z,
      z ∈ ((O.family.test i).geometry.room s j).belowSide → z ∉ ((O.family.test i).geometry.room s j).fringe →
      0 ≤ signedHeight s z → gate.Ready (A.test i).path z.re → lead + 2 * bandDelay ≤ familyLead A i z →
        ‖W.error (O.evaluation i) s j w z‖ ≤ Real.exp 1 * η := by
  obtain ⟨H, K, common, pos, growth⟩ := W.wedgePrice O rates first hw labels coeff
  obtain ⟨gate, numerical, pick⟩ := wedgeLeftColumn regime O rates explicit short (common.append named)
  let depth := 3 * (Real.log (4 * ((K + η⁻¹) * Real.exp 1)) + 1)
  let L := rateGapLevelThreshold m depth
  refine ⟨⟨gate.comparisons ++ L.comparisons⟩, numerical.append (rateGapLevelThreshold_commonFar A _), ?_⟩
  intro i s z hit inside up ready late
  obtain ⟨chosen, high⟩ := (RateThreshold.ready_append gate L).mp ready
  have past : (A.test i).geometry.commonStart + 2 * bandDelay ≤ z.re := by
    rw [(A.test i).geometry_backstep]
    unfold familyLead at late
    linarith
  obtain ⟨a, started, later, before, _, early, after⟩ := pick i z.re past chosen
  refine W.wedgeAtPoint _ first coeff started pos tol
    (fun t v h hv => growth i t v h ((RateThreshold.ready_append H N).mp (after _ hv)).1) ?_
    hit inside up before (early j) (rateGapLevelThreshold_log_ge ((O.ready_iff i L z.re).mpr high) j)
  intro t v h hv
  apply edge i t v h ((RateThreshold.ready_append H N).mp (after _ hv)).2
  unfold familyLead at late ⊢
  unfold bandDelay at late
  linarith

#print axioms JetWeight.wedgeAtPoint
#print axioms JetWeight.wedgeInside

end Hilbert16.CleanRoom.Route
