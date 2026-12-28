import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameReads
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedBufferWeights
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.StripHardConstants
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The angular estimates at the points of the trials which a chart serves

A chart that serves its frame evaluates a scalar with this frame along the trials at all far points of a
family. The angular law of the scalar then reads its band raw at the point, at the determination of the free
path, with the logarithms of the reference member. Above the lower edge of the own collar the next raw is
read too. The determination belongs to the chart, so finitely many scalars are read at the same one.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–122,197–205,494–605,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

theorem ChartFrameServed.serves (h : ChartFrameServed C) :
    ∃ (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ),
      2 < power ∧ ServesFrame C mark order power := by
  obtain ⟨mark, order, power, large, serves, -⟩ := h
  exact ⟨mark, order, power, large, serves power large le_rfl⟩

section Serving

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}

/-- The input of a served test at the point of its trial. -/
theorem FrameServing.input_point (S : FrameServing C mark power W X) (i : ι) :
    (S.actual.test i).input (X.point i) = X.input i := by
  simp only [PacketTest.input, FrameTrials.input, S.free_log i, S.ordinary i, X.tests.test_value]

/-- A trial point above the lower edge of a collar of the reference is above the good contour of the served test. -/
theorem FrameServing.above (S : FrameServing C mark power W X) (i : ι) (p : Fin m)
    (over : ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
      ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i)) :
    ((S.actual.test i).geometry.room (X.sign i) p).good (X.point i).re < signedHeight (X.sign i) (X.point i) := by
  have started : ((S.actual.test i).geometry.room (X.sign i) p).start < (X.point i).re := by
    rw [(S.actual.test i).geometry.common_start]
    exact S.before i
  linarith [S.clear i p over, ((S.actual.test i).geometry.room (X.sign i) p).collar_positive _ started]

/-- A trial point stays above the good contour of the previous band in the rooms of the served test. -/
theorem FrameServing.clearPoint (S : FrameServing C mark power W X) (i : ι) :
    ClearPoint (S.actual.test i) (X.sign i) (X.band i) (X.point i) := by
  refine ⟨?_, X.upward i, S.usable i, fun h => ?_⟩
  · rw [← (S.actual.test i).geometry_backstep]
    exact S.before i
  · refine S.above i _ ?_
    have room := (X.usable i).1
    rw [← (A.test i).geometry.entering_boundary (X.sign i) (X.band i) h (X.point i).re
      (((A.test i).geometry.common_start _ _) ▸ room.1)]
    exact room.2.1

/-- A far reference column is a target of the served test. -/
theorem FrameServing.target_of_ready (S : FrameServing C mark power W X) {late : RateThreshold m}
    (common : CommonFar S.actual late) (i : ι) (ready : late.Ready (A.test i).path (X.point i).re) :
    ForwardTarget S.actual late i (X.point i) := by
  refine ⟨(S.actual.test i).geometry_backstep.symm.le.trans (S.before i).le, S.ready i, fun e he => ?_⟩
  have same := (common e he).eval_congr (P := (A.test i).path) (Q := (S.actual.test i).path)
    (u := (X.point i).re) fun l => ⟨S.logarithm_eq i l, S.rate_eq i l⟩
  exact (ready e he).trans_eq same.symm

/-- The real determination of the chart is that of the first band of every path of a far trial.
Source: `04-calculus.tex:95–109,223–241`. -/
theorem FrameServing.firstBand_mark (S : FrameServing C mark power W X) (i : ι) (sign : Bool) :
    mark (A.test i).path.freeLog sign C.firstBand =
      C.realLift (freePathInput (A.test i).path (X.tests.reference i) (X.point i).re) := by
  have past : (S.actual.test i).workingAnchor - W.backstep < (X.point i).re := by
    rw [← (S.actual.test i).geometry_backstep]
    exact S.before i
  have h := S.real_lift i sign (X.point i).re past
  rw [S.lifts i] at h
  rw [h]
  congr 1
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp only [packetRealSourcePath, freePathInput, Fin.append_left, S.ordinary i, X.tests.test_reference]
  · simp only [packetRealSourcePath, freePathInput, Fin.append_right, S.free_log i]

end Serving

/-- Finitely many thresholds of one family have a common one. -/
theorem exists_commonFar_finite {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} [Fintype κ]
    (A : ControlledPacketTests F b₁ R₁ ι) (H : κ → RateThreshold m) (common : ∀ e, CommonFar A (H e)) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ e (P : FreePath F) (u : ℝ), far.Ready P u → (H e).Ready P u := by
  classical
  refine ⟨⟨(Finset.univ : Finset κ).toList.flatMap fun e => (H e).comparisons⟩, fun e he => ?_, fun e P u ready c hc => ?_⟩
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp he
    exact common a e ha
  · exact ready c (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hc⟩)

theorem BandRead.weaken {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {M M' weight ε : ℝ} {logs : Fin k → ℝ}
    {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace (n + k)}
    {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag Y} (h : BandRead K R M weight ε logs r) (le : M ≤ M') :
    BandRead K R M' weight ε logs r :=
  ⟨fun word mem ordinary => (h.ordinary word mem ordinary).trans le, h.close, h.free⟩

theorem BandSeam.weaken {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {error error' : ℝ}
    {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Y : ComplexSpace (n + k)}
    {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y} (h : BandSeam K R error lift r)
    (le : error ≤ error') : BandSeam K R error' lift r :=
  ⟨fun next => by
    obtain ⟨r', same⟩ := h.next next
    exact ⟨r', fun word mem => (same word mem).trans le⟩, fun last word mem => (h.last last word mem).trans le⟩

/-- The seam in terms of the own logarithm of a chart at the same point: the error is exponentially small in the real
part of its exponential. Source: `04-calculus.tex:95–109,494–605,971–996`. -/
def OwnSeam (C K : PacketCore Tag F n b) (R : PacketRequest m n k b) (M p : ℝ) (lift : Bool → Fin m → Tag) {sign : Bool}
    {j : Fin m} {Y : ComplexSpace (n + k)} (r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y) : Prop :=
  ∀ f : RepresentativeAt (C.logarithm sign j j) (lift sign j) Y, 0 ≤ (Complex.exp f.value).re ∧
    BandSeam K R (M * Real.exp (-p * (Complex.exp f.value).re)) lift r

theorem OwnSeam.weaken {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {M M' p p' : ℝ} {lift : Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {Y : ComplexSpace (n + k)} {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y}
    (h : OwnSeam C K R M p lift r) (M0 : 0 ≤ M) (le : M ≤ M') (slow : p' ≤ p) : OwnSeam C K R M' p' lift r := fun f => by
  obtain ⟨positive, seam⟩ := h f
  refine ⟨positive, seam.weaken ?_⟩
  have : -p * (Complex.exp f.value).re ≤ -p' * (Complex.exp f.value).re :=
    mul_le_mul_of_nonneg_right (neg_le_neg slow) positive
  exact mul_le_mul le (Real.exp_le_exp.mpr this) (Real.exp_nonneg _) (M0.trans le)

/-- One scalar is read at the points of all trials which the chart serves in one neighbourhood at one working request
of its law, where the trials start a lead before their points: the served tests start at the trials, and the law reads
them its one lead past their cuts. The lead is the one lead of the law, given before the trials; the constants are fixed
after the trials, with the controls of the served family; the members are read where the threshold of the starts is ready at their starts, past their cuts, with the real
input in the real room a step before them, the trials being slow from that step on.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–122,197–205,494–605,795–855`. -/
theorem JointGrowth.ServesStartsAt.bandReadAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {jets : ℕ} {K : PacketCore Tag F n b}
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm) {R W : PacketRequest m n k b}
    (into : R.Refines W) {lead : ℝ} (reads : AngularBandReadsLed K C power mark R W lead) (shape : LeftSlack.BlockShape F)
    {side back : ℝ} (back0 : 0 ≤ back)
    (families : JointGrowth.ServesStartsAt C mark order power near₀ jets W side back) :
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j / 4) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < R.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : FrameTrials C near order A), X.box ⊆ W.ordinary.larger ∩ near₀ →
          X.tests.SlowAfter (fun i => X.start i - 1) →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, far.Ready (A.test i).path (X.point i).re →
              ∀ step : ℝ, back ≤ step → X.LeadsBy start step i →
              X.start i + lead < (X.point i).re →
              ∃ r : RepresentativeAt (K.raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
                  (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
                (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
                    ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                      signedHeight (X.sign i) (X.point i) →
                  BandSeam K R (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam C K R M p (mark (A.test i).path.freeLog) r) := by
  classical
  have longer : R.backstep ≤ W.backstep := into.2.2.2.2.2.2.2.2.2.2.1
  intro n₁ b₁ R₁ ι A weight joins jet taylor shorter angular tuned explicit inner less powers near X fit slow
  obtain ⟨first, commonFirst, admits⟩ := families A weight (fun j => by linarith [joins j]) jet taylor
    (shorter.trans_le longer) angular explicit inner less powers X (fit.trans inter_subset_right) (fit.trans inter_subset_left)
  let κ₀ := {i // X.ServedWith first back i}
  obtain ⟨S₀, pathS₀, startS₀⟩ := admits κ₀ Subtype.val fun a => a.property
  -- the consecutive floor on the served paths is read from one threshold on the members
  have boundA (a : κ₀) (u : ℝ) (j : Fin m)
      (past : ((A.reindex (Subtype.val : κ₀ → ι)).test a).geometry.commonStart < u) :
      |((A.reindex (Subtype.val : κ₀ → ι)).test a).path.referenceBackground u j| ≤
        max A.commonBound S₀.actual.commonBound := by
    change (A.test a.val).geometry.commonStart < u at past
    rw [(A.test a.val).geometry_backstep] at past
    have h := reference_jet_le A a.val past j (a := 0) (Nat.zero_le _)
    change ‖((A.test a.val).path.referenceBackground u j : ℂ)‖ ≤ A.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have boundS (a : κ₀) (u : ℝ) (j : Fin m) (past : (S₀.actual.test a).geometry.commonStart < u) :
      |(S₀.actual.test a).path.referenceBackground u j| ≤ max A.commonBound S₀.actual.commonBound := by
    rw [(S₀.actual.test a).geometry_backstep] at past
    have h := reference_jet_le S₀.actual a past j (a := 0) (Nat.zero_le _)
    change ‖((S₀.actual.test a).path.referenceBackground u j : ℂ)‖ ≤ S₀.actual.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)
  obtain ⟨floorH, commonFloorH, floorS⟩ := LeftSlack.far_reads (A := A.reindex (Subtype.val : κ₀ → ι))
    (A' := S₀.actual) shape S₀.free_log boundA boundS (LeftSlack.consecutiveFloor m) LeftSlack.consecutiveFloor_rateGap
  obtain ⟨ray, commonRay, rayReady⟩ := CommonFar.exists_readyRay A (far := floorH) commonFloorH
  -- the members whose ray is ready at their start, past their cut
  let κ := {a : κ₀ // (A.test a.val).workingAnchor - R₁.backstep < X.start a.val ∧
    ray.Ready (A.test a.val).path (X.start a.val)}
  let S := S₀.reindex (Subtype.val : κ → κ₀)
  have pathS (a : κ) : (S.actual.test a).path.start ≤ (A.test a.val.val).path.start := pathS₀ a.val
  have floor : FloorAfterStarts S.actual := fun a v past => by
    have started : X.start a.val.val ≤ (S₀.actual.test a.val).geometry.commonStart := S₀.started a.val
    change (S₀.actual.test a.val).geometry.commonStart < v at past
    refine floorS a.val v ?_ past (rayReady a.val.val _ a.property.1 a.property.2 v (started.trans past.le))
    change (A.test a.val.val).geometry.commonStart < v
    rw [(A.test a.val.val).geometry_backstep]
    exact a.property.1.trans_le (started.trans past.le)
  let seed (a : κ) : PacketFlagEvaluation K (S.actual.test a) :=
    Seed.onFrame background logarithm (S.seed a) ((S.seed a).lift true C.firstBand)
  have hasControls : ∃ c : FamilyControls m, S.actual.WithinControls c :=
    Hilbert16.Blueprint.ControlledPacketTests.exists_controls S.angular
      (S.slowForward (slow.reindex fun a : κ => a.val.val) fun _ => sub_le_self _ zero_le_one)
      (S.explicitAll (fun a => explicit a.val.val) pathS) floor S.buffers S.taylor
  obtain ⟨controls, within⟩ := hasControls
  obtain ⟨M, p, M0, p0, final⟩ := reads controls
  refine ⟨⟨first.comparisons ++ ray.comparisons⟩, M, p, commonFirst.append commonRay, M0, p0,
    fun weight ε hε => ?_⟩
  obtain ⟨late, commonLate, read⟩ := final S.actual seed within S.taylor (S.chartCarries (fun a => (explicit a.val.val).rulesTo)
    fun a l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ (explicit a.val.val).rulesTo.tuned.follows l)
    (fun a => (S.lifts a).trans (congrArg mark (S.free_log a)).symm) weight ε hε
  choose absorb commonAbsorb absorbs using fun j : Fin m =>
    retainedBuffer_absorbs_exp_numerical S.actual j j le_rfl weight p0 (div_pos hε M0)
  obtain ⟨small, commonSmall, use⟩ := exists_commonFar_finite S.actual absorb commonAbsorb
  refine ⟨⟨first.comparisons ++ (late.comparisons ++ small.comparisons)⟩, fun e he => ?_,
    fun i ready step le leads before => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact commonFirst e h
    · rcases List.mem_append.mp h with h | h
      · exact commonLate e h
      · exact commonSmall e h
  have leadsFirst : X.LeadsBy first step i := leads.weaken fun e he => List.mem_append_left _ he
  have here : X.ServedWith first back i :=
    FrameTrials.ServedWith.of_leads (fun e he => ready e (List.mem_append_left _ he)) le leadsFirst
  have cutStart : (A.test i).workingAnchor - R₁.backstep < X.start i :=
    leads.1.trans_le (sub_le_self _ (back0.trans le))
  let a : κ := ⟨⟨i, here⟩, cutStart, fun e he => leads.2.2.1 e (List.mem_append_right _ he)⟩
  have target := S.target_of_ready commonLate a fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have tiny := (S.target_of_ready commonSmall a fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_right _ he))).2.2
  have clear := S.clearPoint a
  have startEq : (S.actual.test a).geometry.commonStart = X.start i := startS₀ step le a.val leadsFirst
  have leadOk : (S.actual.test a).workingAnchor - W.backstep + lead < (X.point i).re := by
    rw [← (S.actual.test a).geometry_backstep, startEq]
    exact before
  obtain ⟨r, good, seam⟩ := read a (X.sign i) (X.band i) (X.point i) clear leadOk target
  have place : (S.actual.test a).input (X.point i) = X.input i := S.input_point a
  have lifts : (S.seed a).lift = mark (A.test i).path.freeLog := S.lifts a
  have usable : X.point i ∈ ((S.actual.test a).geometry.room (X.sign i) (X.band i)).domain := (S.usable a).1
  have logs : (fun l => (S.actual.test a).path.referenceLog (F.freeNode l) (X.point i).re) =
      fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re := funext fun l => S.logarithm_eq a _
  have own : (S.actual.test a).path.referenceLog (X.band i) (X.point i).re =
      (A.test i).path.referenceLog (X.band i) (X.point i).re := S.logarithm_eq a _
  -- the owning scale pays every power of the reference scale
  have error : M * Real.exp (-p * (((S.actual.test a).geometry.determination (X.sign i) (X.band i)).scale (X.band i)
      (X.point i)).re) ≤ ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re) := by
    have h := absorbs (X.band i) a (X.sign i) (X.band i) (X.point i) le_rfl usable (use _ _ _ tiny)
    rw [own, le_div_iff₀ M0] at h
    rw [neg_mul weight, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    calc
      _ = Real.exp (weight * (A.test i).path.referenceLog (X.band i) (X.point i).re) *
          Real.exp (-p * (((S.actual.test a).geometry.determination (X.sign i) (X.band i)).scale (X.band i)
            (X.point i)).re) * M := by ring
      _ ≤ ε := h
  -- the own scale is the exponential of the own logarithm of the chart
  have ownSeam : BandSeam K R (M * Real.exp (-p * (((S.actual.test a).geometry.determination (X.sign i) (X.band i)).scale
      (X.band i) (X.point i)).re)) (seed a).lift r → OwnSeam C K R M p (seed a).lift r := by
    intro h f
    obtain ⟨V, r₁, openV, hz, tag, value⟩ := ((S.seed a).logarithm (X.sign i) (X.band i) (X.band i)).locally_represented
      (X.point i) usable
    obtain ⟨dom, jets⟩ := value (X.point i) ⟨hz, usable⟩
    have same : f.value = ((S.actual.test a).geometry.determination (X.sign i) (X.band i)).logarithm (X.band i) (X.point i) := by
      have h := (jets []).symm.trans ((S.seed a).logarithm_identity (X.sign i) (X.band i) (X.band i) (X.point i) usable)
      refine Eq.trans ?_ h
      exact (C.logarithm (X.sign i) (X.band i) (X.band i)).overlap f.representative r₁ (f.same_lift.trans
        (tag.trans ((S.seed a).logarithm_lift (X.sign i) (X.band i) (X.band i))).symm) ⟨f.contains, dom⟩
    have scale : Complex.exp f.value =
        ((S.actual.test a).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i) := by rw [same]; rfl
    rw [scale]
    refine ⟨?_, h⟩
    have L := (S.actual.test a).geometry.reference_positive (X.sign i) (X.band i) (X.band i) (X.point i).re usable.1
    refine le_trans ?_ ((S.actual.test a).geometry.retained_buffer (X.sign i) (X.band i) (X.band i) (X.point i) le_rfl usable)
    exact div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  -- move the read to the reference member
  have moved : ∀ (t : Bool → Fin m → Tag) (Y : ComplexSpace (n + k)), t = mark (A.test i).path.freeLog → Y = X.input i →
      ∀ r : RepresentativeAt (K.raw (X.sign i) ⟨(X.band i).castSucc, 0⟩) (t (X.sign i) (X.band i)) Y,
        BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r →
        (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
            ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
              signedHeight (X.sign i) (X.point i) →
          BandSeam K R (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re)) t r ∧
            OwnSeam C K R M p t r) →
        ∃ r : RepresentativeAt (K.raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
            (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
          BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
          (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
              ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                signedHeight (X.sign i) (X.point i) →
            BandSeam K R (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
              (mark (A.test i).path.freeLog) r ∧ OwnSeam C K R M p (mark (A.test i).path.freeLog) r) := by
    rintro _ _ rfl rfl r h₁ h₂
    exact ⟨r, h₁, h₂⟩
  have good' : BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r := by
    rw [← logs]
    exact good
  exact moved (seed a).lift _ lifts place r good' fun high =>
    ⟨BandSeam.weaken (seam (S.above a _ high)) error, ownSeam (seam (S.above a _ high))⟩


/-- One scalar is read at the points of all trials which the chart serves at one working request of its law, at some
side weight and lead of the service. Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–122,197–205,494–605,795–855`. -/
theorem JointGrowth.ServesStartsWith.bandRead_at {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {jets : ℕ} {K : PacketCore Tag F n b}
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm) {R W : PacketRequest m n k b}
    (into : R.Refines W) {lead : ℝ} (reads : AngularBandReadsLed K C power mark R W lead) (shape : LeftSlack.BlockShape F)
    (serve : JointGrowth.ServesStartsWith C mark order power near₀ jets W) :
    ∃ side back : ℝ, 0 ≤ back ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j / 4) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < R.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : FrameTrials C near order A), X.box ⊆ W.ordinary.larger ∩ near₀ →
          X.tests.SlowAfter (fun i => X.start i - 1) →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, far.Ready (A.test i).path (X.point i).re →
              ∀ step : ℝ, back ≤ step → X.LeadsBy start step i →
              X.start i + lead < (X.point i).re →
              ∃ r : RepresentativeAt (K.raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
                  (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
                (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
                    ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                      signedHeight (X.sign i) (X.point i) →
                  BandSeam K R (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam C K R M p (mark (A.test i).path.freeLog) r) := by
  obtain ⟨side, back, back0, families⟩ := serve
  exact ⟨side, back, back0, JointGrowth.ServesStartsAt.bandReadAt background logarithm into reads shape back0 families⟩

/-- A working request with its angles replaced agrees with it before the ceiling. -/
theorem sameBeforeCeiling_withAngles (W : PacketRequest m n k b) (c : Fin m → ℝ) (c0 : ∀ j, 0 < c j) :
    ({ W with maximumJoinEpsilon := c, maximumJoinEpsilon_positive := c0 } : PacketRequest m n k b).SameBeforeCeiling W :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One scalar with the frame of a served chart is read at the points of all trials, with one law lead and one service
lead for every request of a class: the working requests of the class agree before the ceiling with one working request,
which the chart serves at its angles of the ceiling with one lead for the whole class.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,95–122,197–205,494–605,795–855`. -/
theorem ServesFrame.bandRead {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (serve : ServesFrame C mark order power) {K : PacketCore Tag F n b}
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm) (leads : ChartReadLeads K C power mark)
    (shape : LeftSlack.BlockShape F) (R₀ : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm R₀) (T : ℕ) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ R : PacketRequest m n k b, KeepsLabels R₀ R → R.OrdersBelow T →
    ∃ lead back : ℝ, 0 ≤ lead ∧ 0 ≤ back ∧
      ∀ R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
        (∀ j, R'.maximumJoinEpsilon j ≤ ceiling j) → GapTransitionsAtJoins R' →
    ∃ (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (room : Set (ComplexSpace n)),
      (∀ j, 0 < join j ∧ (j ∈ R'.retainedJoins → R'.maximumJoinEpsilon j ≤ 16 * join j)) ∧ IsOpen room ∧ complexify b ∈ room ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ join j) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < R'.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : FrameTrials C near order A), X.box ⊆ room →
          X.tests.SlowAfter (fun i => X.start i - 1) →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, far.Ready (A.test i).path (X.point i).re →
              ∀ step : ℝ, back ≤ step → X.LeadsBy start step i →
              X.start i + lead < (X.point i).re →
              ∃ r : RepresentativeAt (K.raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
                  (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                BandRead K R' M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
                (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
                    ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                      signedHeight (X.sign i) (X.point i) →
                  BandSeam K R' (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam C K R' M p (mark (A.test i).path.freeLog) r) := by
  classical
  obtain ⟨bound, lawCeiling, lawPositive, answer⟩ := leads R₀ germ T
  let c : Fin m → ℝ := fun j => min (lawCeiling j) (serve.ceiling bound j)
  have c0 : ∀ j, 0 < c j := fun j => lt_min (lawPositive j) (serve.ceiling_positive bound j)
  refine ⟨c, c0, fun R keeps below => ?_⟩
  obtain ⟨W₀, lead, jet₀, taylor₀, lead0, reads⟩ := answer R keeps below
  -- the chart serves the class of the working requests at the angles of the ceiling with one lead
  obtain ⟨back, back0, serveAt⟩ := serve.at bound { W₀ with maximumJoinEpsilon := c, maximumJoinEpsilon_positive := c0 }
    jet₀ taylor₀ fun j => min_le_right _ _
  refine ⟨lead, back, lead0, back0, fun R' same small gaps => ?_⟩
  obtain ⟨W, class₀, working, into, held, read⟩ := reads R' same (fun j _ => (small j).trans (min_le_left _ _)) gaps
  obtain ⟨near₀, side, jets, opened, inside, families⟩ :=
    serveAt W ((sameBeforeCeiling_withAngles W₀ c c0).trans class₀) fun j => (held j).trans (small j)
  exact ⟨side, fun j => W.maximumJoinEpsilon j / 4, jets, W.ordinary.larger ∩ near₀,
    fun j => ⟨div_pos (W.maximumJoinEpsilon_positive j) four_pos, fun h => by
      linarith [working.2.2.2 j h]⟩, W.ordinary.larger_open.inter opened,
    ⟨W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ), inside⟩,
    JointGrowth.ServesStartsAt.bandReadAt background logarithm into read shape back0 families⟩

/-- One scalar with an angular law of one room over the chart, which serves every request in one neighbourhood with the
starts of the trials and one lead per class, is read in one room at the points of all trials for every request which
keeps the labels of a base request, with one law lead and one service lead for every request of a class; the ceiling
of the angles is fixed before the orders, below a floor of the ceilings of the service, the room after the bound of the
orders, and the number of jets before the angles.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:34–77,95–122,197–205,223–231,494–605,795–855`. -/
theorem JointGrowth.ServesStartsLed.roomBandRead {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {K : PacketCore Tag F n b}
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (leads : RoomReadLeads K C power mark) (shape : LeftSlack.BlockShape F) (R₀ : PacketRequest m n k b)
    (germ₀ : OrdinaryRequirementsAtGerm R₀) {floor : Fin m → ℝ} (floor0 : ∀ j, 0 < floor j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m n k b, Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed C mark order power near₀ jets Wf) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ,
      ∃ (room : Set (ComplexSpace n)) (jets : ℕ), IsOpen room ∧ complexify b ∈ room ∧
      ∀ R : PacketRequest m n k b, KeepsLabels R₀ R → R.OrdersBelow T →
      ∃ lead back : ℝ, 0 ≤ lead ∧ 0 ≤ back ∧
      ∀ R' : PacketRequest m n k b, R.SameBeforeCeiling R' → (∀ j, R'.maximumJoinEpsilon j ≤ ceiling j) →
      GapTransitionsAtJoins R' →
      ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ R'.retainedJoins → R'.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ join j) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < R'.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : FrameTrials C near order A), X.box ⊆ room ∩ near₀ →
          X.tests.SlowAfter (fun i => X.start i - 1) →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, far.Ready (A.test i).path (X.point i).re →
              ∀ step : ℝ, back ≤ step → X.LeadsBy start step i →
              X.start i + lead < (X.point i).re →
              ∃ r : RepresentativeAt (K.raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
                  (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                BandRead K R' M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
                (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
                    ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                      signedHeight (X.sign i) (X.point i) →
                  BandSeam K R' (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam C K R' M p (mark (A.test i).path.freeLog) r) := by
  classical
  obtain ⟨lawCeiling, lawPositive, answerT⟩ := leads R₀ germ₀
  let c : Fin m → ℝ := fun j => min (lawCeiling j) (floor j)
  have c0 : ∀ j, 0 < c j := fun j => lt_min (lawPositive j) (floor0 j)
  refine ⟨c, c0, fun T => ?_⟩
  obtain ⟨room, roomOpen, roomIn, bound, answer⟩ := answerT T
  obtain ⟨jetsF, servesF⟩ := floorServes bound
  refine ⟨room, jetsF, roomOpen, roomIn, fun R keeps orders => ?_⟩
  obtain ⟨W₀, lead, jet₀, taylor₀, lead0, reads⟩ := answer R keeps orders
  -- the chart serves the class of the working requests at the angles of the ceiling with one lead
  obtain ⟨back, back0, serveAt⟩ := servesF
    { W₀ with maximumJoinEpsilon := c, maximumJoinEpsilon_positive := c0 } jet₀ taylor₀ fun j => min_le_right _ _
  refine ⟨lead, back, lead0, back0, fun R' same small gaps => ?_⟩
  obtain ⟨Wl, kept, class₀, working, into, held, read⟩ :=
    reads R' same (fun j _ => (small j).trans (min_le_left _ _)) gaps
  obtain ⟨side, families⟩ := serveAt Wl ((sameBeforeCeiling_withAngles W₀ c c0).trans class₀)
    fun j => (held j).trans (small j)
  refine ⟨side, fun j => Wl.maximumJoinEpsilon j / 4,
    fun j => ⟨div_pos (Wl.maximumJoinEpsilon_positive j) four_pos, fun h => by
      linarith [working.2.2.2 j h]⟩, ?_⟩
  intro n₁ b₁ R₁ ι A weight joins jet taylor shorter angular tuned explicit inner less powers near X fit
  exact JointGrowth.ServesStartsAt.bandReadAt background logarithm into read shape back0 families A weight joins jet
    taylor shorter angular tuned explicit inner less powers X fun x hx => ⟨kept (fit hx).1, (fit hx).2⟩

/-- Finitely many scalars read together at the points of all trials with boxes in `room`, after the side weight,
the join ceilings and the orders of the family. The first band carries the real lift at the far point of every trial
which leads its start by a step; the scalars are read at those trials which start more than the given lead, fixed before
the family, before their points, past the cuts of their members, where a threshold fixed with the trials is ready at their
starts and the real inputs lie in the real room from a step before them, the trials being
slow from that step on. Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–122,494–605,795–855`. -/
def JointBandReadsIn (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (K : Fin s → PacketCore Tag F n b) (R : PacketRequest m n k b) (side back : ℝ) (join : Fin m → ℝ) (jets : ℕ)
    (room : Set (ComplexSpace n)) (lead : ℝ) : Prop :=
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ join j) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < R.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : FrameTrials C near order A), X.box ⊆ room →
          X.tests.SlowAfter (fun i => X.start i - 1) →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, far.Ready (A.test i).path (X.point i).re →
              ∀ step : ℝ, back ≤ step → X.LeadsBy start step i →
              (∀ sign, mark (A.test i).path.freeLog sign C.firstBand =
                C.realLift (freePathInput (A.test i).path (X.tests.reference i) (X.point i).re)) ∧
              (X.start i + lead < (X.point i).re →
                ∀ e,
                ∃ r : RepresentativeAt ((K e).raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
                    (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                  BandRead (K e) R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
                  (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
                      ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                        signedHeight (X.sign i) (X.point i) →
                    BandSeam (K e) R (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
                      (mark (A.test i).path.freeLog) r ∧ OwnSeam C (K e) R M p (mark (A.test i).path.freeLog) r))

/-- The request at which the first band of the chart is read for a request of finitely many scalars: its joins and
backstep. -/
def jointReadRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { (ExactZeroCharts.packet_request_nonempty m n k b).some with
    maximumJoinEpsilon := R.maximumJoinEpsilon
    maximumJoinEpsilon_positive := R.maximumJoinEpsilon_positive
    backstep := R.backstep
    backstep_positive := R.backstep_positive }

/-- Finitely many scalars, each read in its own room at the points of all trials, are read together in the meet of
the rooms with the room of the first band: the thresholds of the starts are joined and the leads added.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–122,494–605,795–855`. -/
theorem JointGrowth.ServesRequestAt.bandReads_at {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (K : Fin s → PacketCore Tag F n b) (R : PacketRequest m n k b) {near₀ : Set (ComplexSpace n)}
    {jets₀ : ℕ} {side₀ lead₀ : ℝ} (lead₀0 : 0 ≤ lead₀)
    (families₀ : JointGrowth.ServesRequestAt C mark order power near₀ jets₀ (jointReadRequest R) side₀ lead₀)
    {room : Fin s → Set (ComplexSpace n)} (jets : Fin s → ℕ) (lead : Fin s → ℝ) (lead0 : ∀ e, 0 ≤ lead e)
    (back : Fin s → ℝ) (back0 : ∀ e, 0 ≤ back e)
    (single : ∀ e, ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ R.retainedJoins → R.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ join j) → jets e ≤ R₁.jetOrder →
        jets e ≤ R₁.taylorOrder → R₁.backstep < R.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : FrameTrials C near order A), X.box ⊆ room e →
          X.tests.SlowAfter (fun i => X.start i - 1) →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, far.Ready (A.test i).path (X.point i).re →
              ∀ step : ℝ, back e ≤ step → X.LeadsBy start step i →
              X.start i + lead e < (X.point i).re →
              ∃ r : RepresentativeAt ((K e).raw (X.sign i) ⟨(X.band i).castSucc, 0⟩)
                  (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                BandRead (K e) R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) (X.point i).re) r ∧
                (((A.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re -
                    ((A.test i).geometry.room (X.sign i) (X.band i)).collarWidth (X.point i).re <
                      signedHeight (X.sign i) (X.point i) →
                  BandSeam (K e) R (ε * Real.exp (-weight * (A.test i).path.referenceLog (X.band i) (X.point i).re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam C (K e) R M p (mark (A.test i).path.freeLog) r)) :
    ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ R.retainedJoins → R.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      JointBandReadsIn C mark order power K R side (∑ e, back e + lead₀) join (jets₀ + ∑ e, jets e)
        (((jointReadRequest R).ordinary.larger ∩ near₀) ∩ ⋂ e, room e) (∑ e, lead e) := by
  classical
  choose side join positive reads using single
  let all : Finset (Fin s) := Finset.univ
  have sumLe {f : Fin s → ℝ} (nonneg : ∀ e, 0 ≤ f e) (e : Fin s) : f e ≤ ∑ e, f e :=
    Finset.single_le_sum (fun e _ => nonneg e) (Finset.mem_univ e)
  -- a positive number below finitely many positive ones
  have low (x₀ : ℝ) (f : Fin s → ℝ) (h₀ : 0 < x₀) (h : ∀ e, 0 < f e) : ∃ x : ℝ, 0 < x ∧ x ≤ x₀ ∧ ∀ e, x ≤ f e := by
    have small : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ x₀ ∧ ∀ e, x ≤ f e :=
      nhdsWithin_le_nhds ((eventually_le_nhds h₀).and (eventually_all.mpr fun e => eventually_le_nhds (h e)))
    obtain ⟨x, hx, here⟩ := (small.and self_mem_nhdsWithin).exists
    exact ⟨x, here, hx⟩
  let J (j : Fin m) : ℝ := all.fold min (R.maximumJoinEpsilon j / 4) fun e => join e j
  have J0 (j : Fin m) : 0 < J j ∧ (j ∈ R.retainedJoins → R.maximumJoinEpsilon j ≤ 16 * J j) := by
    refine ⟨(Finset.lt_fold_min _).mpr ⟨div_pos (R.maximumJoinEpsilon_positive j) four_pos, fun e _ => (positive e j).1⟩,
      fun h => ?_⟩
    have least : R.maximumJoinEpsilon j / 16 ≤ J j :=
      (Finset.le_fold_min _).mpr ⟨by linarith [R.maximumJoinEpsilon_positive j], fun e _ => by linarith [(positive e j).2 h]⟩
    linarith
  have Jle₀ (j : Fin m) : J j ≤ R.maximumJoinEpsilon j / 4 := (Finset.fold_min_le _).mpr (Or.inl le_rfl)
  have Jle (j : Fin m) (e : Fin s) : J j ≤ join e j := (Finset.fold_min_le _).mpr (Or.inr ⟨e, Finset.mem_univ e, le_rfl⟩)
  refine ⟨|side₀| + ∑ e, |side e|, J, J0, ?_⟩
  intro n₁ b₁ R₁ ι A weight joins jet taylor shorter angular tuned explicit inner less powers near X fit slow
  have jetsLe (e : Fin s) : jets e ≤ jets₀ + ∑ e, jets e :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (Nat.le_add_left _ _)
  have sums : 0 ≤ ∑ e, |side e| := Finset.sum_nonneg fun e _ => abs_nonneg _
  have sideLe (e : Fin s) : side e ≤ |side₀| + ∑ e, |side e| :=
    (le_abs_self _).trans ((sumLe (f := fun e => |side e|) (fun e => abs_nonneg _) e).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨far₀, common₀, admits₀⟩ := families₀ A ((le_abs_self _).trans ((le_add_of_nonneg_right sums).trans weight))
    (fun j => by change _ ≤ R.maximumJoinEpsilon j; linarith [(joins j).trans (Jle₀ j)]) ((Nat.le_add_right _ _).trans jet) ((Nat.le_add_right _ _).trans taylor)
    shorter angular explicit inner less powers X (fit.trans (inter_subset_left.trans inter_subset_right))
    (fit.trans (inter_subset_left.trans inter_subset_left))
  choose start M p commonStart M0 p0 final using fun e => reads e A ((sideLe e).trans weight)
    (fun j => (joins j).trans (Jle j e)) ((jetsLe e).trans jet) ((jetsLe e).trans taylor) shorter angular tuned explicit inner less
    powers X (fit.trans (inter_subset_right.trans (iInter_subset _ e))) slow
  obtain ⟨first, commonFirst, useStart⟩ := exists_commonFar_finite A start commonStart
  have boundPositive : 0 < 1 + ∑ e, M e := by
    have := Finset.sum_nonneg fun e (_ : e ∈ (Finset.univ : Finset (Fin s))) => (M0 e).le
    linarith
  have Mle (e : Fin s) : M e ≤ 1 + ∑ e, M e :=
    (sumLe (fun e => (M0 e).le) e).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨c, c0, _, slower⟩ := low 1 p one_pos p0
  refine ⟨⟨far₀.comparisons ++ first.comparisons⟩, 1 + ∑ e, M e, c,
    common₀.append commonFirst, boundPositive, c0, fun weight ε hε => ?_⟩
  choose far common read using fun e => final e weight ε hε
  obtain ⟨H, commonH, use⟩ := exists_commonFar_finite A (fun e : Option (Fin s) => e.elim far₀ far)
    (fun e => by cases e with
      | none => exact common₀
      | some e => exact common e)
  refine ⟨H, commonH, fun i ready step le leads => ⟨fun sign => ?_, fun before e => ?_⟩⟩
  · have backs : 0 ≤ ∑ e, back e := Finset.sum_nonneg fun e _ => back0 e
    obtain ⟨S⟩ := admits₀ Unit (fun _ => i) fun _ =>
      FrameTrials.ServedWith.of_leads (use none _ _ ready) (by linarith) (leads.weaken fun e he => List.mem_append_left _ he)
    exact S.firstBand_mark () sign
  · have leadLe : lead e ≤ ∑ e, lead e := sumLe lead0 e
    have le' : ∑ e, back e ≤ step := by linarith
    obtain ⟨r, good, seam⟩ := read e i (use (some e) _ _ ready) step ((sumLe back0 e).trans le')
      ((leads.weaken fun e he => List.mem_append_right _ he).mono (useStart e)) (by linarith)
    exact ⟨r, good.weaken (Mle e), fun high => ⟨(seam high).1, (seam high).2.weaken (M0 e).le (Mle e) (slower e)⟩⟩

/-- The joint read requests of all requests agree before the ceiling: they differ at most in the angles and the
backstep. -/
theorem jointReadRequest_sameBeforeCeiling (R R' : PacketRequest m n k b) (c : Fin m → ℝ) (c0 : ∀ j, 0 < c j) :
    ({ jointReadRequest R with maximumJoinEpsilon := c, maximumJoinEpsilon_positive := c0 } :
      PacketRequest m n k b).SameBeforeCeiling (jointReadRequest R') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Finitely many scalars with the frame of a served chart are read at the points of all trials, at the
determinations of the chart, with one lead and one service lead for every request of a class: the joint read requests
of the class are served with one lead at the angles of the ceiling.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,95–122,197–205,494–605,795–855`. -/
theorem ServesFrame.bandReads {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (serve : ServesFrame C mark order power) (K : Fin s → PacketCore Tag F n b)
    (background : ∀ e, (K e).background = C.background) (logarithm : ∀ e, (K e).logarithm = C.logarithm)
    (leads : ∀ e, ChartReadLeads (K e) C power mark) (shape : LeftSlack.BlockShape F) (R₀ : PacketRequest m n k b)
    (germ : OrdinaryRequirementsAtGerm R₀) (T : ℕ) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ R : PacketRequest m n k b, KeepsLabels R₀ R → R.OrdersBelow T →
    ∃ lead back : ℝ, 0 ≤ lead ∧ 0 ≤ back ∧
      ∀ R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
        (∀ j, R'.maximumJoinEpsilon j ≤ ceiling j) → GapTransitionsAtJoins R' →
    ∃ (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (room : Set (ComplexSpace n)),
      (∀ j, 0 < join j ∧ (j ∈ R'.retainedJoins → R'.maximumJoinEpsilon j ≤ 16 * join j)) ∧ IsOpen room ∧ complexify b ∈ room ∧
      JointBandReadsIn C mark order power K R' side back join jets room lead := by
  classical
  let W₀ := (ExactZeroCharts.packet_request_nonempty m n k b).some
  let T₀ := max W₀.jetOrder W₀.taylorOrder
  choose c c0 single using fun e => serve.bandRead (background e) (logarithm e) (leads e) shape R₀ germ T
  let cf : Option (Fin s) → Fin m → ℝ := fun o j => o.elim (serve.ceiling T₀ j) fun e => c e j
  have cf0 (o : Option (Fin s)) (j : Fin m) : 0 < cf o j := by
    cases o with
    | none => exact serve.ceiling_positive T₀ j
    | some e => exact c0 e j
  let ceil : Fin m → ℝ := fun j => Finset.univ.inf' Finset.univ_nonempty fun o => cf o j
  have ceil0 : ∀ j, 0 < ceil j := fun j => (Finset.lt_inf'_iff _).mpr fun o _ => cf0 o j
  have ceilLe (o : Option (Fin s)) (j : Fin m) : ceil j ≤ cf o j := Finset.inf'_le _ (Finset.mem_univ o)
  refine ⟨ceil, ceil0, fun R keeps below => ?_⟩
  choose lead back lead0 back0 reads using fun e => single e R keeps below
  -- the joint read requests of the class are served at the angles of the ceiling with one lead
  obtain ⟨back₀, back₀0, serveAt⟩ := serve.at T₀
    { jointReadRequest R with maximumJoinEpsilon := ceil, maximumJoinEpsilon_positive := ceil0 }
    (le_max_left _ _) (le_max_right _ _) (ceilLe none)
  refine ⟨∑ e, lead e, ∑ e, back e + back₀, Finset.sum_nonneg fun e _ => lead0 e,
    add_nonneg (Finset.sum_nonneg fun e _ => back0 e) back₀0, fun R' same small gaps => ?_⟩
  have smallAt (o : Option (Fin s)) (j : Fin m) : R'.maximumJoinEpsilon j ≤ cf o j := (small j).trans (ceilLe o j)
  obtain ⟨near₀, side₀, jets₀, opened₀, inside₀, families₀⟩ :=
    serveAt (jointReadRequest R') (jointReadRequest_sameBeforeCeiling R R' ceil ceil0) small
  have starts₀ : JointGrowth.ServesStartsAt C mark order power near₀ jets₀ (jointReadRequest R') side₀ back₀ := families₀
  choose side join jets room positive opened inside readsE using fun e => reads e R' same (smallAt (some e)) gaps
  obtain ⟨side', join', positive', reading⟩ := JointGrowth.ServesRequestAt.bandReads_at K R' back₀0
    starts₀.requestAt (room := room) jets lead lead0 back back0 fun e => ⟨side e, join e, positive e, readsE e⟩
  exact ⟨side', join', jets₀ + ∑ e, jets e, ((jointReadRequest R').ordinary.larger ∩ near₀) ∩ ⋂ e, room e,
    positive',
    ((jointReadRequest R').ordinary.larger_open.inter opened₀).inter (isOpen_iInter_of_finite opened),
    ⟨⟨(jointReadRequest R').ordinary.closure_inside (subset_closure (jointReadRequest R').ordinary.contains_germ),
      inside₀⟩, mem_iInter.mpr inside⟩, reading⟩

/-- Finitely many scalars with angular laws of one room over the chart, which serves every request in one
neighbourhood with the starts of the trials and one lead per class, are read together in one room at the points of all
trials, for every request which keeps the labels of a base request, with one lead and one service lead for every request
of a class; the ceiling of the angles is fixed before the orders, below a floor of the ceilings of the service, and the
room after the bound of the orders.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,95–122,197–205,223–231,494–605,795–855`. -/
theorem JointGrowth.ServesStartsLed.roomBandReads {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed C mark order power near₀))
    (opened₀ : IsOpen near₀) (inside₀ : complexify b ∈ near₀) (K : Fin s → PacketCore Tag F n b)
    (background : ∀ e, (K e).background = C.background) (logarithm : ∀ e, (K e).logarithm = C.logarithm)
    (leads : ∀ e, RoomReadLeads (K e) C power mark) (shape : LeftSlack.BlockShape F) (R₀ : PacketRequest m n k b)
    (germ₀ : OrdinaryRequirementsAtGerm R₀) {floor : Fin m → ℝ} (floor0 : ∀ j, 0 < floor j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m n k b, Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed C mark order power near₀ jets Wf) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ,
      ∃ (room : Set (ComplexSpace n)) (jets : ℕ), IsOpen room ∧ complexify b ∈ room ∧
      ∀ R : PacketRequest m n k b, KeepsLabels R₀ R → R.OrdersBelow T →
      ∃ lead back : ℝ, 0 ≤ lead ∧ 0 ≤ back ∧
      ∀ R' : PacketRequest m n k b, R.SameBeforeCeiling R' → (∀ j, R'.maximumJoinEpsilon j ≤ ceiling j) →
      GapTransitionsAtJoins R' →
      ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ R'.retainedJoins → R'.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      JointBandReadsIn C mark order power K R' side back join jets room lead := by
  classical
  choose c c0 eachT using fun e =>
    JointGrowth.ServesStartsLed.roomBandRead (background e) (logarithm e) (leads e) shape R₀ germ₀ floor0 floorServes
  let W₀ := (ExactZeroCharts.packet_request_nonempty m n k b).some
  let T₀ := max W₀.jetOrder W₀.taylorOrder
  let cf : Option (Fin s) → Fin m → ℝ := fun o j => o.elim (serves.ceiling T₀ j) fun e => c e j
  have cf0 (o : Option (Fin s)) (j : Fin m) : 0 < cf o j := by
    cases o with
    | none => exact serves.ceiling_positive T₀ j
    | some e => exact c0 e j
  let ceil : Fin m → ℝ := fun j => Finset.univ.inf' Finset.univ_nonempty fun o => cf o j
  have ceil0 : ∀ j, 0 < ceil j := fun j => (Finset.lt_inf'_iff _).mpr fun o _ => cf0 o j
  have ceilLe (o : Option (Fin s)) (j : Fin m) : ceil j ≤ cf o j := Finset.inf'_le _ (Finset.mem_univ o)
  refine ⟨ceil, ceil0, fun T => ?_⟩
  choose room jetsE opened inside each using fun e => eachT e T
  refine ⟨(W₀.ordinary.larger ∩ near₀) ∩ ⋂ e, (room e ∩ near₀), serves.jets T₀ + ∑ e, jetsE e,
    (W₀.ordinary.larger_open.inter opened₀).inter (isOpen_iInter_of_finite fun e => (opened e).inter opened₀),
    ⟨⟨W₀.ordinary.closure_inside (subset_closure W₀.ordinary.contains_germ), inside₀⟩,
      mem_iInter.mpr fun e => ⟨inside e, inside₀⟩⟩, fun R keeps orders => ?_⟩
  choose lead back lead0 back0 reads using fun e => each e R keeps orders
  -- the joint read requests of the class are served at the angles of the ceiling with one lead
  obtain ⟨back₀, back₀0, serveAt⟩ := serves.at T₀
    { jointReadRequest R with maximumJoinEpsilon := ceil, maximumJoinEpsilon_positive := ceil0 }
    (le_max_left _ _) (le_max_right _ _) (ceilLe none)
  refine ⟨∑ e, lead e, ∑ e, back e + back₀, Finset.sum_nonneg fun e _ => lead0 e,
    add_nonneg (Finset.sum_nonneg fun e _ => back0 e) back₀0, fun R' same small gaps => ?_⟩
  have smallAt (o : Option (Fin s)) (j : Fin m) : R'.maximumJoinEpsilon j ≤ cf o j := (small j).trans (ceilLe o j)
  obtain ⟨side₀, families₀⟩ := serveAt (jointReadRequest R') (jointReadRequest_sameBeforeCeiling R R' ceil ceil0) small
  exact JointGrowth.ServesRequestAt.bandReads_at K R' back₀0 families₀.requestAt
    (room := fun e => room e ∩ near₀) jetsE lead lead0 back back0 fun e => reads e R' same (smallAt (some e)) gaps

#print axioms exists_commonFar_finite
#print axioms JointGrowth.ServesStartsAt.bandReadAt
#print axioms JointGrowth.ServesStartsWith.bandRead_at
#print axioms sameBeforeCeiling_withAngles
#print axioms ServesFrame.bandRead
#print axioms JointGrowth.ServesStartsLed.roomBandRead
#print axioms JointGrowth.ServesRequestAt.bandReads_at
#print axioms jointReadRequest_sameBeforeCeiling
#print axioms ServesFrame.bandReads
#print axioms JointGrowth.ServesStartsLed.roomBandReads

end Hilbert16.CleanRoom
