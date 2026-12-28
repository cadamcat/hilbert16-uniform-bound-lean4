import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RetainedBufferWeights
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The band seams of prepared bounded angular replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The selected reply gives its estimates after the actual bounded
family and its finite window controls have been supplied.
Source: `03-separation.tex:91–105`; `04-calculus.tex:46–77,95–109,494–605`. -/
def AngularAdmittedWindowReadsLed (K C : PacketCore Tag F n b) (power : ℝ)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (R W : PacketRequest m n k b) (lead : ℝ) : Prop :=
  ∀ {ι : Type} (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation K (A.test i)) {hard : FamilyControls m},
    A.WithinWindowControls hard → Nonempty (OrdinaryTaylorControl A W.taylorOrder) → ChartCarries C power A →
    (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
    (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
      ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i sign (j : Fin m) z, ClearPoint (A.test i) sign j z →
          (A.test i).workingAnchor - W.backstep + lead < z.re → ForwardTarget A far i z →
          ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
            BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
            (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
              BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                (seed i).lift r)

/-- An earlier chart family gives a window read on its literal working
tests. The physical lead is measured from the reference cut. -/
def AngularPreparedWindowReadsLed (K C : PacketCore Tag F n b) (power : ℝ)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (R W : PacketRequest m n k b)
    (reserve : ℝ) (reserve0 : 0 ≤ reserve) (lead : ℝ) : Prop :=
  let reference := W.familyAdmission reserve reserve0
  let fit := W.refines_familyAdmission reserve0
  ∀ {ι : Type} (B : ControlledPacketTests F b reference ι) (A : ControlledPacketTests F b W ι)
    (seed : ∀ i, PacketFlagEvaluation K (A.test i)) {hard : FamilyControls m},
    (∀ i, A.test i = (B.test i).weaken fit) →
    B.InAngularRooms → ChartCarries C power B → A.WithinWindowControls hard →
    (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
    (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
      ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i sign (j : Fin m) z, ClearPoint (A.test i) sign j z →
          (A.test i).workingAnchor - reference.backstep + lead < z.re → ForwardTarget A far i z →
          ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
            BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
            (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
              BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                (seed i).lift r)

/-- The selected reference reserve fits in the physical lead reserved
for the equation before the window is served. -/
def AngularWindowReadWithReserve (K C : PacketCore Tag F n b) (power : ℝ)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (R W : PacketRequest m n k b) (lead : ℝ) : Prop :=
  ∃ (reserve : ℝ) (reserve0 : 0 ≤ reserve),
    reserve ≤ lead ∧ AngularPreparedWindowReadsLed K C power mark R W reserve reserve0 lead

/-- The reads with constants fixed before a family also give a read on
its actual selected reply. -/
theorem AngularWindowBandReadsLed.admitted {K : PacketCore Tag F n b} {power lead : ℝ}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {R W : PacketRequest m n k b}
    (read : AngularWindowBandReadsLed K C power mark R W lead) : AngularAdmittedWindowReadsLed K C power mark R W lead := by
  intro ι A seed hard within taylor carried marks _
  obtain ⟨M, p, M0, p0, estimate⟩ := read hard
  exact ⟨M, p, M0, p0, estimate A seed within taylor carried marks⟩

/-- The selected frame hands the same bounded family and consecutive
floor to the angular reply. The original band and chart seams are read
at the matched trial point.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,197–205,540–605,795–855`. -/
theorem JointGrowth.WindowServesStartsAt.bandReadAt_of_preparedWindowControls {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {jets : ℕ} {K : PacketCore Tag F n b}
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm) {R W : PacketRequest m n k b}
    (into : R.Refines W) {lead reserve : ℝ} {reserve0 : 0 ≤ reserve}
    (pad : reserve ≤ lead) (reads : AngularPreparedWindowReadsLed K C power mark R W reserve reserve0 lead)
    {side back : ℝ}
    (families : JointGrowth.WindowServesStartsAt C mark order power near₀ jets
      (W.familyAdmission reserve reserve0) side back)
    (back0 : 0 ≤ back) (shape : LeftSlack.BlockShape F) :
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j / 4) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < R.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : WindowFrameTrials C near order A), X.box ⊆ W.ordinary.larger ∩ near₀ →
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
  let reference := W.familyAdmission reserve reserve0
  have refines : W.Refines reference := W.refines_familyAdmission reserve0
  have longer : R.backstep ≤ reference.backstep :=
    into.2.2.2.2.2.2.2.2.2.2.1.trans (le_add_of_nonneg_right reserve0)
  intro n₁ b₁ R₁ ι A weight joins jet taylor shorter angular tuned explicit inner less powers near X fit
  have fitsAngles (j : Fin m) : 4 * R₁.maximumJoinEpsilon j ≤ reference.maximumJoinEpsilon j := by
    change 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j
    linarith only [joins j]
  obtain ⟨first, commonFirst, admits⟩ := families A weight fitsAngles jet taylor
    (shorter.trans_le longer) angular explicit inner less powers X (fit.trans inter_subset_right) (fit.trans inter_subset_left)
  let κ₀ := {i // X.ServedWith first back i}
  obtain ⟨S₀, pathS₀, startS₀⟩ := admits κ₀ Subtype.val fun a => a.property
  have boundA (a : κ₀) (u : ℝ) (j : Fin m) (past : (A.test a.val).geometry.commonStart < u) :
      |(A.test a.val).path.referenceBackground u j| ≤ max A.commonBound S₀.actual.commonBound := by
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
  let κ := {a : κ₀ // (A.test a.val).workingAnchor - R₁.backstep < X.start a.val ∧
    ray.Ready (A.test a.val).path (X.start a.val) ∧
    (S₀.actual.test a).workingAnchor - W.backstep < (X.point a.val).re}
  let earlier := S₀.reindex (Subtype.val : κ → κ₀)
  let S := earlier.atReadingCut (reserve0 := reserve0) refines (fun a => a.property.2.2)
  have pathS (a : κ) : (S.actual.test a).path.start ≤ (A.test a.val.val).path.start := pathS₀ a.val
  have floor : FloorAfterStarts S.actual := fun a v past => by
    have started : X.start a.val.val ≤ (S₀.actual.test a.val).geometry.commonStart := S₀.started a.val
    have before : (S₀.actual.test a.val).geometry.commonStart ≤ (S.actual.test a).geometry.commonStart :=
      (S₀.actual.test a.val).commonStart_le_weakenCut refines
    have late := before.trans_lt past
    refine floorS a.val v ?_ late (rayReady a.val.val _ a.property.1 a.property.2.1 v (started.trans late.le))
    change (A.test a.val.val).geometry.commonStart < v
    rw [(A.test a.val.val).geometry_backstep]
    exact a.property.1.trans_le (started.trans late.le)
  let seed (a : κ) : PacketFlagEvaluation K (S.actual.test a) :=
    Seed.onFrame background logarithm (S.seed a) ((S.seed a).lift true C.firstBand)
  let B := RateFamily.rateFamily S.actual
  obtain ⟨controls, within⟩ := ControlledPacketTests.exists_windowControls
    (A := B) (RateFamily.inAngularRooms S.angular)
    (S.explicitAll (fun a => explicit a.val.val) pathS) floor S.buffers S.taylor
  have carried := earlier.chartCarries (fun a => (explicit a.val.val).rulesTo) fun a l =>
    FreePath.monotoneOn_freeReferenceLog _ (explicit a.val.val).rulesTo.tuned.follows l
  have marks (a : κ) : (seed a).lift = mark (B.test a).path.freeLog :=
    (S.lifts a).trans (congrArg mark (S.free_log a)).symm
  obtain ⟨M, p, M0, p0, final⟩ := reads earlier.actual B seed (fun _ => rfl) earlier.angular carried within marks
    (fun e he => (rateGapThreshold_shape S.actual he).1)
  let start : RateThreshold m := ⟨first.comparisons ++ ray.comparisons⟩
  refine ⟨start, M, p, commonFirst.append commonRay, M0, p0, fun weight ε hε => ?_⟩
  obtain ⟨late, commonLate, read⟩ := final weight ε hε
  choose absorb commonAbsorb absorbs using fun j : Fin m =>
    retainedBuffer_absorbs_exp_numerical S.actual j j le_rfl weight p0 (div_pos hε M0)
  obtain ⟨small, commonSmall, use⟩ := exists_commonFar_finite S.actual absorb commonAbsorb
  let far : RateThreshold m := ⟨first.comparisons ++ (late.comparisons ++ small.comparisons)⟩
  refine ⟨far, commonFirst.append (commonLate.append commonSmall), fun i ready step le leads before => ?_⟩
  have leadsFirst : X.LeadsBy first step i := leads.weaken fun e he => List.mem_append_left _ he
  have cutStart : (A.test i).workingAnchor - R₁.backstep < X.start i :=
    leads.1.trans_le (sub_le_self _ (back0.trans le))
  let a₀ : κ₀ := ⟨i, WindowFrameTrials.ServedWith.of_leads (fun e he => ready e (List.mem_append_left _ he)) le leadsFirst⟩
  have earlyStart : (S₀.actual.test a₀).geometry.commonStart = X.start i :=
    startS₀ step le a₀ leadsFirst
  rw [(S₀.actual.test a₀).geometry_backstep] at earlyStart
  change (S₀.actual.test a₀).workingAnchor - (W.backstep + reserve) = X.start i at earlyStart
  have laterCut : (S₀.actual.test a₀).workingAnchor - W.backstep < (X.point i).re := by
    linarith
  let a : κ := ⟨a₀, cutStart, fun e he => leads.2.2.1 e (List.mem_append_right _ he), laterCut⟩
  have targetRaw := S.target_of_ready commonLate a fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have target : ForwardTarget B late a (X.point i) :=
    ⟨targetRaw.1, fun e he => targetRaw.2.1 e (rateGapThreshold_shape S.actual he).2, targetRaw.2.2⟩
  have tiny := (S.target_of_ready commonSmall a fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_right _ he))).2.2
  have clear := S.clearPoint a
  have leadOk : (B.test a).workingAnchor - reference.backstep + lead < (X.point i).re := by
    change (S₀.actual.test a₀).workingAnchor - (W.backstep + reserve) + lead < (X.point i).re
    rw [earlyStart]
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


#print axioms AngularWindowBandReadsLed.admitted
#print axioms JointGrowth.WindowServesStartsAt.bandReadAt_of_preparedWindowControls

end Hilbert16.CleanRoom
