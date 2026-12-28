import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.RetainedBufferWeights
import Hilbert16.CleanRoom.Calculus.SelectedAngularWindowReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Band reads at anchor-window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

theorem JointGrowth.WindowServesStartsAt.bandReadAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {jets : ℕ} {K : PacketCore Tag F n b}
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm) {R W : PacketRequest m n k b}
    (into : R.Refines W) {lead : ℝ} (reads : AngularSelectedWindowReadsLed K C power mark R W lead)
    {side back : ℝ}
    (families : JointGrowth.WindowServesStartsAt C mark order power near₀ jets W side back) :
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
  have longer : R.backstep ≤ W.backstep := into.2.2.2.2.2.2.2.2.2.2.1
  intro n₁ b₁ R₁ ι A weight joins jet taylor shorter angular tuned explicit inner less powers near X fit
  obtain ⟨first, commonFirst, admits⟩ := families A weight (fun j => by linarith [joins j]) jet taylor
    (shorter.trans_le longer) angular explicit inner less powers X (fit.trans inter_subset_right) (fit.trans inter_subset_left)
  let κ := {i // X.ServedWith first back i}
  obtain ⟨S, _, startS⟩ := admits κ Subtype.val fun a => a.property
  let seed (a : κ) : PacketFlagEvaluation K (S.actual.test a) :=
    Seed.onFrame background logarithm (S.seed a) ((S.seed a).lift true C.firstBand)
  obtain ⟨M, p, M0, p0, final⟩ := reads S.actual seed S.angular S.taylor
    (S.chartCarries (fun a => (explicit a.val).rulesTo)
      fun a l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ (explicit a.val).rulesTo.tuned.follows l)
    (fun a => (S.lifts a).trans (congrArg mark (S.free_log a)).symm)
  refine ⟨first, M, p, commonFirst, M0, p0, fun weight ε hε => ?_⟩
  obtain ⟨late, commonLate, read⟩ := final weight ε hε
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
  have here : X.ServedWith first back i :=
    WindowFrameTrials.ServedWith.of_leads (fun e he => ready e (List.mem_append_left _ he)) le leads
  let a : κ := ⟨i, here⟩
  have target := S.target_of_ready commonLate a fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have tiny := (S.target_of_ready commonSmall a fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_right _ he))).2.2
  have clear := S.clearPoint a
  have startEq : (S.actual.test a).geometry.commonStart = X.start i := startS step le a leads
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


def JointWindowBandReadsIn (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (K : Fin s → PacketCore Tag F n b) (R : PacketRequest m n k b) (side back : ℝ) (join : Fin m → ℝ) (jets : ℕ)
    (room : Set (ComplexSpace n)) (lead : ℝ) : Prop :=
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, R₁.maximumJoinEpsilon j ≤ join j) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < R.backstep → A.InAngularRooms →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : WindowFrameTrials C near order A), X.box ⊆ room →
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

/-- Finitely many scalars, each read in its own room at the points of all trials, are read together in the meet of
the rooms with the room of the first band: the thresholds of the starts are joined and the leads added.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–122,494–605,795–855`. -/
theorem JointGrowth.WindowServesRequestAt.bandReads_at {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (K : Fin s → PacketCore Tag F n b) (R : PacketRequest m n k b) {near₀ : Set (ComplexSpace n)}
    {jets₀ : ℕ} {side₀ lead₀ : ℝ} (lead₀0 : 0 ≤ lead₀)
    (families₀ : JointGrowth.WindowServesRequestAt C mark order power near₀ jets₀ (jointReadRequest R) side₀ lead₀)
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
        ∀ {near : Set (ComplexSpace n)} (X : WindowFrameTrials C near order A), X.box ⊆ room e →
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
      JointWindowBandReadsIn C mark order power K R side (∑ e, back e + lead₀) join (jets₀ + ∑ e, jets e)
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
  intro n₁ b₁ R₁ ι A weight joins jet taylor shorter angular tuned explicit inner less powers near X fit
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
    powers X (fit.trans (inter_subset_right.trans (iInter_subset _ e)))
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
      WindowFrameTrials.ServedWith.of_leads (use none _ _ ready) (by linarith) (leads.weaken fun e he => List.mem_append_left _ he)
    exact S.firstBand_mark () sign
  · have leadLe : lead e ≤ ∑ e, lead e := sumLe lead0 e
    have le' : ∑ e, back e ≤ step := by linarith
    obtain ⟨r, good, seam⟩ := read e i (use (some e) _ _ ready) step ((sumLe back0 e).trans le')
      ((leads.weaken fun e he => List.mem_append_right _ he).mono (useStart e)) (by linarith)
    exact ⟨r, good.weaken (Mle e), fun high => ⟨(seam high).1, (seam high).2.weaken (M0 e).le (Mle e) (slower e)⟩⟩

#print axioms JointGrowth.WindowServesStartsAt.bandReadAt
#print axioms JointGrowth.WindowServesRequestAt.bandReads_at

end Hilbert16.CleanRoom
