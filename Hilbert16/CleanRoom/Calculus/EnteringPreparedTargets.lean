import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceWindowTrials
import Hilbert16.CleanRoom.Calculus.PreparedTrialFreeRay
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowTargetStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
/-! # Prepared target strips with a fixed earlier start

The two-column correction uses the width and all identifying real
jets of the prepared strip. The earlier reference supplies the free
ray up to the reserve read by that strip.
Source: `02-flags.tex:288–322,502–508,729–772`;
`04-calculus.tex:48–57,663–709,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {order J : ℕ} {M E : ℝ} {N : Set (Space n)}

/-- Prepared trials with real centres in the smaller part of a fitted
ordinary room interpolate into the closure of its larger part. Their
width is at most one, and their starting points come from the earlier
prepared reference.
Source: `04-calculus.tex:42–77,660–786,839–869`. -/
theorem exists_prepared_entering_targets_onRoom (W : WideChart C) {S : FlagSequence F} (sat : Saturated S)
    (earlier : PreparedReferenceData A reserve nonnegative) (shape : LeftSlack.BlockShape F)
    {step : ℝ} (step0 : 0 < step) (enough : step + 1 < reserve)
    {near : Set (ComplexSpace n)} (room : OrdinaryRoom n b)
    (fit : closure room.larger ⊆
      near ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ W.chart.ordinaryDomain})
    (orders : order ≤ J) (M0 : 0 < M) (E0 : 0 ≤ E) :
    ∃ (gate : RateThreshold m) (least : ℝ),
      CommonFar A gate ∧ 0 < least ∧
      ∀ {κ : Type} (T : TargetData W.chart order J M E N A κ),
        (∀ a, gate.Ready (A.test (T.member a)).path (T.point a).re) →
        (∀ a, complexify (T.curve a (T.point a).re) ∈ room.smaller) →
        (∀ a, |(T.point a).im| ≤ least) → T.Slow →
        ∃ V : ReferenceTrials.PreparedWindowTrialData T earlier (closure room.larger) (fun a => (T.point a).re - step),
          V.strips.width ≤ 1 := by
  let Q := R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  have short : step < Q.backstep := by
    change step < R.backstep + reserve
    linarith [R.backstep_positive]
  have early (i : ι) : (earlier.reference.test i).geometry.commonStart + step +
      LeftSlack.margin Q step < (A.test i).workingAnchor - R.backstep := by
    rw [earlier.cut]
    linarith [LeftSlack.margin_le_one (R := Q) (c := step)]
  obtain ⟨gate, common, ray⟩ := freeRay_before_workingCut_of_explicit W.chart A earlier.reference
    sat shape step0.le W.level_nonneg short W.region early earlier.explicitAtCut earlier.freeLog (fun i e _ => earlier.rateAgreement i e)
  obtain ⟨back, least, _, narrow, least0, strips⟩ := exists_windowTargetStrips_room b room J M E M0 E0
  refine ⟨gate, least, common, least0, fun {κ} T ready centred low small => ?_⟩
  let lower (a : κ) := (T.point a).re - step
  have past (a : κ) : (A.test (T.member a)).workingAnchor - R.backstep < (T.point a).re :=
    (A.test (T.member a)).cut_lt_re_of_mem_room (T.usable a).1
  have after (a : κ) : (earlier.reference.test (T.member a)).geometry.commonStart ≤ lower a := by
    have h := early (T.member a)
    dsimp [lower]
    linarith [(LeftSlack.margin_pos (R := Q) short).le, past a]
  have lowerRay (a : κ) : FreeRay W.chart (earlier.reference.test (T.member a)).path (lower a) := by
    have h := ray (T.member a) (T.point a).re (past a).le (ready a)
    intro t late
    change pathFreePoint (earlier.reference.test (T.member a)).path t ∈ W.chart.freeDomain
    unfold pathFreePoint
    rw [earlier.freeLog]
    exact h t late
  let v (a : κ) (e : ℕ) : Space n := fun j => iteratedDeriv e (fun t => T.curve a t j) (T.point a).re
  have read (a : κ) (e : ℕ) (j : Fin n) :
      realJet e (fun t => (T.curve a t j : ℂ)) (T.point a).re = (v a e j : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e _) (T.point a).re
  have nonreal (a : κ) : (T.point a).im ≠ 0 := by
    intro zero
    have h := T.upward a
    rw [signedHeight, zero, mul_zero] at h
    exact lt_irrefl _ h
  have zero (a : κ) : v a 0 = T.curve a (T.point a).re := by
    funext j
    simp only [v, iteratedDeriv_zero]
  have sizes {a : κ} {c : ℝ} {e : ℕ} (c0 : 0 ≤ c)
      (h : ∀ j, |iteratedDeriv e (fun t => T.curve a t j) (T.point a).re| ≤ c) : ‖v a e‖ ≤ c :=
    (pi_norm_le_iff_of_nonneg c0).mpr fun j => h j
  obtain ⟨O₀, width, range, target, jets, _, _, flat, _⟩ := strips κ T.point v T.target nonreal low
    (fun a => by rw [zero]; exact centred a) (fun a e positive le => sizes M0.le (T.jets a e positive le))
    (fun a => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      have h := T.error a j
      unfold realTaylor at h
      simpa only [read, Pi.sub_apply] using h)
  let O := O₀.withStart lower
  have slow (start : κ → ℝ) : O.SlowAbout (fun a => (earlier.reference.test (T.member a)).path.anchor) start := by
    exact flat _ (fun L => by
      obtain ⟨μ, hμ⟩ := small L
      refine ⟨μ, fun a close => ?_⟩
      rw [earlier.anchor] at close
      obtain ⟨height, jets⟩ := hμ a close
      exact ⟨height, fun e positive le => sizes (μ.nonnegative _) (jets e positive le)⟩) start
  let V := ReferenceTrials.PreparedWindowTrialData.of_matching T earlier O rfl (fit.trans inter_subset_right)
    (fun a z hz => subset_closure (range a hz)) slow after (fun _ => sub_lt_self _ step0) lowerRay target
    (fun a e le j => (jets a e (le.trans orders) j).trans (read a e j).symm)
  exact ⟨V, width.trans_le narrow⟩

/-- The prepared ordinary trial has width at most one and retains its
full real identifying jets. Its start is a fixed distance before the
complex read, supplied by the earlier prepared reference. -/
theorem exists_prepared_entering_targets (W : WideChart C) {S : FlagSequence F} (sat : Saturated S)
    (earlier : PreparedReferenceData A reserve nonnegative) (shape : LeftSlack.BlockShape F)
    {step : ℝ} (step0 : 0 < step) (enough : step + 1 < reserve)
    {near : Set (ComplexSpace n)} {radius : ℝ} (radius0 : 0 < radius)
    (fit : ball (complexify b) radius ⊆
      near ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ W.chart.ordinaryDomain})
    (orders : order ≤ J) (M0 : 0 < M) (E0 : 0 ≤ E) :
    ∃ (gate : RateThreshold m) (least : ℝ) (box : Set (ComplexSpace n)),
      CommonFar A gate ∧ 0 < least ∧ IsCompact box ∧ box ⊆ near ∧
      ∀ {κ : Type} (T : TargetData W.chart order J M E N A κ),
        (∀ a, gate.Ready (A.test (T.member a)).path (T.point a).re) →
        (∀ a, complexify (T.curve a (T.point a).re) ∈ ball (complexify b) (radius / 3)) →
        (∀ a, |(T.point a).im| ≤ least) → T.Slow →
        ∃ V : ReferenceTrials.PreparedWindowTrialData T earlier box (fun a => (T.point a).re - step),
          V.strips.width ≤ 1 := by
  have small : 0 < radius / 3 := by linarith
  let room := concentricRoom b small
  have boxed : closure room.larger ⊆ closedBall (complexify b) (2 * (radius / 3)) :=
    closure_ball_subset_closedBall
  have fitRoom : closure room.larger ⊆
      near ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ W.chart.ordinaryDomain} :=
    boxed.trans ((closedBall_subset_ball (by linarith)).trans fit)
  obtain ⟨gate, least, common, least0, use⟩ :=
    exists_prepared_entering_targets_onRoom (N := N) W sat earlier shape step0 enough room fitRoom orders M0 E0
  exact ⟨gate, least, closure room.larger, common, least0, room.larger_compact_closure,
    fitRoom.trans inter_subset_left, use⟩

#print axioms exists_prepared_entering_targets_onRoom
#print axioms exists_prepared_entering_targets

end Hilbert16.CleanRoom
