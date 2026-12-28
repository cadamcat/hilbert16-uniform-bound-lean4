import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonHeights
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTrialFreeRay
import Hilbert16.CleanRoom.Calculus.RealTargetTrials
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Real and complex trial columns on prepared paths
Source: `04-calculus.tex:40–77,675–709,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open scoped ContDiff

variable {Tag : Type} {m n n₁ n₂ k : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₁ : Space n₁} {b₂ : Space n₂} {R₁ : PacketRequest m n₁ k b₁}
  {R₂ : PacketRequest m n₂ k b₂} {ι κ : Type}

/-- The prescribed ordinary jets at a selection of columns and the real
background jets they give on the selected free paths. -/
structure TrialColumnData (D : PacketCore Tag F n b) (B : ControlledPacketTests F b₂ R₂ ι)
    (member : κ → ι) (time : κ → ℝ) (order J : ℕ) (M : ℝ) (N : Set (Space n)) where
  curve : κ → ℝ → Space n
  smooth : ∀ a, ContDiffAt ℝ ∞ (curve a) (time a)
  value : ∀ a, curve a (time a) ∈ N
  jets : ∀ a e, 0 < e → e ≤ J + 2 → ∀ j, |iteratedDeriv e (fun t => curve a t j) (time a)| ≤ M
  small : ∃ μ : VanishingModulus, ∀ a e, 0 < e → e ≤ J + 2 → ∀ j,
    |iteratedDeriv e (fun t => curve a t j) (time a)| ≤ μ.value (time a)
  background : ∀ a l e, e ≤ order →
    realJet e (fun t => (D.realBackgroundFunction (freePathInput (B.test (member a)).path (curve a) t) l : ℂ))
        (time a) = realJet e (fun t => ((B.test (member a)).path.referenceBackground t l : ℂ)) (time a)

/-- Real and complex trial frames at the ready columns of a reading family. -/
def PreparedTrialFrames (D : PacketCore Tag F n b) (near room : Set (ComplexSpace n)) (N : Set (Space n))
    (A : ControlledPacketTests F b₁ R₁ ι) (B : ControlledPacketTests F b₂ R₂ ι)
    (order J : ℕ) (M E height span step : ℝ) (gate : RateThreshold m) : Prop :=
  ∀ {κ : Type} (member : κ → ι) (time : κ → ℝ),
  (∀ a, (A.test (member a)).workingAnchor - R₁.backstep ≤ time a) →
  (∀ a, gate.Ready (A.test (member a)).path (time a)) →
  ∀ T : TrialColumnData D B member time order J M N,
  (∀ (sign : κ → Bool) (band : κ → Fin m) (point : κ → ℂ) (target : κ → ComplexSpace n),
    (∀ a, (point a).re = time a) → (∀ a, point a ∈ usablePacketBand (A.test (member a)) (sign a) (band a)) →
    (∀ a, 0 < signedHeight (sign a) (point a)) → (∀ a, |(point a).im| ≤ height) →
    (∀ a j, ‖target a j - realTaylor (J + 2) (fun t => (T.curve a t j : ℂ)) (time a) (point a).im‖ ≤
      E * |(point a).im| ^ (J + 3)) →
    ∃ X : FrameTrials D near order (B.reindex member), X.box ⊆ room ∧
      X.sign = sign ∧ X.band = band ∧ X.point = point ∧ X.start = (fun a => time a - span) ∧
      (∀ start, X.tests.SlowAfter start) ∧ (∀ a t, X.tests.reference a t ∈ D.ordinaryDomain) ∧
      (∀ a, FreeRay D (B.test (member a)).path (X.start a - step)) ∧
      (∀ a, X.tests.reference a (time a) = T.curve a (time a)) ∧
      ∀ a, X.input a = Fin.append (target a) (fun l => Complex.exp ((A.test (member a)).path.freeLog (point a) l))) ∧
  (∀ sign : κ → Bool, ∃ X : FrameTrials D near order (B.reindex member), X.box ⊆ room ∧
    X.sign = sign ∧ X.band = (fun _ => D.firstBand) ∧ X.point = (fun a => (time a : ℂ)) ∧
    X.start = (fun a => time a - span) ∧ (∀ start, X.tests.SlowAfter start) ∧
    (∀ a t, X.tests.reference a t ∈ D.ordinaryDomain) ∧
    (∀ a, FreeRay D (B.test (member a)).path (X.start a - step)) ∧
    (∀ a, X.tests.reference a (time a) = T.curve a (time a)) ∧
    ∀ a, X.input a = Fin.append (Blueprint.complexify (T.curve a (time a)))
      (fun l => Complex.exp ((A.test (member a)).path.freeLog (time a) l)))

/-- The strip frames at actual real and nonreal targets share one ordinary
neighbourhood and one earlier free ray. A frame's start leaves `step` of
that ray before it and `span` between the start and its target. -/
theorem exists_nearCutTrialColumns_for_requests (b₁ : Space n₁) (b₂ : Space n₂) (D : PacketCore Tag F n b)
    {near room : Set (ComplexSpace n)} (openNear : IsOpen near) (inNear : Blueprint.complexify b ∈ near)
    (openRoom : IsOpen room) (inRoom : Blueprint.complexify b ∈ room) :
    ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ ∀ (order J : ℕ), order ≤ J →
      ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ height : ℝ, 0 < height ∧
      ∀ {R₁ : PacketRequest m n₁ k b₁} {R₂ : PacketRequest m n₂ k b₂} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι) (B : ControlledPacketTests F b₂ R₂ ι),
      ∀ {S : FlagSequence F}, Saturated S → LeftSlack.BlockShape F →
      ∀ {span step level : ℝ}, 0 < span → 0 ≤ step → 0 ≤ level → span + step < R₂.backstep →
      farFree F level ⊆ D.freeDomain →
      (∀ i, (B.test i).geometry.commonStart + (span + step) + LeftSlack.margin R₂ (span + step) <
        (A.test i).workingAnchor - R₁.backstep) →
      FloorAfterStarts B → (∀ i, TunedFreeRules (B.test i).path) →
      (∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog) →
      (∀ i e, RateGapExpression e → EqOn (e.eval (B.test i).path) (e.eval (A.test i).path)
        (Ici ((A.test i).workingAnchor - R₁.backstep))) →
      (∀ i sign j, usablePacketBand (A.test i) sign j ⊆ usablePacketBand (B.test i) sign j) →
      ∃ gate : RateThreshold m, CommonFar A gate ∧
        PreparedTrialFrames D near room N A B order J M E height span step gate := by
  let real : Set (ComplexSpace n) := {x | (fun j => (x j).re) ∈ D.ordinaryDomain}
  have realOpen : IsOpen real := D.ordinaryDomain_open.preimage
    (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  have realIn : Blueprint.complexify b ∈ real := D.ordinary_contains
  obtain ⟨N₁, open₁, in₁, complex⟩ := exists_targetTrials D openNear inNear openRoom inRoom
  obtain ⟨N₂, open₂, in₂, realTrials⟩ :=
    exists_realTargetTrials D openNear inNear (openRoom.inter realOpen) ⟨inRoom, realIn⟩
  refine ⟨N₁ ∩ N₂, open₁.inter open₂, ⟨in₁, in₂⟩, ?_⟩
  intro order J orders M E M0 E0
  obtain ⟨height, height0, complex⟩ := complex order J orders M E M0 E0
  refine ⟨height, height0, ?_⟩
  intro R₁ R₂ ι A B S sat shape span step level span0 step0 level0 short region roomBefore floor tuned free same retained
  have total0 := add_nonneg span0.le step0
  obtain ⟨gate, common, rays⟩ :=
    freeRay_before_workingCut_of_prepared D A B sat shape total0 level0 short region roomBefore floor tuned free same
  refine ⟨gate, common, ?_⟩
  intro κ member time cut ready T
  let lower (a : κ) := time a - span
  have before (a : κ) : lower a < time a := sub_lt_self _ span0
  have after (a : κ) : (B.test (member a)).workingAnchor - R₂.backstep ≤ lower a := by
    have past : LeftSlack.Past B (span + step) (member a) (time a) := by
      simpa only [LeftSlack.Past, max_eq_left total0] using (roomBefore (member a)).trans_le (cut a)
    rw [← (B.test (member a)).geometry_backstep]
    exact (past.sub short).le.trans (by dsimp only [lower]; linarith)
  have early (a : κ) : FreeRay D (B.test (member a)).path (lower a - step) := by
    rw [show lower a - step = time a - (span + step) from sub_sub _ _ _]
    unfold FreeRay
    rw [free (member a)]
    exact rays (member a) (time a) (cut a) (ready a)
  have ray (a : κ) : FreeRay D (B.test (member a)).path (lower a) :=
    fun t late => early a t ((sub_le_self _ step0).trans_lt late)
  constructor
  · intro sign band point target times usable upward low error
    have usableB (a : κ) := retained (member a) (sign a) (band a) (usable a)
    let dat : TargetData D order J M E N₁ B κ := {
      member := member, sign := sign, band := band, point := point, curve := T.curve, target := target, lower := lower
      usable := usableB, upward := upward, before := fun a => by rw [times]; exact before a
      after := after, ray := ray
      smooth := fun a => by rw [times]; exact T.smooth a
      value := fun a => by rw [times]; exact (T.value a).1
      jets := fun a => by rw [times]; exact T.jets a
      error := fun a => by rw [times]; exact error a
      background := fun a => by rw [times]; exact T.background a }
    obtain ⟨μ, hμ⟩ := T.small
    obtain ⟨heightMod, heightBound⟩ := comparisonHeightModulus B
    let ν : VanishingModulus := ⟨fun t => μ.value t + heightMod.value t, fun t =>
      add_nonneg (μ.nonnegative t) (heightMod.nonnegative t),
      by simpa only [add_zero] using μ.tends_zero.add heightMod.tends_zero⟩
    have slow : dat.SlowAll := by
      refine ⟨ν, fun a => ⟨?_, ?_⟩⟩
      · exact (heightBound (member a) (sign a) (band a) (point a) (usableB a).1).trans
          (le_add_of_nonneg_left (μ.nonnegative _))
      · intro e pos high j
        change |iteratedDeriv e (fun t => T.curve a t j) (point a).re| ≤ ν.value (point a).re
        rw [times]
        exact (hμ a e pos high j).trans (le_add_of_nonneg_right (heightMod.nonnegative _))
    obtain ⟨X, box, signs, bands, points, starts, slowness, ordinary, input, reference⟩ := complex B κ dat slow low
    refine ⟨X, box, signs, bands, points, starts, slowness, ordinary, ?_, ?_, ?_⟩
    · intro a
      rw [starts]
      exact early a
    · intro a
      rw [← times a]
      exact reference a
    · intro a
      rw [← free (member a)]
      exact input a
  · intro sign
    let dat : RealTargetData D order M N₂ B κ := {
      member := member, sign := sign, time := time, lower := lower, curve := T.curve
      after := after, before := before, ray := ray
      smooth := fun a => (T.smooth a).of_le (by exact_mod_cast le_top)
      value := fun a => (T.value a).2
      jets := fun a e pos high => T.jets a e pos (high.trans (orders.trans (Nat.le_add_right J 2)))
      background := T.background }
    obtain ⟨μ, hμ⟩ := T.small
    obtain ⟨X, box, signs, bands, points, starts, slowness, reference⟩ := realTrials order M M0 dat
      ⟨μ, fun a e pos high => hμ a e pos (high.trans (orders.trans (Nat.le_add_right J 2)))⟩
    refine ⟨X, box.trans inter_subset_left, signs, bands, points, starts, slowness, ?_, ?_, reference, ?_⟩
    · intro a t
      have h := (box (X.range a (X.tests.onStrip t))).2
      change (fun j => (X.tests.value a t j).re) ∈ D.ordinaryDomain at h
      rw [X.tests.real_value a t] at h
      simpa only [Complex.ofReal_re] using h
    · intro a
      rw [starts]
      exact early a
    · intro a
      unfold FrameTrials.input
      rw [show X.point a = (time a : ℂ) from congrFun points a, X.tests.real_value a (time a),
        show X.tests.reference a (time a) = T.curve a (time a) from reference a]
      change Fin.append (Blueprint.complexify (T.curve a (time a)))
        (fun l => Complex.exp ((B.test (member a)).path.freeLog (time a) l)) = _
      rw [free (member a)]

theorem exists_nearCutTrialColumns_of_prepared (D : PacketCore Tag F n b)
    {near room : Set (ComplexSpace n)} (openNear : IsOpen near) (inNear : Blueprint.complexify b ∈ near)
    (openRoom : IsOpen room) (inRoom : Blueprint.complexify b ∈ room) :
    ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ ∀ (order J : ℕ), order ≤ J →
      ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ height : ℝ, 0 < height ∧
      ∀ {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι) (B : ControlledPacketTests F b₂ R₂ ι),
      ∀ {S : FlagSequence F}, Saturated S → LeftSlack.BlockShape F →
      ∀ {span step level : ℝ}, 0 < span → 0 ≤ step → 0 ≤ level → span + step < R₂.backstep →
      farFree F level ⊆ D.freeDomain →
      (∀ i, (B.test i).geometry.commonStart + (span + step) + LeftSlack.margin R₂ (span + step) <
        (A.test i).workingAnchor - R₁.backstep) →
      FloorAfterStarts B → (∀ i, TunedFreeRules (B.test i).path) →
      (∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog) →
      (∀ i e, RateGapExpression e → EqOn (e.eval (B.test i).path) (e.eval (A.test i).path)
        (Ici ((A.test i).workingAnchor - R₁.backstep))) →
      (∀ i sign j, usablePacketBand (A.test i) sign j ⊆ usablePacketBand (B.test i) sign j) →
      ∃ gate : RateThreshold m, CommonFar A gate ∧
        PreparedTrialFrames D near room N A B order J M E height span step gate := by
  obtain ⟨N, openN, inN, control⟩ := exists_nearCutTrialColumns_for_requests b₁ b₂ D openNear inNear openRoom inRoom
  refine ⟨N, openN, inN, fun order J orders M E M0 E0 => ?_⟩
  obtain ⟨height, positive, serve⟩ := control order J orders M E M0 E0
  exact ⟨height, positive, fun {ι} => @serve R₁ R₂ ι⟩

#print axioms exists_nearCutTrialColumns_for_requests
#print axioms exists_nearCutTrialColumns_of_prepared

end Hilbert16.CleanRoom
