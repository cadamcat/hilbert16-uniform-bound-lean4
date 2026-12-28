import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceWindowTrials
import Hilbert16.CleanRoom.Calculus.PreparedTrialFreeRay
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetTrialFamily
import Hilbert16.CleanRoom.Calculus.SheetWindowTargets
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Prepared sheet trials on the original anchor windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- All prescribed sheet segments are trial inputs over the one selected
prepared family. The strip estimates hold on the original anchor windows
from a fixed step before the trial starts.
Source: `02-flags.tex:288–322,502–508`, `04-calculus.tex:48–57,663–709,795–855,889–925`. -/
theorem exists_preparedSquareWindowTrials_withReference {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J) {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ}
    (branch : X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ)
    {near : Set (ComplexSpace (n + q))} {radius : ℝ} (radius0 : 0 < radius)
    (fit : ball (complexify (Fin.append b u)) radius ⊆
      near ∩ {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ W.chart.ordinaryDomain})
    (shape : LeftSlack.BlockShape F) {reserve span step : ℝ}
    (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve) :
    ∃ jets : ℕ, ∀ (R : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (earlier : PreparedReferenceData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → ∀ E : ℝ, 0 ≤ E →
      ∃ (far : RateThreshold m) (Index : Type) (member : Index → ι)
        (Y : WindowFrameTrials W.chart near order (earlier.reference.reindex member)),
        CommonFar A far ∧
        (∀ a, (A.test (member a)).workingAnchor - R.backstep ≤ (Y.point a).re) ∧
        (∀ a, Y.start a = (Y.point a).re - span) ∧
        (∀ start, Y.tests.SlowAbout (fun a => (A.test (member a)).path.anchor) start) ∧
        (∀ a, Y.point a ∈ usablePacketBand (A.test (member a)) (Y.sign a) (Y.band a)) ∧
        (∀ a t, Y.tests.reference a t ∈ W.chart.ordinaryDomain) ∧
        (∀ a, FreeRay W.chart (earlier.reference.test (member a)).path (Y.start a - step)) ∧
        (∀ a, Y.tests.reference a (Y.point a).re =
          Fin.append ((A.test (member a)).ordinary.real_reference (Y.point a).re)
            (B.value (packetRealSourcePath (A.test (member a)) (Y.point a).re))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
          far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
          complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
            (B.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (complexify (Fin.append b u)) (radius / 3) →
          ∀ v v' : ComplexSpace q,
            ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
            ‖v' - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
            ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, member a = i ∧ Y.sign a = sign ∧ Y.band a = j ∧ Y.point a = z ∧
              Y.input a = ordinaryGraphInput ((A.test i).input z) (segmentAt v v' t) := by
  obtain ⟨jets, targets⟩ := exists_sheetWindowTrialTargets (order := order) X anchors room B branch
  refine ⟨jets, fun R {ι} A {nonnegative} earlier jet taylor tuned control E E0 => ?_⟩
  let Q := R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  let N := complexify ⁻¹' ball (complexify (Fin.append b u)) (radius / 3)
  obtain ⟨M, E', M0, E'0, make⟩ := targets (N₂ := N) A jet taylor tuned control E E0
  obtain ⟨box, height, compact, inside, height0, windows⟩ :=
    ReferenceTrials.exists_preparedWindowTrialData (A := A) (reserve := reserve) (nonnegative := nonnegative)
      (N := N) (near := near ∩ {z | (fun j => (z j).re) ∈ W.chart.ordinaryDomain})
      radius0 (by
        intro z hz
        exact ⟨fit hz, (fit hz).2⟩) orders M0 E'0
  have short : span + step < Q.backstep := by
    change span + step < R.backstep + reserve
    linarith only [enough, R.backstep_positive]
  have early (i : ι) : (earlier.reference.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin Q (span + step) < (A.test i).workingAnchor - R.backstep := by
    rw [earlier.cut]
    linarith only [enough, LeftSlack.margin_le_one (R := Q) (c := span + step)]
  obtain ⟨gate, commonGate, ray⟩ := freeRay_before_workingCut_of_explicit W.chart A earlier.reference
    anchors.flag_saturated shape (add_nonneg span0.le step0) W.level_nonneg short W.region early
    earlier.explicitAtCut earlier.freeLog (fun i e _ => earlier.rateAgreement i e)
  obtain ⟨far, κ, data, other, common, slowData, low, ready, error, curve, covers⟩ := make height height0 gate commonGate
  let T := data.segment other error
  let lower (a : κ × Icc (0 : ℝ) 1) := (T.point a).re - (span + step)
  let start (a : κ × Icc (0 : ℝ) 1) := (T.point a).re - span
  have past (a : κ × Icc (0 : ℝ) 1) :
      (A.test (T.member a)).workingAnchor - R.backstep ≤ (T.point a).re :=
    ((A.test (T.member a)).cut_lt_re_of_mem_room (T.usable a).1).le
  have lowerAfter (a : κ × Icc (0 : ℝ) 1) :
      (earlier.reference.test (T.member a)).geometry.commonStart ≤ lower a := by
    have h := early (T.member a)
    have hmargin := (LeftSlack.margin_pos (R := Q) short).le
    dsimp [lower]
    linarith [past a]
  have lowerBefore (a : κ × Icc (0 : ℝ) 1) : lower a < (T.point a).re :=
    sub_lt_self _ (add_pos_of_pos_of_nonneg span0 step0)
  have lowerRay (a : κ × Icc (0 : ℝ) 1) :
      FreeRay W.chart (earlier.reference.test (T.member a)).path (lower a) := by
    have h := ray (T.member a) (T.point a).re (past a) (ready a.1)
    intro t past
    change pathFreePoint (earlier.reference.test (T.member a)).path t ∈ W.chart.freeDomain
    unfold pathFreePoint
    rw [earlier.freeLog]
    exact h t past
  have slowT : T.Slow := fun L => by
    obtain ⟨μ, hμ⟩ := slowData L
    exact ⟨μ, fun a close => hμ a.1 close⟩
  obtain ⟨V⟩ := windows T earlier lower (fun a => T.value a) (fun a => low a.1) slowT lowerAfter lowerBefore lowerRay
  let Y := (V.toFrame compact (inside.trans inter_subset_left)).later start
    (fun a => by
      change (T.point a).re - (span + step) ≤ (T.point a).re - span
      linarith)
    (fun _ => sub_lt_self _ span0)
  have slow (start : _ → ℝ) : Y.tests.SlowAbout (fun a => (A.test (T.member a)).path.anchor) start := by
    have sameAnchor : (fun a => (earlier.reference.test (T.member a)).path.anchor) =
        (fun a => (A.test (T.member a)).path.anchor) := funext fun a => earlier.anchor _
    change V.strips.SlowAbout _ _
    rw [← sameAnchor]
    exact V.slowFrom start
  have ordinary (a : _) (t : ℝ) : Y.tests.reference a t ∈ W.chart.ordinaryDomain := by
    have h := (inside (V.range a (V.strips.onStrip t))).2
    change (fun j => (V.strips.value a t j).re) ∈ W.chart.ordinaryDomain at h
    rw [V.strips.real_value] at h
    change V.strips.reference a t ∈ W.chart.ordinaryDomain
    simpa only [Complex.ofReal_re] using h
  have reference (a : κ × Icc (0 : ℝ) 1) : V.strips.reference a (T.point a).re = T.curve a (T.point a).re := by
    funext j
    have h := V.jets a 0 (Nat.zero_le _) j
    simpa [realJet] using h
  refine ⟨far, _, T.member, Y, common, past, fun _ => rfl, slow, T.usable, ordinary, ?_,
    fun a => (reference a).trans (curve a.1), ?_⟩
  · intro a t late
    apply lowerRay a t
    change (T.point a).re - span - step < t at late
    dsimp [lower]
    linarith
  · intro i sign j z usable upward readyZ column value v v' close close' t ht
    obtain ⟨a, memberA, signA, bandA, pointA, targetA, otherA⟩ :=
      covers i sign j z usable upward readyZ column value v v' close close'
    refine ⟨(a, ⟨t, ht⟩), memberA, signA, bandA, pointA, (V.input (a, ⟨t, ht⟩)).2.trans ?_⟩
    change Fin.append (segmentAt (data.target a) (other a) t)
      (fun l => Complex.exp ((A.test (data.member a)).path.freeLog (data.point a) l)) = _
    rw [targetA, otherA, memberA, pointA, segmentAt_append]
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
        simp only [ordinaryGraphInput, PacketTest.input, Fin.append_left, Fin.append_right]
    · simp only [ordinaryGraphInput, PacketTest.input, Fin.append_right]

/-- A prepared square supplies the same trials over its explicit earlier reference. -/
theorem exists_preparedSquareWindowTrials {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J) {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ}
    (branch : X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ)
    {near : Set (ComplexSpace (n + q))} {radius : ℝ} (radius0 : 0 < radius)
    (fit : ball (complexify (Fin.append b u)) radius ⊆
      near ∩ {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ W.chart.ordinaryDomain})
    (shape : LeftSlack.BlockShape F) {reserve span step : ℝ}
    (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve) :
    ∃ jets : ℕ, ∀ (R : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (earlier : PreparedBeforeData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → ∀ E : ℝ, 0 ≤ E →
      ∃ (far : RateThreshold m) (Index : Type) (member : Index → ι)
        (Y : WindowFrameTrials W.chart near order (earlier.reference.reindex member)),
        CommonFar A far ∧
        (∀ a, (A.test (member a)).workingAnchor - R.backstep ≤ (Y.point a).re) ∧
        (∀ a, Y.start a = (Y.point a).re - span) ∧
        (∀ start, Y.tests.SlowAbout (fun a => (A.test (member a)).path.anchor) start) ∧
        (∀ a, Y.point a ∈ usablePacketBand (A.test (member a)) (Y.sign a) (Y.band a)) ∧
        (∀ a t, Y.tests.reference a t ∈ W.chart.ordinaryDomain) ∧
        (∀ a, FreeRay W.chart (earlier.reference.test (member a)).path (Y.start a - step)) ∧
        (∀ a, Y.tests.reference a (Y.point a).re =
          Fin.append ((A.test (member a)).ordinary.real_reference (Y.point a).re)
            (B.value (packetRealSourcePath (A.test (member a)) (Y.point a).re))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
          far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
          complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
            (B.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (complexify (Fin.append b u)) (radius / 3) →
          ∀ v v' : ComplexSpace q,
            ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
            ‖v' - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
            ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, member a = i ∧ Y.sign a = sign ∧ Y.band a = j ∧ Y.point a = z ∧
              Y.input a = ordinaryGraphInput ((A.test i).input z) (segmentAt v v' t) := by
  obtain ⟨jets, read⟩ :=
    exists_preparedSquareWindowTrials_withReference X anchors room B orders branch radius0 fit shape span0 step0 enough
  exact ⟨jets, fun R {ι} A {nonnegative} earlier => read R A earlier.toPreparedReferenceData⟩

#print axioms exists_preparedSquareWindowTrials_withReference
#print axioms exists_preparedSquareWindowTrials

end Hilbert16.CleanRoom
