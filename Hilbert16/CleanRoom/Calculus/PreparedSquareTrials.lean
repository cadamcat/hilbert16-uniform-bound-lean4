import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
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
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.NearCutTrialColumns
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedSheetTrialColumns
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetTrialFamily
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Prepared sheet trials for a square
Source: `04-calculus.tex:46–77,663–709,795–855,889–925`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- One family over a selected earlier reference meets the sheet targets
and their segments. The prescribed starts have a uniform lead before the
targets and a free ray from one further step before each start. -/
theorem exists_preparedSquareTrials {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    {near box : Set (ComplexSpace (n + q))} (openNear : IsOpen near) (inNear : Blueprint.complexify (Fin.append b u) ∈ near)
    (openBox : IsOpen box) (inBox : Blueprint.complexify (Fin.append b u) ∈ box)
    (shape : LeftSlack.BlockShape F) {reserve span step : ℝ}
    (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve) :
    ∃ N₂ : Set (Space (n + q)), IsOpen N₂ ∧ Fin.append b u ∈ N₂ ∧
      ∀ {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ},
      X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ → ∃ jets : ℕ,
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (earlier : PreparedBeforeData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → SlowForward A → ∀ E : ℝ, 0 ≤ E →
      ∃ (far : RateThreshold m) (Index : Type) (member : Index → ι)
        (Y : FrameTrials W.chart near order (earlier.reference.reindex member)),
        CommonFar A far ∧ Y.box ⊆ box ∧
        (∀ a, Y.point a ∈ usablePacketBand (A.test (member a)) (Y.sign a) (Y.band a)) ∧
        (∀ a, (A.test (member a)).workingAnchor - R.backstep ≤ (Y.point a).re) ∧
        (∀ a, Y.start a = (Y.point a).re - span) ∧ (∀ start, Y.tests.SlowAfter start) ∧
        (∀ a t, Y.tests.reference a t ∈ W.chart.ordinaryDomain) ∧
        (∀ a, FreeRay W.chart (earlier.reference.test (member a)).path (Y.start a - step)) ∧
        (∀ a, Y.tests.reference a (Y.point a).re =
          Fin.append ((A.test (member a)).ordinary.real_reference (Y.point a).re)
            (B.value (packetRealSourcePath (A.test (member a)) (Y.point a).re))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
          far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
          Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) ∈ N₂ →
          ∀ v v' : ComplexSpace q,
            ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
            ‖v' - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
            ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, member a = i ∧ Y.sign a = sign ∧ Y.band a = j ∧ Y.point a = z ∧
              Y.input a = ordinaryGraphInput ((A.test i).input z) (segmentAt v v' t) := by
  have reserve0 : 0 ≤ reserve := by linarith
  obtain ⟨N₂, openN₂, inN₂, frames⟩ :=
    exists_nearCutTrialColumns_for_requests b b W.chart openNear inNear openBox inBox
  refine ⟨N₂, openN₂, inN₂, fun {N₁ jets₂ ρ} branch => ?_⟩
  obtain ⟨jets, targets⟩ := exists_sheetTrialTargets_atOrder (order := order) X anchors room B branch
  refine ⟨jets, ?_⟩
  intro R ι A nonnegative earlier jet taylor tuned control slow E E0
  obtain ⟨M, E', M0, E'0, make⟩ := targets (N₂ := N₂) A jet taylor tuned control slow E E0
  obtain ⟨height, positive, serve⟩ := frames order J orders M E' M0 E'0
  let Q := R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right reserve0)
  have short : span + step < Q.backstep := by
    change span + step < R.backstep + reserve
    linarith only [enough, R.backstep_positive]
  have before (i : ι) : (earlier.reference.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin Q (span + step) < (A.test i).workingAnchor - R.backstep := by
    rw [earlier.cut]
    linarith only [enough, LeftSlack.margin_le_one (R := Q) (c := span + step)]
  obtain ⟨gate, commonGate, trial⟩ :=
    serve A earlier.reference anchors.flag_saturated shape span0 step0 W.level_nonneg short W.region before
      earlier.floor (fun i => (earlier.explicit i).tuned) earlier.freeLog
      (fun i e _ => earlier.rateAgreement i e) earlier.usable
  obtain ⟨far, κ, data, other, common, slowData, low, ready, error, curve, covers⟩ :=
    make height positive gate commonGate
  obtain ⟨Y, boxed, signs, bands, points, starts, slowness, ordinary, rays, refs, input⟩ :=
    data.preparedSegments slowData earlier trial ready low other error
  refine ⟨far, κ × Icc (0 : ℝ) 1, fun a => data.member a.1, Y, common, boxed, ?_, ?_, ?_, slowness, ordinary, rays,
    ?_, ?_⟩
  · intro a
    rw [points, signs, bands]
    exact data.usable a.1
  · intro a
    rw [points]
    exact ((A.test (data.member a.1)).cut_lt_re_of_mem_room (data.usable a.1).1).le
  · intro a
    rw [starts, points]
  · intro a
    rw [points]
    exact (refs a).trans (curve a.1)
  intro i sign j z usable upward numerical column value v v' close close' t ht
  obtain ⟨a, memberA, signA, bandA, pointA, targetA, otherA⟩ :=
    covers i sign j z usable upward numerical column value v v' close close'
  refine ⟨(a, ⟨t, ht⟩), memberA, (congrFun signs _).trans signA, (congrFun bands _).trans bandA,
    (congrFun points _).trans pointA, (input (a, ⟨t, ht⟩)).trans ?_⟩
  change Fin.append (segmentAt (data.target a) (other a) t)
    (fun l => Complex.exp ((A.test (data.member a)).path.freeLog (data.point a) l)) = _
  rw [targetA, otherA, memberA, pointA, segmentAt_append]
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
      simp only [ordinaryGraphInput, PacketTest.input, Fin.append_left, Fin.append_right]
  · simp only [ordinaryGraphInput, PacketTest.input, Fin.append_right]

#print axioms exists_preparedSquareTrials

end Hilbert16.CleanRoom
