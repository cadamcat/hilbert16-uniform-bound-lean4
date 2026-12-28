import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedSheetWindowTrials
import Hilbert16.CleanRoom.Calculus.PreparedWindowInsideSide
import Hilbert16.CleanRoom.Calculus.PreparedWindowJointReads
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSideReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.RequestRooms.AngularRooms
/-! # The equations of a square at prepared sheet targets
Source: `04-calculus.tex:46–77,95–122,663–709,795–855,948–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The ordinary targets for the prepared equation and contour reads lie
in one real neighbourhood chosen from the two fixed ordinary boxes. -/
theorem exists_preparedWindowBranchReadsForClass_withReference {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    (shape : LeftSlack.BlockShape F) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {boxR boxI : Set (ComplexSpace (n + q))}
    (boxRopen : IsOpen boxR) (boxRbase : Blueprint.complexify (Fin.append b u) ∈ boxR)
    (boxIopen : IsOpen boxI) (boxIbase : Blueprint.complexify (Fin.append b u) ∈ boxI) :
    ∃ N₂ : Set (Space (n + q)), IsOpen N₂ ∧ Fin.append b u ∈ N₂ ∧
      ∀ (jetsR jetsI : ℕ) {reserve span step : ℝ}, 0 < span → 0 ≤ step → span + step + 1 < reserve →
      ∀ {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ},
      X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ → ∃ jets : ℕ,
      ∀ (Q : PacketRequest m (n + q) k (Fin.append b u))
      {sideR back leadR : ℝ} {join : Fin m → ℝ},
      JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back join jetsR boxR leadR →
      ∀ {sideI leadI β : ℝ} {ceiling : Fin m → ℝ},
      WindowInsideSideIn W.chart mark order power weight₀ power₀ outer ceiling sideI leadI jetsI β boxI →
      back ≤ step → leadI ≤ step → leadR < span → leadI < span →
      ∀ (R : PacketRequest m n k b),
      R.backstep + reserve < Q.backstep → R.backstep + reserve < β →
      sideR ≤ R.minimumSideWeight → sideI ≤ R.minimumSideWeight → weight₀ ≤ R.minimumSideWeight →
      (∀ j, R.maximumJoinEpsilon j ≤ join j) → (∀ j, 4 * R.maximumJoinEpsilon j ≤ ceiling j) →
      ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (P : PreparedReferenceData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → P.reference.InAngularRooms →
      (∀ i, (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      (∀ i sign (j : Fin m), j.val + 1 = m →
        ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) →
      ∀ E : ℝ, 0 ≤ E → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
            Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) ∈ N₂ →
            ∀ v : ComplexSpace q, ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤
                E * |z.im| ^ (J + 3) →
              (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
              (∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw sign ⟨j.castSucc, 0⟩)
                  (mark (A.test i).path.freeLog sign j) (ordinaryGraphInput ((A.test i).input z) v),
                BandRead (S.tuple.core c) Q M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
                (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                    signedHeight sign z →
                  BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam W.chart (S.tuple.core c) Q M p (mark (A.test i).path.freeLog) r)) ∧
              ((A.test i).geometry.sidePower ≤ outer →
                InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                  (ordinaryGraphInput ((A.test i).input z) v)) := by
  let near := boxR ∩ boxI
  let center := Blueprint.complexify (Fin.append b u)
  obtain ⟨realOpen, realBase, _⟩ := realPart_neighbourhood W.chart.ordinaryDomain_open W.chart.ordinary_contains
  obtain ⟨radius, radius0, fit⟩ := Metric.isOpen_iff.mp ((boxRopen.inter boxIopen).inter realOpen) center
    ⟨⟨boxRbase, boxIbase⟩, realBase⟩
  let N₂ : Set (Space (n + q)) := Metric.ball (Fin.append b u) (radius / 3)
  have into (x : Space (n + q)) (hx : x ∈ N₂) : Blueprint.complexify x ∈ Metric.ball center (radius / 3) := by
    change x ∈ Metric.ball (Fin.append b u) (radius / 3) at hx
    rw [mem_ball_iff_norm] at hx ⊢
    refine (pi_norm_lt_iff (by positivity)).mpr fun j => ?_
    have bound := (pi_norm_lt_iff (show 0 < radius / 3 by positivity)).mp hx j
    simpa [center, Blueprint.complexify, ← Complex.ofReal_sub] using bound
  refine ⟨N₂, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
  intro jetsR jetsI reserve span step span0 step0 enough N₁ jets₂ ρ branch
  obtain ⟨jetsT, trials⟩ := exists_preparedSquareWindowTrials_withReference (near := near) X anchors room B orders branch
    radius0 fit shape span0 step0 enough
  refine ⟨max jetsT (max jetsR jetsI), ?_⟩
  intro Q sideR back leadR join reads sideI leadI β ceiling inside backStep sideStep spanR spanI
    R shortR shortI weightR weightI weightBase joinsR joinsI ι A nonnegative prepared jet taylor tuned control angular sidePower inner less powers terminal E E0
  have fits {r : ℕ} (h : max jetsT (max jetsR jetsI) ≤ r) : jetsT ≤ r ∧ jetsR ≤ r ∧ jetsI ≤ r :=
    ⟨(le_max_left _ _).trans h, (le_max_left _ _).trans ((le_max_right _ _).trans h),
      (le_max_right _ _).trans ((le_max_right _ _).trans h)⟩
  obtain ⟨farT, κ, member, Y, commonT, past, starts, slowness, usable, ordinary, rays, refs, covers⟩ :=
    trials R A prepared (fits jet).1 (fits taylor).1 tuned control E E0
  have angY : (prepared.reference.reindex member).InAngularRooms := by
    obtain ⟨angles, weight, room⟩ := angular
    exact ⟨angles, weight, fun a => room (member a)⟩
  have slowStep : Y.tests.SlowAbout (fun a => (prepared.reference.test (member a)).path.anchor)
      (fun a => Y.start a - step) := by
    simpa only [prepared.anchor] using slowness (fun a => Y.start a - step)
  obtain ⟨M, p, M0, p0, joint⟩ := prepared.jointBandReadsAtWindowTrial member reads shape weightR joinsR (fits jet).2.1
    (fits taylor).2.1 shortR angY less (fun a => (sidePower (member a)).trans_le (powers (member a))) Y (Y.box_near.trans inter_subset_left)
    step0 backStep spanR span0.le enough starts slowStep (fun a t _ => ordinary a t) rays
    usable (fun a last h => (terminal (member a) (Y.sign a) (Y.band a) last ⟨(usable a).1, h, (usable a).2⟩).2.1)
  obtain ⟨farI, commonI, atSide⟩ := prepared.insideSideAtWindowTrial member inside shape weightI joinsI (fits jet).2.2
    (fits taylor).2.2 shortI angY less (fun a => (sidePower (member a)).trans_le (powers (member a))) Y (Y.box_near.trans inter_subset_right)
    span0.le step0 sideStep spanI enough starts slowStep (fun a t _ => ordinary a t) rays
  refine ⟨M, p, M0, p0, fun weight ε ε0 => ?_⟩
  obtain ⟨farR, commonR, atRead⟩ := joint weight ε ε0
  refine ⟨⟨farT.comparisons ++ (farR.comparisons ++ farI.comparisons)⟩, commonT.append (commonR.append commonI), ?_⟩
  intro i sign j z band up ready column value v close
  have readyT : farT.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
  have readyR : farR.Ready (A.test i).path z.re := fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyI : farI.Ready (A.test i).path z.re := fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_right _ he))
  obtain ⟨a, memberA, signA, bandA, pointA, inputA⟩ :=
    covers i sign j z band up readyT column (into _ value) v v close close 0 (by norm_num)
  rw [segmentAt_zero] at inputA
  have readReady : farR.Ready (A.test (member a)).path (Y.point a).re := by rwa [memberA, pointA]
  have sideReady : farI.Ready (A.test (member a)).path (Y.point a).re := by rwa [memberA, pointA]
  obtain ⟨marks, all⟩ := atRead a (past a) readReady
  change ∀ s, mark (A.test (member a)).path.freeLog s W.chart.firstBand =
    W.chart.realLift (freePathInput (A.test (member a)).path (Y.tests.reference a) (Y.point a).re) at marks
  rw [memberA, pointA] at marks
  have reference : Y.tests.reference a z.re =
      Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) := by
    simpa only [memberA, pointA] using refs a
  have realInput : freePathInput (A.test i).path (Y.tests.reference a) z.re =
      realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re) (B.value (packetRealSourcePath (A.test i) z.re)) := by
    calc
      _ = freePathInput (A.test i).path (fun t => Fin.append ((A.test i).ordinary.real_reference t)
          (B.value (packetRealSourcePath (A.test i) t))) z.re := by simp only [freePathInput, reference]
      _ = _ := freePathInput_graph _ _ _ _
  refine ⟨fun s => (marks s).trans (congrArg W.chart.realLift realInput), ?_, ?_⟩
  · change ∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw (Y.sign a) ⟨(Y.band a).castSucc, 0⟩)
      (mark (A.test (member a)).path.freeLog (Y.sign a) (Y.band a)) (Y.input a),
        BandRead (S.tuple.core c) Q M weight ε
          (fun l => (A.test (member a)).path.referenceLog (F.freeNode l) (Y.point a).re) r ∧
        ((((A.test (member a)).geometry.room (Y.sign a) (Y.band a)).good (Y.point a).re -
            ((A.test (member a)).geometry.room (Y.sign a) (Y.band a)).collarWidth (Y.point a).re <
            signedHeight (Y.sign a) (Y.point a) →
          BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test (member a)).path.referenceLog (Y.band a) (Y.point a).re))
            (mark (A.test (member a)).path.freeLog) r ∧ OwnSeam W.chart (S.tuple.core c) Q M p
              (mark (A.test (member a)).path.freeLog) r)) at all
    rwa [inputA, signA, bandA, pointA, memberA] at all
  · intro powerAt
    have bound : (prepared.reference.test (member a)).geometry.sidePower ≤ outer := (sidePower (member a)).trans_le (by
      rwa [memberA])
    have sided := atSide a (past a) sideReady (weightBase.trans (prepared.reference.test (member a)).side_weight_guard) bound
    change InsideSide W.chart weight₀ power₀ (Y.sign a) (Y.band a)
      (mark (A.test (member a)).path.freeLog (Y.sign a) (Y.band a)) (Y.input a) at sided
    rwa [inputA, signA, bandA, memberA] at sided

/-- Read the same explicit reference of the prepared family. -/
theorem exists_preparedWindowBranchReadsForClass {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    (shape : LeftSlack.BlockShape F) {reserve span step : ℝ}
    (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {jetsR jetsI : ℕ} {boxR boxI : Set (ComplexSpace (n + q))}
    (boxRopen : IsOpen boxR) (boxRbase : Blueprint.complexify (Fin.append b u) ∈ boxR)
    (boxIopen : IsOpen boxI) (boxIbase : Blueprint.complexify (Fin.append b u) ∈ boxI) :
    ∃ N₂ : Set (Space (n + q)), IsOpen N₂ ∧ Fin.append b u ∈ N₂ ∧
      ∀ {N₁ : Set (Space n)} {jets₂ : ℕ} {ρ : ℝ},
      X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ → ∃ jets : ℕ,
      ∀ (Q : PacketRequest m (n + q) k (Fin.append b u))
      {sideR back leadR : ℝ} {join : Fin m → ℝ},
      JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back join jetsR boxR leadR →
      ∀ {sideI leadI β : ℝ} {ceiling : Fin m → ℝ},
      WindowInsideSideIn W.chart mark order power weight₀ power₀ outer ceiling sideI leadI jetsI β boxI →
      back ≤ step → leadI ≤ step → leadR < span → leadI < span →
      ∀ (R : PacketRequest m n k b),
      R.backstep + reserve < Q.backstep → R.backstep + reserve < β →
      sideR ≤ R.minimumSideWeight → sideI ≤ R.minimumSideWeight → weight₀ ≤ R.minimumSideWeight →
      (∀ j, R.maximumJoinEpsilon j ≤ join j) → (∀ j, 4 * R.maximumJoinEpsilon j ≤ ceiling j) →
      ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (P : PreparedBeforeData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → P.reference.InAngularRooms →
      (∀ i, (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      (∀ i sign (j : Fin m), j.val + 1 = m →
        ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) →
      ∀ E : ℝ, 0 ≤ E → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            far.Ready (A.test i).path z.re → BranchColumn W.chart room B N₁ (A.test i) z.re →
            Fin.append ((A.test i).ordinary.real_reference z.re) (B.value (packetRealSourcePath (A.test i) z.re)) ∈ N₂ →
            ∀ v : ComplexSpace q, ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤
                E * |z.im| ^ (J + 3) →
              (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
              (∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw sign ⟨j.castSucc, 0⟩)
                  (mark (A.test i).path.freeLog sign j) (ordinaryGraphInput ((A.test i).input z) v),
                BandRead (S.tuple.core c) Q M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
                (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                    signedHeight sign z →
                  BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))
                    (mark (A.test i).path.freeLog) r ∧ OwnSeam W.chart (S.tuple.core c) Q M p (mark (A.test i).path.freeLog) r)) ∧
              ((A.test i).geometry.sidePower ≤ outer →
                InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                  (ordinaryGraphInput ((A.test i).input z) v)) := by
  obtain ⟨N₂, opened, germ, select⟩ := exists_preparedWindowBranchReadsForClass_withReference
    (mark := mark) (power := power) (weight₀ := weight₀) (power₀ := power₀) (outer := outer)
    X anchors room B orders shape boxRopen boxRbase boxIopen boxIbase
  refine ⟨N₂, opened, germ, fun branch => ?_⟩
  obtain ⟨jets, read⟩ := select jetsR jetsI span0 step0 enough branch
  refine ⟨jets, ?_⟩
  intro Q sideR back leadR join reads sideI leadI β ceiling inside backStep sideStep spanR spanI
    R shortR shortI weightR weightI weightBase joinsR joinsI ι A nonnegative prepared
  exact read Q reads inside backStep sideStep spanR spanI R shortR shortI weightR weightI weightBase joinsR joinsI
    A prepared.toPreparedReferenceData

/-- Fix the real neighborhood before the jet orders and leads. The
branch position uses only the identifying order of the square. -/
theorem exists_preparedWindowBranchPointReadsForClass_withReference {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    (shape : LeftSlack.BlockShape F) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {boxR boxI : Set (ComplexSpace (n + q))}
    (boxRopen : IsOpen boxR) (boxRbase : Blueprint.complexify (Fin.append b u) ∈ boxR)
    (boxIopen : IsOpen boxI) (boxIbase : Blueprint.complexify (Fin.append b u) ∈ boxI) :
    ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧
      ∀ (jetsR jetsI : ℕ) {reserve span step : ℝ}, 0 < span → 0 ≤ step → span + step + 1 < reserve →
      ∃ jets : ℕ,
    ∀ (Q : PacketRequest m (n + q) k (Fin.append b u))
      {sideR back leadR : ℝ} {join : Fin m → ℝ},
      JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back join jetsR boxR leadR →
      ∀ {sideI leadI β : ℝ} {ceiling : Fin m → ℝ},
      WindowInsideSideIn W.chart mark order power weight₀ power₀ outer ceiling sideI leadI jetsI β boxI →
      back ≤ step → leadI ≤ step → leadR < span → leadI < span →
      ∀ (R : PacketRequest m n k b),
      R.backstep + reserve < Q.backstep → R.backstep + reserve < β →
      sideR ≤ R.minimumSideWeight → sideI ≤ R.minimumSideWeight → weight₀ ≤ R.minimumSideWeight →
      (∀ j, R.maximumJoinEpsilon j ≤ join j) → (∀ j, 4 * R.maximumJoinEpsilon j ≤ ceiling j) →
      ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (P : PreparedReferenceData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → P.reference.InAngularRooms →
      (∀ i, (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      (∀ i sign (j : Fin m), j.val + 1 = m →
        ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) →
      ∀ E : ℝ, 0 ≤ E → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep ≤ z.re →
              BranchColumn W.chart room B V (A.test i) z.re →
              ∀ v : ComplexSpace q, ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                  W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                    (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
                (∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw sign ⟨j.castSucc, 0⟩)
                    (mark (A.test i).path.freeLog sign j) (ordinaryGraphInput ((A.test i).input z) v),
                  BandRead (S.tuple.core c) Q M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
                  (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                      signedHeight sign z →
                    BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))
                      (mark (A.test i).path.freeLog) r ∧ OwnSeam W.chart (S.tuple.core c) Q M p (mark (A.test i).path.freeLog) r)) ∧
                (weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
                  InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                    (ordinaryGraphInput ((A.test i).input z) v)) := by
  obtain ⟨N₂, openN₂, baseN₂, prepare⟩ :=
    exists_preparedWindowBranchReadsForClass_withReference (mark := mark) (power := power) (weight₀ := weight₀)
      (power₀ := power₀) (outer := outer) X anchors room B orders
      shape boxRopen boxRbase boxIopen boxIbase
  obtain ⟨δ, δ0, box⟩ := Metric.isOpen_iff.mp openN₂ _ baseN₂
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨N₁, jetsB, openN₁, baseN₁, branch⟩ :=
    X.square.branchTestJets X.reads anchors X.level_nonneg region room B (J + 2) δ0
  refine ⟨N₁ ∩ Metric.ball b δ, openN₁.inter Metric.isOpen_ball, ⟨baseN₁, Metric.mem_ball_self δ0⟩, ?_⟩
  intro jetsR jetsI reserve span step span0 step0 enough
  obtain ⟨jetsT, trialReads⟩ := prepare jetsR jetsI span0 step0 enough branch
  refine ⟨max jetsB jetsT, ?_⟩
  intro Q sideR back leadR join reads sideI leadI β ceiling inside backStep sideStep spanR spanI
    R shortR shortI weightR weightI weightBase joinsR joinsI ι A nonnegative P jet taylor tuned control angular sidePower inner less powers terminal E E0
  obtain ⟨_, farB, _, commonB, estimate⟩ :=
    branch A ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) tuned
  obtain ⟨M, p, M0, p0, read⟩ :=
    trialReads Q reads inside backStep sideStep spanR spanI R shortR shortI weightR weightI weightBase joinsR joinsI A P ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor) tuned control angular sidePower inner less powers terminal E E0
  refine ⟨M, p, M0, p0, fun weight ε ε0 => ?_⟩
  obtain ⟨far, common, read⟩ := read weight ε ε0
  refine ⟨⟨farB.comparisons ++ far.comparisons⟩, commonB.append common, ?_⟩
  intro i sign j z usable upward ready _ column v close
  have past := (A.test i).cut_lt_re_of_mem_room usable.1
  have readyB : farB.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
  have readyTrial : far.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_right _ he)
  let x := (A.test i).ordinary.real_reference z.re
  let y := B.value (packetRealSourcePath (A.test i) z.re)
  have closeX : ‖x - b‖ < δ := mem_ball_iff_norm.mp column.near.2
  have closeY : ‖y - u‖ < δ := (estimate i z.re past readyB column.near.1 column.source).1
  have difference : Fin.append x y - Fin.append b u = Fin.append (x - b) (y - u) := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
      simp only [Pi.sub_apply, Fin.append_left, Fin.append_right]
  have target : Fin.append x y ∈ N₂ := box (mem_ball_iff_norm.mpr (by
    rw [difference]
    exact (Hilbert16.EliminationNumerics.norm_append_le _ _).trans_lt (max_lt closeX closeY)))
  obtain ⟨marks, all, sided⟩ := read i sign j z usable upward readyTrial
    ⟨column.near.1, column.source, column.frame⟩ target v close
  exact ⟨marks, all, fun _ => sided⟩

/-- Read the same explicit reference of the prepared family. -/
theorem exists_preparedWindowBranchPointReadsForClass {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    (shape : LeftSlack.BlockShape F) {reserve span step : ℝ}
    (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {jetsR jetsI : ℕ} {boxR boxI : Set (ComplexSpace (n + q))}
    (boxRopen : IsOpen boxR) (boxRbase : Blueprint.complexify (Fin.append b u) ∈ boxR)
    (boxIopen : IsOpen boxI) (boxIbase : Blueprint.complexify (Fin.append b u) ∈ boxI) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
    ∀ (Q : PacketRequest m (n + q) k (Fin.append b u))
      {sideR back leadR : ℝ} {join : Fin m → ℝ},
      JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back join jetsR boxR leadR →
      ∀ {sideI leadI β : ℝ} {ceiling : Fin m → ℝ},
      WindowInsideSideIn W.chart mark order power weight₀ power₀ outer ceiling sideI leadI jetsI β boxI →
      back ≤ step → leadI ≤ step → leadR < span → leadI < span →
      ∀ (R : PacketRequest m n k b),
      R.backstep + reserve < Q.backstep → R.backstep + reserve < β →
      sideR ≤ R.minimumSideWeight → sideI ≤ R.minimumSideWeight → weight₀ ≤ R.minimumSideWeight →
      (∀ j, R.maximumJoinEpsilon j ≤ join j) → (∀ j, 4 * R.maximumJoinEpsilon j ≤ ceiling j) →
      ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
      (P : PreparedBeforeData A reserve nonnegative),
      jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) → P.reference.InAngularRooms →
      (∀ i, (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      (∀ i sign (j : Fin m), j.val + 1 = m →
        ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) →
      ∀ E : ℝ, 0 ≤ E → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep ≤ z.re →
              BranchColumn W.chart room B V (A.test i) z.re →
              ∀ v : ComplexSpace q, ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                  W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                    (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
                (∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw sign ⟨j.castSucc, 0⟩)
                    (mark (A.test i).path.freeLog sign j) (ordinaryGraphInput ((A.test i).input z) v),
                  BandRead (S.tuple.core c) Q M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
                  (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                      signedHeight sign z →
                    BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))
                      (mark (A.test i).path.freeLog) r ∧ OwnSeam W.chart (S.tuple.core c) Q M p (mark (A.test i).path.freeLog) r)) ∧
                (weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
                  InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                    (ordinaryGraphInput ((A.test i).input z) v)) := by
  obtain ⟨V, opened, germ, atClass⟩ := exists_preparedWindowBranchPointReadsForClass_withReference
    (mark := mark) (power := power) (weight₀ := weight₀) (power₀ := power₀) (outer := outer)
    X anchors room B orders shape boxRopen boxRbase boxIopen boxIbase
  obtain ⟨jets, read⟩ := atClass jetsR jetsI span0 step0 enough
  refine ⟨V, jets, opened, germ, ?_⟩
  intro Q sideR back leadR join reads sideI leadI β ceiling inside backStep sideStep spanR spanI
    R shortR shortI weightR weightI weightBase joinsR joinsI ι A nonnegative prepared
  exact read Q reads inside backStep sideStep spanR spanI R shortR shortI weightR weightI weightBase joinsR joinsI
    A prepared.toPreparedReferenceData

#print axioms exists_preparedWindowBranchReadsForClass_withReference
#print axioms exists_preparedWindowBranchReadsForClass
#print axioms exists_preparedWindowBranchPointReadsForClass_withReference
#print axioms exists_preparedWindowBranchPointReadsForClass

end Hilbert16.CleanRoom
