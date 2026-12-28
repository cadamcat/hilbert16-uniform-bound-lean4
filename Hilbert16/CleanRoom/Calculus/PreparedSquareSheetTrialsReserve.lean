import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.EnteringPreparedTargets
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceWindowTrials
import Hilbert16.CleanRoom.Calculus.PreparedServedTargetsReserve
import Hilbert16.CleanRoom.Calculus.SheetWindowTargets
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared ordinary trials through a square's Taylor ball

One served family reads every target in the prescribed ball over
each ready band point. Its real tests have the branch's ordinary
input at the target column. The strips come from the earlier
interval of the same reference family.
Source: `03-separation.tex:91–147`;
`04-calculus.tex:34–77,795–855,889–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart S.context} {X : WideSquare S V.toWideChart}
  {O : PacketRequest m (n + q) k (Fin.append b u)} {near room : Set (ComplexSpace (n + q))}
  {depth : RayDepth V.chart} {order jets J jets₂ : ℕ} {U : Set (Space n)}
  {side lead inner step reserve ρ ρ₀ radius : ℝ} {nonnegative : 0 ≤ reserve}

/-- At the earlier cut, a fitted ordinary probe serves the Taylor
ball at each ready marked root whose real centre is in its smaller part.
The entire interpolation lies in the closure of the probe's larger part.
Source: `04-calculus.tex:42–77,795–855,889–939`. -/
theorem exists_reserved_square_sheetTrials_onRoom (anchors : PacketRegimeWitness C₀)
    (room₀ : CoreRoom X.square) (branch : RealOrdinaryBranch room₀.problem)
    (branchJets : X.square.BranchTestJetsIn room₀ branch (J + 2) U jets₂ ρ₀)
    (shape : LeftSlack.BlockShape F) (orders : order ≤ J) (step0 : 0 ≤ step)
    {oldReserve : ℝ} (old0 : 0 ≤ oldReserve) (enough : step + oldReserve + 4 ≤ reserve) (less : inner < V.power)
    (probe : OrdinaryRoom (n + q) (Fin.append b u)) :
    ∃ demand : ℕ, demand = max jets₂ (J + 2) ∧ ∀ {O : PacketRequest m (n + q) k (Fin.append b u)} {side lead sideFloor : ℝ},
      (fitBack : O.Refines ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0))) →
      WindowServesRoomsAt V.chart V.mark order V.power near depth jets
        ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) side lead → lead ≤ step →
      closure probe.larger ⊆
        ((room ∩ near) ∩ (O.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
      (D : PreparedReferenceData A reserve nonnegative),
      demand ≤ R.jetOrder → demand ≤ R.taylorOrder → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
      side ≤ R.minimumSideWeight → (∀ j, 4 * R.maximumJoinEpsilon j ≤ O.maximumJoinEpsilon j) →
      R.backstep ≤ O.backstep → D.reference.InAngularRooms →
      (∀ i, (D.reference.test i).geometry.sidePower ≤ inner) →
      (∀ i, (A.test i).path = (D.reference.test i).path) →
      (∀ i sign p t,
        ((A.test i).geometry.room sign p).good t - ((A.test i).geometry.room sign p).collarWidth t =
        ((D.reference.test i).geometry.room sign p).good t - ((D.reference.test i).geometry.room sign p).collarWidth t) →
      (∀ i, TunedFreeRules (A.test i).path) → Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
      ∀ H₀ : RateThreshold m, CommonFar A H₀ →
      ∀ C : ℝ, 0 ≤ C →
      ∃ (H : RateThreshold m) (ν : Type) (member : ν → ι) (Y : WindowFrameTrials V.chart room order (A.reindex member))
        (S : WindowFrameServing V.chart V.mark V.power O Y)
        (Z : WindowFrameTrials V.chart room order (D.reference.reindex member))
        (long : WindowFrameServing V.chart V.mark V.power
          ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) Z),
        CommonFar A H ∧ FloorAfterStarts long.actual ∧ S.actual = long.actual.weaken fitBack rfl ∧
        (∀ a, Z.sign a = Y.sign a ∧ Z.band a = Y.band a ∧ Z.point a = Y.point a ∧ Z.input a = Y.input a) ∧
        Z.box ⊆ closure probe.larger ∧
        (∀ a, (long.actual.test a).geometry.commonStart = (S.actual.test a).geometry.commonStart - oldReserve) ∧
        Y.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ ∧
        (∀ a, Y.point a ∈ usablePacketBand (A.test (member a)) (Y.sign a) (Y.band a) ∧
          0 < signedHeight (Y.sign a) (Y.point a) ∧ H₀.Ready (A.test (member a)).path (Y.point a).re) ∧
        (∀ a, Y.tests.reference a (Y.point a).re =
          Fin.append ((A.test (member a)).ordinary.real_reference (Y.point a).re)
            (branch.value (packetRealSourcePath (A.test (member a)) (Y.point a).re))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
          BranchColumn V.chart room₀ branch U (A.test i) z.re →
          Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re) (branch.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller →
          ∀ v : ComplexSpace q, ‖v - branchTaylor branch.value (A.test i) (J + 2) z‖ ≤ C * |z.im| ^ (J + 3) →
            ∃ a, member a = i ∧ Y.sign a = sign ∧ Y.band a = j ∧ Y.point a = z ∧
              Y.input a = ordinaryGraphInput ((A.test i).input z) v := by
  obtain ⟨demand, fixed, select⟩ := exists_sheetWindowTrialTargets_with_curve (order := order) X anchors room₀ branch branchJets
  refine ⟨demand, fixed, fun {O side lead sideFloor} fitBack service stepLead fit {R ι} A D orderJ orderT jet taylor weight joins backstep angular powers paths edge tuned control H₀ c₀ C C0 => ?_⟩
  let allowed : Set (Space (n + q)) := {y | Blueprint.complexify y ∈ probe.smaller}
  obtain ⟨M, E, M0, E0, make⟩ := select (N₂ := allowed) A orderJ orderT tuned control C C0
  obtain ⟨G₀, height, common₀, height0, prepare⟩ :=
    exists_prepared_entering_targets_onRoom V.toWideChart anchors.flag_saturated D shape
      (near := room)
      (step := step + oldReserve + 1) (show 0 < step + oldReserve + 1 by linarith)
      (show (step + oldReserve + 1) + 1 < reserve by linarith)
      probe (fun z hz => ⟨(fit hz).1.1.1, (fit hz).2⟩) orders M0 E0
  let both : RateThreshold m := ⟨G₀.comparisons ++ H₀.comparisons⟩
  obtain ⟨far, κ, data, _, common, slow, low, ready, _, curves, targets⟩ := make height height0 both (common₀.append c₀)
  have gates (a : κ) := (RateThreshold.ready_append G₀ H₀).mp (ready a)
  obtain ⟨trials, _⟩ := prepare data (fun a => (gates a).1) data.value low slow
  obtain ⟨G₁, common₁, ν, pick, Y, served, Z, long, floor, cut, same, longBox, starts, sameBox, input, places, reference, cover⟩ :=
    trials.exists_reserved_targets (near' := room) old0 fitBack service weight joins jet taylor backstep angular shape less powers
      probe.larger_compact_closure (fun y hy => (fit hy).1.1.1) (fun y hy => (fit hy).1.1.2)
      (fun y hy => (fit hy).1.2.1)
      step0 stepLead enough paths edge
  let H : RateThreshold m := ⟨far.comparisons ++ G₁.comparisons⟩
  refine ⟨H, ν, data.member ∘ pick, Y, served, Z, long, common.append common₁, floor, cut, same, ?_, starts, ?_, ?_, ?_, ?_⟩
  · simpa only [longBox, sameBox] using (subset_rfl : closure probe.larger ⊆ closure probe.larger)
  · rw [sameBox]
    exact fun y hy => (fit hy).1.2.2
  · intro a
    rw [(places a).1, (places a).2.1, (places a).2.2]
    exact ⟨data.usable (pick a), data.upward (pick a), (gates (pick a)).2⟩
  · intro a
    rw [(places a).2.2, reference a, curves]
    rfl
  · intro i sign j z usable high readyZ source centre v close
    obtain ⟨hfar, hG₁⟩ := (RateThreshold.ready_append far G₁).mp readyZ
    obtain ⟨a, member, side, band, point, value, _⟩ := targets i sign j z usable high hfar source centre v v close close
    have read : G₁.Ready (A.test (data.member a)).path (data.point a).re := by rwa [member, point]
    obtain ⟨e, he⟩ := cover a read
    have hit := input e
    rw [he, member, point, value] at hit
    have atInput : ordinaryGraphInput ((A.test i).input z) v =
        Fin.append (Fin.append ((A.test i).ordinary.value z) v) (fun l => Complex.exp ((A.test i).path.freeLog z l)) := by
      simp only [ordinaryGraphInput, PacketTest.input, Fin.append_left, Fin.append_right]
    exact ⟨e, by simpa only [Function.comp_apply, he] using member,
      (places e).1.trans (by simpa only [he] using side), (places e).2.1.trans (by simpa only [he] using band),
      (places e).2.2.trans (by simpa only [he] using point), hit.trans atInput.symm⟩

/-- First fix the identifying order. For every admitted family and
each finite Taylor error bound, the prepared targets give one served
ordinary family, with a trial at each of the marked inputs of the
square below the side. -/
theorem exists_reserved_square_sheetTrials (anchors : PacketRegimeWitness C₀)
    (room₀ : CoreRoom X.square) (branch : RealOrdinaryBranch room₀.problem)
    (branchJets : X.square.BranchTestJetsIn room₀ branch (J + 2) U jets₂ ρ₀)
    (shape : LeftSlack.BlockShape F) (orders : order ≤ J) (step0 : 0 ≤ step)
    {oldReserve : ℝ} (old0 : 0 ≤ oldReserve) (enough : step + oldReserve + 4 ≤ reserve) (less : inner < V.power) (radius0 : 0 < radius) :
    ∃ demand : ℕ, demand = max jets₂ (J + 2) ∧ ∀ {O : PacketRequest m (n + q) k (Fin.append b u)} {side lead sideFloor : ℝ},
      (fitBack : O.Refines ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0))) →
      WindowServesRoomsAt V.chart V.mark order V.power near depth jets
        ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) side lead → lead ≤ step →
      ball (Blueprint.complexify (Fin.append b u)) radius ⊆
        ((room ∩ near) ∩ (O.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
      (D : PreparedReferenceData A reserve nonnegative),
      demand ≤ R.jetOrder → demand ≤ R.taylorOrder → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
      side ≤ R.minimumSideWeight → (∀ j, 4 * R.maximumJoinEpsilon j ≤ O.maximumJoinEpsilon j) →
      R.backstep ≤ O.backstep → D.reference.InAngularRooms →
      (∀ i, (D.reference.test i).geometry.sidePower ≤ inner) →
      (∀ i, (A.test i).path = (D.reference.test i).path) →
      (∀ i sign p t,
        ((A.test i).geometry.room sign p).good t - ((A.test i).geometry.room sign p).collarWidth t =
        ((D.reference.test i).geometry.room sign p).good t - ((D.reference.test i).geometry.room sign p).collarWidth t) →
      (∀ i, TunedFreeRules (A.test i).path) → Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
      ∀ H₀ : RateThreshold m, CommonFar A H₀ →
      ∀ C : ℝ, 0 ≤ C →
      ∃ (H : RateThreshold m) (ν : Type) (member : ν → ι) (Y : WindowFrameTrials V.chart room order (A.reindex member))
        (S : WindowFrameServing V.chart V.mark V.power O Y)
        (Z : WindowFrameTrials V.chart room order (D.reference.reindex member))
        (long : WindowFrameServing V.chart V.mark V.power
          ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) Z),
        CommonFar A H ∧ FloorAfterStarts long.actual ∧ S.actual = long.actual.weaken fitBack rfl ∧
        (∀ a, Z.sign a = Y.sign a ∧ Z.band a = Y.band a ∧ Z.point a = Y.point a ∧ Z.input a = Y.input a) ∧
        Z.box ⊆ ball (Blueprint.complexify (Fin.append b u)) radius ∧
        (∀ a, (long.actual.test a).geometry.commonStart = (S.actual.test a).geometry.commonStart - oldReserve) ∧
        Y.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ ∧
        (∀ a, Y.point a ∈ usablePacketBand (A.test (member a)) (Y.sign a) (Y.band a) ∧
          0 < signedHeight (Y.sign a) (Y.point a) ∧ H₀.Ready (A.test (member a)).path (Y.point a).re) ∧
        (∀ a, Y.tests.reference a (Y.point a).re =
          Fin.append ((A.test (member a)).ordinary.real_reference (Y.point a).re)
            (branch.value (packetRealSourcePath (A.test (member a)) (Y.point a).re))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
          BranchColumn V.chart room₀ branch U (A.test i) z.re →
          Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re) (branch.value (packetRealSourcePath (A.test i) z.re))) ∈
            ball (Blueprint.complexify (Fin.append b u)) (radius / 3) →
          ∀ v : ComplexSpace q, ‖v - branchTaylor branch.value (A.test i) (J + 2) z‖ ≤ C * |z.im| ^ (J + 3) →
            ∃ a, member a = i ∧ Y.sign a = sign ∧ Y.band a = j ∧ Y.point a = z ∧
              Y.input a = ordinaryGraphInput ((A.test i).input z) v := by
  have small : 0 < radius / 3 := by linarith
  let probe := concentricRoom (Fin.append b u) small
  have boxed : closure probe.larger ⊆ closedBall (Blueprint.complexify (Fin.append b u)) (2 * (radius / 3)) :=
    closure_ball_subset_closedBall
  have inside : closure probe.larger ⊆ ball (Blueprint.complexify (Fin.append b u)) radius :=
    boxed.trans (closedBall_subset_ball (by linarith))
  obtain ⟨demand, fixed, choose⟩ := exists_reserved_square_sheetTrials_onRoom
    (room := room) (near := near) (depth := depth) (jets := jets) (ρ := ρ) (nonnegative := nonnegative)
    anchors room₀ branch branchJets shape orders step0 old0 enough less probe
  refine ⟨demand, fixed, ?_⟩
  intro O side lead sideFloor fitBack service stepLead fit R ι A D orderJ orderT jet taylor weight joins backstep
    angular powers paths edge tuned control H₀ c₀ C C0
  obtain ⟨H, ν, member, Y, served, Z, long, common, floor, cut, same, longBox, starts, box, trialAt, column, covers⟩ :=
    choose fitBack service stepLead (inside.trans fit) A D orderJ orderT jet taylor weight joins backstep
      angular powers paths edge tuned control H₀ c₀ C C0
  exact ⟨H, ν, member, Y, served, Z, long, common, floor, cut, same, longBox.trans inside, starts,
    box, trialAt, column, covers⟩

#print axioms exists_reserved_square_sheetTrials_onRoom
#print axioms exists_reserved_square_sheetTrials

end Hilbert16.CleanRoom
