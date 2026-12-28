import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRealReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.HolomorphicDetermination
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RealIndependentJets
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.RealSquareAngularRead
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The real square equation at far real points

The angular laws of the old equations bound the real derivatives of the square equation at every far
real point of a family of strip tests. The unknown coordinates of the point are ordinary coordinates
of the old chart. One common threshold serves all equations and all derivatives of a finite order,
and the value of the equation is close to its limiting value.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

section Rays

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {gap : ℝ}

/-- The points of a served ray beyond a common threshold of the given family are targets of the served
family. Source: `04-calculus.tex:46–77`. -/
theorem RealRays.targets {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) {late : RateThreshold m} (common : CommonFar S.actual late) :
    ∃ late' : RateThreshold m, CommonFar A late' ∧ ∀ a, late'.Ready (A.test a.member).path a.time →
      ForwardTarget S.actual late a (a.time : ℂ) := by
  classical
  have ownCommon : CommonFar S.actual ⟨S.actual.threshold.comparisons.filter
      (fun e => decide (RateGapExpression e.1))⟩ :=
    fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨late', commonLate', pays⟩ := S.levels _ (common.append ownCommon)
  refine ⟨late', commonLate', fun a ready => ?_⟩
  obtain ⟨here, own⟩ := (RateThreshold.ready_append late _).mp (pays a ready)
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.ofReal_re]
    exact (S.actual.test a).geometry_backstep.symm.le.trans (S.before a).le
  · rw [Complex.ofReal_re]
    exact fun e he shape => own e (List.mem_filter.mpr ⟨he, decide_eq_true shape⟩)
  · rw [Complex.ofReal_re]
    exact here

/-- The free logarithms of a served ray are those of the given member. -/
theorem RealRays.free_reference {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) (a : RealPoint C A O far gap) (l : Fin k) :
    (S.actual.test a).path.referenceLog (F.freeNode l) a.time =
      (A.test a.member).path.referenceLog (F.freeNode l) a.time := by
  have here : (S.actual.test a).path.start < a.time :=
    (S.actual.test a).geometry.path_start.trans_lt (S.before a)
  have there : (A.test a.member).path.start < a.time :=
    ((A.test a.member).path_backstep.trans a.cut).trans_lt a.before
  rw [FreePath.free_agreement _ l _ here, FreePath.free_agreement _ l _ there, S.free_log]

end Rays

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The estimates of the real square equation at one real point: the point lies in the common room, the
value is close to the limiting equations, the derivatives in the ordinary and unknown directions are
bounded, and a derivative in a free direction is smaller than a power of the earliest free scale.
Source: `04-calculus.tex:540–605,675–687`. -/
structure SquareRealRead (S : RealSquarePacketSystem P) (d : ℕ) (M weight ε : ℝ) (z : Space ((n + k) + q))
    (logs : Fin k → ℝ) (x : ComplexSpace (n + q)) : Prop where
  room : z ∈ squareRealDomain S
  value : ∀ c, ‖(S.equation z c : ℂ) - ((P.equation c).coefficient true 0).value x‖ ≤ ε
  ordinary : ∀ a ≤ d, ∀ word : Fin a → Fin ((n + k) + q), (∀ j, word j ∉ range (timePacketFreeSlots n k q)) →
    ‖iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j))‖ ≤ M
  free : ∀ a ≤ d, ∀ (word : Fin a → Fin ((n + k) + q)) l, (∃ j, word j = timePacketFreeSlots n k q l) →
    (∀ s j, word j = timePacketFreeSlots n k q s → l ≤ s) →
    Real.exp (weight * logs l) *
      ‖iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j))‖ ≤ ε

/-- The real square equation is read at the far real points of every family of strip tests over tuned
free paths, explicit from their working starts, a lead past a lower end beyond the cut of the member, where a threshold fixed with the family is ready and from
one unit before which the free inputs stay in the room; the strips are slow from every time before their starts. The bound,
the lead and the threshold of the lower ends are fixed with the family, from the controls of the served families.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem squareRealReads (S : RealSquarePacketSystem P) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (large : 2 < power) (serves : ServesFrame S.context mark order power)
    (slow : SlowBackgrounds S.context) (anchors : PacketRegimeWitness C₀)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) S.context power mark) (d : ℕ) (step : ℝ) :
    ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), RealNeighbourhood S.context near ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep ≤ step →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ (O : StripTests (n + q) (Fin.append b u) ι) (box : Set (ComplexSpace (n + q))), IsCompact box →
          box ⊆ near → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
          (∀ back : ℝ, O.SlowAfter (fun i => O.start i - back)) →
          ∃ (start : RateThreshold m) (M : ℝ) (lead : ℝ → ℝ → ℝ), CommonFar A start ∧ 0 < M ∧
            (∀ weight ε, 0 ≤ lead weight ε) ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i (lower t : ℝ), (A.test i).workingAnchor - R₁.backstep < lower →
              O.start i ≤ lower → FreeRay S.context (A.test i).path (lower - 1) → start.Ready (A.test i).path lower →
              lower + lead weight ε < t → far.Ready (A.test i).path t →
              ∀ z : Space ((n + k) + q),
                squareRealProjection n k q z = freePathInput (A.test i).path (O.reference i) t →
                SquareRealRead S d M weight ε z (fun l => (A.test i).path.referenceLog (F.freeNode l) t)
                  (complexify (O.reference i t)) := by
  classical
  have rays := ServesFrame.startingRays large serves slow anchors
  -- the finite request and the working request of every equation
  let base : PacketRequest m (n + q) k (Fin.append b u) :=
    { (ExactZeroCharts.packet_request_nonempty m (n + q) k (Fin.append b u)).some with
      maximumJoinEpsilon := fun _ => 1
      maximumJoinEpsilon_positive := fun _ => one_pos
      backstep := max step 0 + 1
      backstep_positive := by positivity
      ordinaryDomainRequirements := [] }
  let R := squareRealJetDemand base d
  have germ : OrdinaryRequirementsAtGerm R := fun U hU => absurd hU (List.not_mem_nil)
  -- the working requests below the ceilings of the service at the bounds of their orders
  have requests (c : Fin q) := (laws c).realReads R germ
  choose bound first using requests
  have pick (c : Fin q) := first c (serves.ceiling (bound c)) (serves.ceiling_positive (bound c))
  choose datum prepared jet taylor back refines carrier reads using pick
  let W (c : Fin q) := ((datum c).plan (prepared c)).working
  let reserve (c : Fin q) := (datum c).familyReserve (prepared c)
  have reserve0 (c : Fin q) : 0 ≤ reserve c := (datum c).familyReserve_nonnegative (prepared c)
  let reference (c : Fin q) := (W c).familyAdmission (reserve c) (reserve0 c)
  have cutReference (c : Fin q) : (W c).Refines (reference c) :=
    (W c).refines_familyAdmission (reserve0 c)
  have frames (c : Fin q) := rays (bound c) (reference c) (jet c) (taylor c) fun j =>
    ((refines c).2.2.2.2.2.1 j).trans (min_le_right _ _)
  choose nearOf jetsOf gapOf neighbourhood gap0 serve using frames
  have wide (c : Fin q) : step < (W c).backstep := by
    have h : R.backstep ≤ (W c).backstep := back c
    have : R.backstep = max step 0 + 1 := rfl
    linarith [le_max_left step 0]
  let own (c : Fin q) : Set (ComplexSpace (n + q)) := {z | (fun j => (z j).re) ∈ (S.tuple.core c).ordinaryDomain}
  let whole : Set (ComplexSpace (n + q)) := {z | (fun j => (z j).re) ∈ S.context.ordinaryDomain}
  have ownRoom (c : Fin q) := realPart_neighbourhood (S.tuple.core c).ordinaryDomain_open (S.tuple.core c).ordinary_contains
  have wholeRoom := realPart_neighbourhood S.context.ordinaryDomain_open S.context.ordinary_contains
  let near := whole ∩ ⋂ c, (nearOf c ∩ ((W c).ordinary.larger ∩ own c))
  have nearOpen : IsOpen near := wholeRoom.1.inter (isOpen_iInter_of_finite fun c =>
    (neighbourhood c).opened.inter ((W c).ordinary.larger_open.inter (ownRoom c).1))
  have nearPoint : complexify (Fin.append b u) ∈ near := by
    refine ⟨wholeRoom.2.1, mem_iInter.mpr fun c => ⟨(neighbourhood c).contains, ?_, (ownRoom c).2.1⟩⟩
    exact (W c).ordinary.closure_inside (subset_closure (W c).ordinary.contains_germ)
  let jets := ∑ c, jetsOf c
  have jetsLe (c : Fin q) : jetsOf c ≤ jets := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  refine ⟨near, jets, ⟨nearOpen, nearPoint, fun x hx => wholeRoom.2.2 x hx.1⟩, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder back tuned explicit O box compact fit range slowO
  have flat : O.SlowAfter O.start := (slowO 0).later fun i => (sub_zero _).le
  have fitOf (c : Fin q) : box ⊆ nearOf c ∩ ((W c).ordinary.larger ∩ own c) := fun x hx =>
    mem_iInter.mp (fit hx).2 c
  have served (c : Fin q) := serve c A ((jetsLe c).trans jetOrder) ((jetsLe c).trans taylorOrder)
    (back.trans_lt ((wide c).trans_le (le_add_of_nonneg_right (reserve0 c))))
    explicit O box compact (fun x hx => (fitOf c hx).1) (fun x hx => (fitOf c hx).2.1) range flat
  choose far commonFar V carriedV starts using served
  -- the consecutive floor on the served rays is read from one threshold on the members
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  have floorReads (c : Fin q) : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ (a : RealPoint S.context A O (far c) (gapOf c)) (v : ℝ), ((V c).actual.test a).geometry.commonStart < v →
        (A.test a.member).geometry.commonStart < v → H.Ready (A.test a.member).path v →
        (LeftSlack.consecutiveFloor m).Ready ((V c).actual.test a).path v := by
    have boundA (a : RealPoint S.context A O (far c) (gapOf c)) (u : ℝ) (j : Fin m)
        (past : ((A.reindex (RealPoint.member : RealPoint S.context A O (far c) (gapOf c) → ι)).test a).geometry.commonStart
          < u) :
        |((A.reindex (RealPoint.member : RealPoint S.context A O (far c) (gapOf c) → ι)).test a).path.referenceBackground
          u j| ≤ max A.commonBound (V c).actual.commonBound := by
      change (A.test a.member).geometry.commonStart < u at past
      rw [(A.test a.member).geometry_backstep] at past
      have h := reference_jet_le A a.member past j (a := 0) (Nat.zero_le _)
      change ‖((A.test a.member).path.referenceBackground u j : ℂ)‖ ≤ A.commonBound at h
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    have boundS (a : RealPoint S.context A O (far c) (gapOf c)) (u : ℝ) (j : Fin m)
        (past : ((V c).actual.test a).geometry.commonStart < u) :
        |((V c).actual.test a).path.referenceBackground u j| ≤ max A.commonBound (V c).actual.commonBound := by
      rw [((V c).actual.test a).geometry_backstep] at past
      have h := reference_jet_le (V c).actual a past j (a := 0) (Nat.zero_le _)
      change ‖(((V c).actual.test a).path.referenceBackground u j : ℂ)‖ ≤ (V c).actual.commonBound at h
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      exact h.trans (le_max_right _ _)
    obtain ⟨H, common, reads⟩ := LeftSlack.far_reads
      (A := A.reindex (RealPoint.member : RealPoint S.context A O (far c) (gapOf c) → ι)) (A' := (V c).actual) shape
      (V c).free_log boundA boundS (LeftSlack.consecutiveFloor m) LeftSlack.consecutiveFloor_rateGap
    exact ⟨H, common, fun a v pastS pastA ready => reads a v pastA pastS ready⟩
  choose floorH commonFloorH floorS using floorReads
  have readyRays (c : Fin q) := CommonFar.exists_readyRay A (commonFloorH c)
  choose ray commonRay rayReady using readyRays
  -- the served rays at the points where the ray of the floor is ready a history before them
  let farR (c : Fin q) : RateThreshold m := ⟨(far c).comparisons ++ (ray c).comparisons⟩
  have lessR (c : Fin q) : ∀ e ∈ (far c).comparisons, e ∈ (farR c).comparisons :=
    fun e he => List.mem_append_left _ he
  let V' (c : Fin q) := (V c).weaken (lessR c)
  have carriedV' (c : Fin q) : ChartCarries S.context power (V' c).actual :=
    ⟨fun a => (carriedV c).tuned (RealPoint.weaken (lessR c) a),
      fun a => (carriedV c).side_power (RealPoint.weaken (lessR c) a),
      fun a => (carriedV c).references (RealPoint.weaken (lessR c) a), (V' c).taylor⟩
  have floor (c : Fin q) : FloorAfterStarts (V' c).actual := fun a v past => by
    have started : a.lower ≤ ((V c).actual.test (RealPoint.weaken (lessR c) a)).geometry.commonStart :=
      (V c).started (RealPoint.weaken (lessR c) a)
    change ((V c).actual.test (RealPoint.weaken (lessR c) a)).geometry.commonStart < v at past
    have early : (ray c).Ready (A.test a.member).path (a.lower - gapOf c) :=
      fun e he => a.early_ready e (List.mem_append_right _ he)
    have cutLt := a.early_cut
    have gapNonneg := gap0 c
    refine floorS c (RealPoint.weaken (lessR c) a) v past ?_
      (rayReady c a.member _ a.early_cut early v (by linarith))
    change (A.test a.member).geometry.commonStart < v
    rw [(A.test a.member).geometry_backstep]
    linarith
  let reading (c : Fin q) := (V' c).actual.weaken (cutReference c) rfl
  have held (c : Fin q) : (datum c).carrier.Carries (V' c).actual := (carrier c).carries (carriedV' c)
  have cutLater (c : Fin q) (a : RealPoint S.context A O (farR c) (gapOf c)) :
      ((V' c).actual.test a).workingAnchor - (reference c).backstep ≤
        ((reading c).test a).workingAnchor - (W c).backstep :=
    sub_le_sub_left (le_add_of_nonneg_right (reserve0 c)) _
  have hasControls (c : Fin q) : ∃ cs : FamilyControls m, (V' c).actual.WithinControls cs :=
    Hilbert16.Blueprint.ControlledPacketTests.exists_controls (V' c).angular
      ((V' c).slowForward (slowO 1) fun _ => sub_le_self _ zero_le_one) ((V' c).explicitAll explicit) (floor c)
      (V' c).buffers (V' c).taylor
  choose controls within using hasControls
  choose size lead size0 lead0 readsAt using fun c => reads c (controls c)
  let seed (c : Fin q) (a : RealPoint S.context A O (farR c) (gapOf c)) :
      PacketFlagEvaluation (S.tuple.core c) ((reading c).test a) :=
    let source : PacketFlagEvaluation (S.tuple.core c) ((V' c).actual.test a) :=
      Seed.onFrame (S.tuple.background c) (S.tuple.logarithm c) ((V' c).seed a)
        (((V' c).seed a).lift true S.context.firstBand)
    JointGrowth.weakenFlag source (cutReference c)
  let G (c : Fin q) := (readsAt c (V' c).actual (seed c) (within c) (V' c).taylor (held c)
    (fun a => ((V' c).lifts a).trans (congrArg mark ((V' c).free_log a)).symm)).some
  let M := 1 + ∑ c, size c
  have boundLe (c : Fin q) : size c ≤ M := by
    have h := Finset.single_le_sum (f := fun c => size c) (fun c _ => (size0 c).le) (Finset.mem_univ c)
    dsimp only [M] at h ⊢
    linarith
  have positive : 0 < M := by
    have : 0 ≤ ∑ c, size c := Finset.sum_nonneg fun c _ => (size0 c).le
    dsimp only [M]
    linarith
  -- the lower ends are ready for the served rays, whose points sit a history after them
  let startAll : RateThreshold m := ⟨(List.finRange q).flatMap fun c => (farR c).comparisons⟩
  have commonAll : CommonFar A startAll := fun e he => by
    obtain ⟨c, _, mem⟩ := List.mem_flatMap.mp he
    exact (List.mem_append.mp mem).elim (commonFar c e) (commonRay c e)
  have useAll (c : Fin q) {P : FreePath F} {u : ℝ} (h : startAll.Ready P u) : (farR c).Ready P u :=
    fun e he => h e (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, he⟩)
  have gapLe (c : Fin q) : gapOf c ≤ ∑ c, gapOf c :=
    Finset.single_le_sum (f := fun c => gapOf c) (fun c _ => gap0 c) (Finset.mem_univ c)
  have gapSum : 0 ≤ ∑ c, gapOf c := Finset.sum_nonneg fun c _ => gap0 c
  have reserveSum : 0 ≤ ∑ c, reserve c := Finset.sum_nonneg fun c _ => reserve0 c
  refine ⟨startAll, M, fun weight ε => (1 + ∑ c, lead c weight ε) + (∑ c, gapOf c) + ∑ c, reserve c,
    commonAll, positive,
    fun weight ε => add_nonneg (add_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun c _ => lead0 c weight ε)) gapSum) reserveSum, fun weight ε hε => ?_⟩
  have thresholds (c : Fin q) := (G c).small weight ε hε
  choose late commonLate paid using thresholds
  have carried (c : Fin q) := (V' c).targets (commonLate c)
  choose late' commonLate' target using carried
  let all : RateThreshold m := ⟨(List.finRange q).flatMap fun c => (farR c).comparisons ++ (late' c).comparisons⟩
  have member (c : Fin q) {e : RateExpression m × ℝ} (he : e ∈ (farR c).comparisons ++ (late' c).comparisons) :
      e ∈ all.comparisons := List.mem_flatMap.mpr ⟨c, List.mem_finRange c, he⟩
  refine ⟨all, ?_, ?_⟩
  · intro e he
    obtain ⟨c, _, mem⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp mem with h | h
    · exact (List.mem_append.mp h).elim (commonFar c e) (commonRay c e)
    · exact commonLate' c e h
  intro i lower t cut started rayBefore readyStart leading ready z projection
  have leadLe (c : Fin q) : lead c weight ε ≤ ∑ c, lead c weight ε :=
    Finset.single_le_sum (f := fun c => lead c weight ε) (fun c _ => lead0 c weight ε) (Finset.mem_univ c)
  have sums : 0 ≤ ∑ c, lead c weight ε := Finset.sum_nonneg fun c _ => lead0 c weight ε
  have before : lower < t := by linarith
  have ray : FreeRay S.context (A.test i).path lower := fun u later => rayBefore u (by linarith)
  have history (c : Fin q) : lower + gapOf c - gapOf c = lower := add_sub_cancel_right _ _
  let a (c : Fin q) : RealPoint S.context A O (farR c) (gapOf c) := {
    member := i
    time := t
    lower := lower + gapOf c
    before := by linarith [gapLe c]
    cut := cut.le.trans (le_add_of_nonneg_right (gap0 c))
    started := started.trans (le_add_of_nonneg_right (gap0 c))
    ray := fun u later => ray u (by linarith [gap0 c])
    ready := fun e he => ready e (member c (List.mem_append_left _ he))
    early_cut := by rw [history c]; exact cut
    early_started := by rw [history c]; exact started
    early_ray := by rw [history c]; exact ray
    early_ready := by rw [history c]; exact useAll c readyStart }
  have hit (c : Fin q) := target c (a c) (fun e he => ready e (member c (List.mem_append_right _ he)))
  have early (c : Fin q) : ((V' c).actual.test (a c)).geometry.commonStart ≤ lower + gapOf c + 1 := starts c (RealPoint.weaken (lessR c) (a c))
  have reserveLe (c : Fin q) : reserve c ≤ ∑ e, reserve e :=
    Finset.single_le_sum (f := reserve) (fun e _ => reserve0 e) (Finset.mem_univ c)
  have leadPast (c : Fin q) : ((reading c).test (a c)).workingAnchor - (W c).backstep + lead c weight ε < t := by
    change ((V' c).actual.test (a c)).workingAnchor - (W c).backstep + lead c weight ε < t
    have start := early c
    rw [((V' c).actual.test (a c)).geometry_backstep] at start
    change ((V' c).actual.test (a c)).workingAnchor - ((W c).backstep + reserve c) ≤ lower + gapOf c + 1 at start
    linarith [leadLe c, gapLe c, reserveLe c]
  have past (c : Fin q) : ((reading c).test (a c)).workingAnchor - (W c).backstep < t := by
    linarith [leadPast c, lead0 c weight ε]
  have pastReference (c : Fin q) : ((V' c).actual.test (a c)).workingAnchor - (reference c).backstep < t :=
    (cutLater c (a c)).trans_lt (past c)
  have targets (c : Fin q) : ForwardTarget (reading c) (late c) (a c) (t : ℂ) :=
    ⟨by simpa only [Complex.ofReal_re] using (past c).le, (hit c).2.1, (hit c).2.2⟩
  have good (c : Fin q) := paid c (a c) t (leadPast c) (targets c) true
  have real : complexify (O.reference i t) ∈ box := by
    have read : O.value i (t : ℂ) = complexify (O.reference i t) := O.real_value i t
    rw [← read]
    exact range i (real_mem_interpolationStrip O.width_positive t)
  have context : freePathInput (A.test i).path (O.reference i) t ∈ S.context.realDomain :=
    freePathInput_mem ⟨wholeRoom.1, wholeRoom.2.1, wholeRoom.2.2⟩ (fun x hx => (fit hx).1) range ray i before
  have inside : z ∈ squareRealDomain S := by
    change squareRealProjection n k q z ∈ S.context.realDomain ∩ ⋂ c, (S.tuple.core c).realDomain
    rw [projection]
    refine ⟨context, mem_iInter.mpr fun c => ((S.tuple.core c).real_domain_product _).mpr ⟨?_, ?_⟩⟩
    · have h := (ownRoom c).2.2 _ (fitOf c real).2.2
      simpa only [freePathInput, Fin.append_left] using h
    · have h := ((S.context.real_domain_product _).mp context).2
      rwa [← S.tuple.free_domain c] at h
  -- every test of the reads has the real point as its input
  have input (c : Fin q) : (((V' c).actual.weaken (cutReference c) rfl).test (a c)).input (t : ℂ) =
      complexifyLinear ((n + q) + k) (squareRealProjection n k q z) := by
    change ((V' c).actual.test (a c)).input (t : ℂ) = _
    have placed : (t : ℂ) ∈ ((V' c).actual.test (a c)).ordinary.domain := by
      rw [(V' c).ordinary, O.test_domain]
      exact real_mem_interpolationStrip O.width_positive t
    have after : ((V' c).actual.test (a c)).path.start < t :=
      ((V' c).actual.test (a c)).path_backstep.trans_lt (pastReference c)
    rw [realPathInput_eq_of_domains _ placed after, (V' c).input, projection]
    rfl
  have ownInput (c : Fin q) : ((G c).tests.test (a c)).input (t : ℂ) =
      complexifyLinear ((n + q) + k) (squareRealProjection n k q z) := by
    rw [← input c]
    obtain ⟨free, _, _, _, _, value⟩ := (G c).same (a c)
    simp only [PacketTest.input, free, value]
  have bandEq (c : Fin q) : (S.field c).core.firstBand = S.context.firstBand :=
    Fin.ext ((S.field c).core.firstBand_zero.trans S.context.firstBand_zero.symm)
  have marked (c : Fin q) : ((G c).evaluation (a c)).lift true (S.field c).core.firstBand =
      (S.field c).core.realLift (squareRealProjection n k q z) := by
    have h := (V' c).real_lift (a c) true t (pastReference c)
    rw [(V' c).input] at h
    have lifts := (G c).lifts (a c) true (S.field c).core.firstBand
    rw [lifts, bandEq c, projection]
    change ((V' c).seed (a c)).lift true S.context.firstBand = (S.tuple.core c).realLift _
    rw [S.tuple.lift c]
    exact h
  have jet (c : Fin q) {r : ℕ} (word : Fin r → Fin ((n + k) + q)) :=
    squareRealEquation_frameJet_eq_raw S inside c ((G c).evaluation (a c)) true (good c).1 (ownInput c) (marked c) word
  have jetNorm (c : Fin q) {r : ℕ} (word : Fin r → Fin ((n + k) + q)) :
      ‖iteratedFDeriv ℝ r S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j)) c‖ =
        ‖(((G c).evaluation (a c)).raw true (PacketLabel.root m)).jet (squareRealRawWord word) (t : ℂ)‖ := by
    have h := congrArg (fun w : ℂ => ‖w‖) (jet c word)
    simpa only [squareRealRawWord, Complex.norm_real] using h
  have words {r : ℕ} (low : r ≤ d) (word : Fin r → Fin ((n + k) + q)) : squareRealRawWord word ∈ R.derivatives :=
    squareRealJetDemand_mem base low word
  refine ⟨inside, fun c => ?_, fun r low word ordinary => ?_, fun r low word l uses first => ?_⟩
  · have none : squareRealRawWord (n := n) (k := k) (q := q) (Fin.elim0 : Fin 0 → Fin ((n + k) + q)) = [] := by
      simp [squareRealRawWord]
    have h := (((good c).2 [] (none ▸ words (Nat.zero_le d) Fin.elim0)).1 (fun _ h => absurd h List.not_mem_nil)).2
    have value := jet c (Fin.elim0 : Fin 0 → Fin ((n + k) + q))
    rw [iteratedFDeriv_zero_apply] at value
    simp only [List.ofFn_zero] at value
    rw [← value, input c, projection] at h
    have ordinaryPart : (fun j : Fin (n + q) => complexifyLinear ((n + q) + k)
        (freePathInput (A.test i).path (O.reference i) t) (Fin.castAdd k j)) = complexify (O.reference i t) := by
      funext j
      simp only [complexifyLinear_apply, complexify, freePathInput, Fin.append_left]
    change ‖(S.equation z c : ℂ) - ((S.tuple.core c).coefficient true 0).value (fun j => complexifyLinear ((n + q) + k)
        (freePathInput (A.test i).path (O.reference i) t) (Fin.castAdd k j))‖ ≤ ε at h
    rw [ordinaryPart, S.equations c] at h
    exact h
  · refine (pi_norm_le_iff_of_nonneg positive.le).mpr fun c => ?_
    rw [jetNorm c word]
    exact ((((good c).2 _ (words low word)).1 (squareRealRawWord_ordinary ordinary)).1).trans (boundLe c)
  · have pos := Real.exp_pos (weight * (A.test i).path.referenceLog (F.freeNode l) t)
    have each (c : Fin q) :
        ‖iteratedFDeriv ℝ r S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j)) c‖ ≤
          ε / Real.exp (weight * (A.test i).path.referenceLog (F.freeNode l) t) := by
      rw [le_div_iff₀ pos, jetNorm c word, mul_comm]
      have h := ((good c).2 _ (words low word)).2 l (squareRealRawWord_earliest (F := F) l uses first)
      have reference := (V' c).free_reference (a c) l
      change (((V' c).actual.weaken (cutReference c) rfl).test (a c)).path.referenceLog (F.freeNode l) t = _ at reference
      rwa [reference] at h
    have total := (pi_norm_le_iff_of_nonneg (div_nonneg hε.le pos.le)).mpr each
    rw [le_div_iff₀ pos] at total
    rwa [mul_comm] at total

#print axioms RealRays.targets
#print axioms squareRealReads

end Hilbert16.CleanRoom
