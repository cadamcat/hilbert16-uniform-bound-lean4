import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ActualRoom
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealSide
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RecordedSheets
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Calculus.WideRecordedSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-! # The graph of the recorded sheets of a square

A square whose chart is served over a far region has a wide real branch, a recording scheme for it, and a real room
inside the room of the square. The recorded sheets at the path marks form a lifted graph over this room. The real
branch is recorded at the same mark over the whole wide room as well. All of this is fixed before any request.
Source: `04-calculus.tex:46–77,95–109,223–241,540–605,675–687,825–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}

/-- The real determination of a chart is one tag on a product of a ball and a connected far region.
Source: `02-flags.tex:33–71`; `04-calculus.tex:95–109,675–687`. -/
theorem WideSquare.realLift_constant (X : WideSquare S W) {x x' : Space ((n + q) + k)}
    (hx : x ∈ productSet (ball (Fin.append b u) X.radius) (farFree F X.level))
    (hx' : x' ∈ productSet (ball (Fin.append b u) X.radius) (farFree F X.level)) :
    W.chart.realLift x = W.chart.realLift x' := by
  let G : Set (Space ((n + q) + k)) := productSet (ball (Fin.append b u) X.radius) (farFree F X.level)
  have joined : IsPreconnected G := by
    have image : G = (fun y : Space (n + q) × Space k => (Fin.append y.1 y.2 : Space ((n + q) + k))) ''
        (ball (Fin.append b u) X.radius ×ˢ farFree F X.level) := by
      ext x
      constructor
      · intro hx
        exact ⟨(_, _), ⟨hx.1, hx.2⟩, (eq_append x).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact append_mem_productSet.mpr hy
    rw [image]
    refine ((convex_ball _ X.radius).isPreconnected.prod X.connected).image _ (Continuous.continuousOn ?_)
    refine continuous_pi fun j => ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [Fin.append_left]
      exact (continuous_apply l).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply l).comp continuous_snd
  letI : TopologicalSpace Tag := ⊥
  haveI : DiscreteTopology Tag := ⟨rfl⟩
  have continuous : ContinuousOn W.chart.realLift G := by
    intro y hy
    obtain ⟨U, openU, inside, same⟩ := W.chart.realLift_locally_fixed y (X.inside.2.2.2 hy)
    have germ : W.chart.realLift =ᶠ[𝓝 y] fun _ => W.chart.realLift y := by
      filter_upwards [openU.mem_nhds inside] with v hv
      exact (same v hv).2
    exact (continuousAt_const.congr germ.symm).continuousWithinAt
  exact joined.constant continuous hx hx'

theorem ordinaryGraphInput_complexify (y : Space (n + k)) (x : Space q) :
    ordinaryGraphInput (Blueprint.complexify y) (Blueprint.complexify x) =
      Blueprint.complexify (realOrdinaryGraphInput y x) := by
  funext i
  refine Fin.addCases (Fin.addCases (fun j => ?_) (fun j => ?_)) (fun j => ?_) i <;>
    simp only [ordinaryGraphInput, realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput, Blueprint.complexify,
      Fin.append_left, Fin.append_right]

/-- The data of the graph of a square, fixed before all requests: the determinations of the served chart, the wide
branch with its recording scheme, the real room of the square with its branch and product room, and the recorded
sheets over the real room. Source: `04-calculus.tex:46–77,95–109,223–241,675–687,825–939`. -/
structure SheetGraph (X : WideSquare S W) (L : OrdinaryImplicitLimit P) (weight : ℝ) where
  old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag
  order : ℕ
  power : ℝ
  outer : ℝ
  sidePower : ℝ
  serve : ServesFrame W.chart old order power
  first_old : FirstMarks W.chart old
  sharp : 7 ≤ order
  rich : 30 ≤ order
  outer_large : 2 < outer
  outer_power : outer < power
  outer_side : outer < sidePower
  side_power : sidePower < power
  side_top : sidePower ≤ 4
  room : CoreRoom X.square
  wide : RealOrdinaryBranch room.problem
  centre : CentreScheme F n q
  scheme : SchemeOf room wide centre
  exponent : crudeExponent m (centre.order + 1) m ≤ centre.power
  fine : order + 3 ≤ centre.broad
  centred : centre.broad ≤ centre.order
  regular : ∃ K : ℝ, 1 ≤ K ∧ centre.Regular K
  actual : PacketRealImplicitRoom S
  branch : RealOrdinaryBranch actual.problem
  products : GraphProductRoom actual L.realDomain
  box : Set (Space n)
  box_open : IsOpen box
  box_contains : b ∈ box
  level : ℝ
  level_nonneg : 0 ≤ level
  source : actual.problem.sourceDomain = productSet box (S.context.freeDomain ∩ farFree F level)
  wide_source : productSet box (farFree F level) ⊆ room.problem.sourceDomain
  ordinary : products.ordinary = box ∩ L.realDomain
  free : products.free = S.context.freeDomain ∩ farFree F level
  same : ∀ y ∈ actual.problem.sourceDomain, branch.value y = wide.value y
  tag : Tag
  tagged : ∀ y ∈ actual.problem.sourceDomain, S.context.realLift (realOrdinaryGraphInput y (branch.value y)) = tag
  real : RealSheetsRecorded S centre (pathRule S old tag weight sidePower) actual branch products
  wideTagged : ∀ y ∈ productSet box (farFree F level), W.chart.realLift (realOrdinaryGraphInput y (wide.value y)) = tag
  wideReal : ∀ sign, ∀ y : Space (n + k), packetOrdinaryInput y ∈ box → packetFreeInput y ∈ farFree F level →
    ∃ sheet : TestedSheet P sign S.context.firstBand (complexify y),
      RecordedSheet S centre (pathRule S old tag weight sidePower) sign S.context.firstBand (tag, none) sheet ∧
      sheet.graph (complexify y) = complexify (wide.value y)

namespace SheetGraph

variable {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (G : SheetGraph X L weight)

/-- The rule of the recorded sheets of the graph. -/
def rule : SheetRule Tag m n k q := pathRule S G.old G.tag weight G.sidePower

/-- The lifted graph of the recorded sheets. Source: `04-calculus.tex:223–241,825–855,889–939,998–1004`. -/
def graph : LiftedImplicitGraph S G.actual G.branch :=
  recordedGraph G.centre G.rule G.scheme.unique G.actual G.branch L G.products G.real

/-- The path of a mark of the graph: none for the central roots, the free path for the roots along a path.
Source: `04-calculus.tex:223–231,927–939`. -/
def markPath (t : G.graph.Lift) : Option (ℂ → Fin k → ℂ) := (show PathLift Tag k from t).2

/-- The solved real point lies in the wide room. -/
theorem solved_inside {y : Space (n + k)} (hy : y ∈ G.actual.problem.sourceDomain) :
    realOrdinaryGraphInput y (G.branch.value y) ∈
      productSet (ball (Fin.append b u) X.radius) (farFree F X.level) := by
  have wide : y ∈ G.room.problem.sourceDomain := by
    rw [G.source] at hy
    exact G.wide_source ⟨hy.1, hy.2.2⟩
  have h := G.room.context_room y wide _ (G.room.root_room G.wide wide)
  rw [X.context, ← G.same y hy] at h
  exact h

/-- All real determinations over the graph room are one tag. Source: `04-calculus.tex:95–109,675–687`. -/
theorem realLift_eq {y y' : Space (n + k)} (hy : y ∈ G.actual.problem.sourceDomain)
    (hy' : y' ∈ G.actual.problem.sourceDomain) :
    S.context.realLift (realOrdinaryGraphInput y (G.branch.value y)) =
      S.context.realLift (realOrdinaryGraphInput y' (G.branch.value y')) :=
  (G.tagged y hy).trans (G.tagged y' hy').symm

/-- The old marks of the first band are the tag of the graph, wherever the graph has a real point.
Source: `04-calculus.tex:95–109,675–687`. -/
theorem first_tag {y : Space (n + k)} (hy : y ∈ productSet G.box (farFree F G.level)) (φ : ℂ → Fin k → ℂ)
    (sign : Bool) : G.old φ sign S.context.firstBand = G.tag := by
  have h := G.room.context_room y (G.wide_source hy) _ (G.room.root_room G.wide (G.wide_source hy))
  rw [X.context] at h
  have bands : W.chart.firstBand = S.context.firstBand :=
    Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  rw [← bands, G.first_old φ sign _ (X.inside.2.2.2 h)]
  exact G.wideTagged y hy

end SheetGraph

/-- A square with a wide frame has a graph of recorded sheets over any given service of its chart, at the power of
that service. Source: `04-calculus.tex:46–77,95–109,223–241,540–605,675–687,825–939,998–1004`. -/
theorem exists_sheetGraph_at (X : WideSquare S W) (L : OrdinaryImplicitLimit P) {weight : ℝ} (weight0 : 0 ≤ weight)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order₀ : ℕ} {power : ℝ} (power2 : 2 < power)
    (serve₀ : ServesFrame W.chart old order₀ power) (firstOld : FirstMarks W.chart old) :
    ∃ G : SheetGraph X L weight, G.power = power ∧ G.old = old ∧ order₀ ≤ G.order := by
  classical
  let anchors := S.contextData.regime
  let order := max order₀ 30
  let top₀ := min power 4
  have top2 : 2 < top₀ := lt_min power2 (by norm_num)
  let sidePower := (2 + top₀) / 2
  have side2 : 2 < sidePower := by dsimp only [sidePower]; linarith
  have sideTop : sidePower < top₀ := by dsimp only [sidePower]; linarith
  let outer := (2 + sidePower) / 2
  have outer2 : 2 < outer := by dsimp only [outer]; linarith
  have outerSide : outer < sidePower := by dsimp only [outer]; linarith
  have outerPower : outer < power := outerSide.trans (sideTop.trans_le (min_le_left _ _))
  obtain ⟨N₁, T₁, openN₁, inN₁, T₁0, inside⟩ := W.served.farSide W.slow anchors
    W.level_nonneg W.region weight0 side2.le
  let near' : Set (Space (n + q)) := N₁ ∩ (S.context.ordinaryDomain ∩ ⋂ i, (S.tuple.core i).ordinaryDomain)
  have openNear' : IsOpen near' := openN₁.inter (S.context.ordinaryDomain_open.inter
    (isOpen_iInter_of_finite fun i => (S.tuple.core i).ordinaryDomain_open))
  have inNear' : Fin.append b u ∈ near' :=
    ⟨inN₁, S.context.ordinary_contains, mem_iInter.mpr fun i => (S.tuple.core i).ordinary_contains⟩
  let top := order + 3 + 2
  let exponent := max 0 (crudeExponent m (top + 1) m)
  obtain ⟨room, B, Y, scheme, topY, broadY, exponentY, _, linear, fit, regularY⟩ :=
    exists_branchScheme X.reads anchors.flag_saturated top (order + 3) le_rfl (power := exponent) (le_max_left _ _) 0
      openNear' inNear'
  let level := max (Real.exp 1 * Y.level) T₁
  have one : 1 ≤ Y.level := scheme.level_one
  have levelNonneg : 0 ≤ level := le_max_of_le_right T₁0
  have grow : Y.level ≤ level := by
    refine le_trans ?_ (le_max_left _ _)
    have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have wideSource : productSet Y.room (farFree F level) ⊆ room.problem.sourceDomain := fun y hy =>
    scheme.source ⟨hy.1, farFree_mono F (zero_le_one.trans one) grow hy.2⟩
  obtain ⟨R, B', products, radius, source, ordinary, free, same⟩ := exists_actualRoom X room B linear scheme.room_open
    scheme.room_contains levelNonneg (fun c hc x hx => (fit c hc x hx).2) wideSource L.real_open L.real_contains
  have wideIn {y : Space (n + k)} (hy : y ∈ productSet Y.room (farFree F level)) :
      realOrdinaryGraphInput y (B.value y) ∈ productSet (ball (Fin.append b u) X.radius) (farFree F X.level) := by
    have h := room.context_room y (wideSource hy) _ (room.root_room B (wideSource hy))
    rw [X.context] at h
    exact h
  have narrowWide {y : Space (n + k)} (hy : y ∈ R.problem.sourceDomain) : y ∈ productSet Y.room (farFree F level) := by
    rw [source] at hy
    exact ⟨hy.1, hy.2.2⟩
  have inS {y : Space (n + k)} (hy : y ∈ R.problem.sourceDomain) :
      realOrdinaryGraphInput y (B'.value y) ∈ S.context.realDomain := R.context_room y hy _ (R.root_room B' hy)
  obtain ⟨tag, tagged, wideTagged⟩ : ∃ tag : Tag, (∀ y ∈ R.problem.sourceDomain,
      S.context.realLift (realOrdinaryGraphInput y (B'.value y)) = tag) ∧
      ∀ y ∈ productSet Y.room (farFree F level), W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag := by
    by_cases some : ∃ y, y ∈ productSet Y.room (farFree F level)
    · obtain ⟨y₀, hy₀⟩ := some
      refine ⟨W.chart.realLift (realOrdinaryGraphInput y₀ (B.value y₀)), fun y hy => ?_,
        fun y hy => X.realLift_constant (wideIn hy) (wideIn hy₀)⟩
      rw [← W.lift _ (inS hy), same y hy]
      exact X.realLift_constant (wideIn (narrowWide hy)) (wideIn hy₀)
    · exact ⟨S.context.realLift 0, fun y hy => (some ⟨y, narrowWide hy⟩).elim, fun y hy => (some ⟨y, hy⟩).elim⟩
  have firstBand : W.chart.firstBand = S.context.firstBand :=
    Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  refine ⟨{
    old := old
    order := order
    power := power
    outer := outer
    sidePower := sidePower
    serve := serve₀.raise (le_max_left _ _)
    first_old := firstOld
    sharp := (by norm_num : (7 : ℕ) ≤ 30).trans (le_max_right _ _)
    rich := le_max_right _ _
    outer_large := outer2
    outer_power := outerPower
    outer_side := outerSide
    side_power := sideTop.trans_le (min_le_left _ _)
    side_top := (sideTop.trans_le (min_le_right _ _)).le
    room := room
    wide := B
    centre := Y
    scheme := scheme
    exponent := by rw [topY, exponentY]; exact le_max_right _ _
    fine := broadY.ge
    centred := by rw [topY, broadY]; exact Nat.le_add_right _ _
    regular := regularY
    actual := R
    branch := B'
    products := products
    box := Y.room
    box_open := scheme.room_open
    box_contains := scheme.room_contains
    level := level
    level_nonneg := levelNonneg
    source := source
    wide_source := wideSource
    ordinary := ordinary
    free := free
    same := same
    tag := tag
    tagged := tagged
    real := fun sign y hy hw => ?_
    wideTagged := wideTagged
    wideReal := fun sign y hy hw => ?_ }, rfl, rfl, le_max_left _ _⟩
  have inSource : y ∈ R.problem.sourceDomain := products.source y hy hw
  rw [ordinary] at hy
  rw [free] at hw
  have farY : packetFreeInput y ∈ farFree F (Real.exp 1 * Y.level) :=
    farFree_mono F (by have := Real.exp_pos 1; positivity) (le_max_left _ _) hw.2
  have logs : logInput n k (Fin.append (packetOrdinaryInput y) fun l => Real.log (packetFreeInput y l)) = y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [logInput, Fin.append_left, packetOrdinaryInput]
    · simp only [logInput, Fin.append_right]
      exact Real.exp_log (hw.2.1 j)
  have ballR : B'.value y ∈ closedBall u room.problem.radius := by
    have h := R.root_room B' inSource
    rwa [radius] at h
  refine realSheet_recorded R B' scheme.height_positive (by rw [broadY]; omega) sign inSource hy.1 farY
    (by rw [scheme.branch, same y inSource]; exact congrArg B.value logs) (pathRule_eventually ?_)
  refine ⟨⟨rfl, tagged y inSource⟩, ?_⟩
  have side := inside _ (fit _ hy.1 _ ballR).1 _ (farFree_mono F T₁0 (le_max_right _ _) hw.2) sign
  have lift : W.chart.realLift (Fin.append (Fin.append (packetOrdinaryInput y) (B'.value y)) (packetFreeInput y)) =
      S.context.realLift (realOrdinaryGraphInput y (B'.value y)) := W.lift _ (inS inSource)
  rw [firstBand, lift] at side
  rw [ordinaryGraphInput_complexify]
  exact side.of_logarithm W.logarithm.symm
  -- the wide room
  have inWide : y ∈ room.problem.sourceDomain := wideSource ⟨hy, hw⟩
  have farY : packetFreeInput y ∈ farFree F (Real.exp 1 * Y.level) :=
    farFree_mono F (by have := Real.exp_pos 1; positivity) (le_max_left _ _) hw
  have logs : logInput n k (Fin.append (packetOrdinaryInput y) fun l => Real.log (packetFreeInput y l)) = y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [logInput, Fin.append_left, packetOrdinaryInput]
    · simp only [logInput, Fin.append_right]
      exact Real.exp_log (hw.1 j)
  have ballW : B.value y ∈ closedBall u room.problem.radius := room.root_room B inWide
  have lift : X.square.context.realLift (realOrdinaryGraphInput y (B.value y)) = tag := by
    rw [X.context]
    exact wideTagged y ⟨hy, hw⟩
  have equationRoom : ∀ y ∈ room.problem.sourceDomain, ∀ x ∈ closedBall u room.problem.radius,
      ∀ i, realOrdinaryGraphInput y x ∈ (X.square.core i).realDomain := by
    intro y hy x hx i
    rw [X.core_domain]
    have h := room.context_room y hy x hx
    rw [X.context] at h
    exact h
  have side := inside _ (fit _ hy _ ballW).1 _ (farFree_mono F T₁0 (le_max_right _ _) hw) sign
  have lift' : W.chart.realLift (Fin.append (Fin.append (packetOrdinaryInput y) (B.value y)) (packetFreeInput y)) =
      X.square.context.realLift (realOrdinaryGraphInput y (B.value y)) := by
    rw [lift]
    exact wideTagged y ⟨hy, hw⟩
  rw [firstBand, lift'] at side
  have kept : pathRule S old tag weight sidePower sign S.context.firstBand
      (X.square.context.realLift (realOrdinaryGraphInput y (B.value y)), none) (complexify y)
      (complexify (B.value y)) := by
    refine ⟨⟨rfl, lift⟩, ?_⟩
    rw [ordinaryGraphInput_complexify]
    exact side.of_logarithm W.logarithm.symm
  obtain ⟨sheet, recorded, value⟩ := squareRealSheet_recorded (S := S) (K := pathRule S old tag weight sidePower)
    X.square room B equationRoom scheme.height_positive (by rw [broadY]; omega) sign inWide hy farY
    (by rw [scheme.branch]; exact congrArg B.value logs) (pathRule_eventually kept)
  rw [lift] at recorded
  exact ⟨sheet, recorded, value⟩

/-- A square with a wide frame has a graph of recorded sheets.
Source: `04-calculus.tex:46–77,95–109,223–241,540–605,675–687,825–939,998–1004`. -/
theorem exists_sheetGraph (X : WideSquare S W) (L : OrdinaryImplicitLimit P) {weight : ℝ} (weight0 : 0 ≤ weight) :
    Nonempty (SheetGraph X L weight) := by
  obtain ⟨old, order₀, power, power2, serve₀, firstOld⟩ := W.served
  obtain ⟨G, -⟩ := exists_sheetGraph_at X L weight0 power2 (serve₀ power power2 le_rfl) firstOld
  exact ⟨G⟩

/-- A square over a served chart has a graph of recorded sheets at the power of the service of the chart.
Source: `04-calculus.tex:46–77,95–109,223–241,540–605,675–687,825–939,998–1004`. -/
theorem exists_sheetGraph_served {V : ServedChart S.context} (X : WideSquare S V.toWideChart) (L : OrdinaryImplicitLimit P)
    {weight : ℝ} (weight0 : 0 ≤ weight) : ∃ G : SheetGraph X L weight, G.power = V.power := by
  obtain ⟨G, power, -⟩ := exists_sheetGraph_at X L weight0 V.room V.serves V.first_mark
  exact ⟨G, power⟩

/-- A square over a served chart has a graph of recorded sheets with the marks, the power and at least the order of the
service of the chart. Source: `04-calculus.tex:46–77,95–109,223–241,540–605,675–687,825–939,998–1004`. -/
theorem exists_sheetGraph_marked {V : ServedChart S.context} (X : WideSquare S V.toWideChart)
    (L : OrdinaryImplicitLimit P) {weight : ℝ} (weight0 : 0 ≤ weight) :
    ∃ G : SheetGraph X L weight, G.power = V.power ∧ G.old = V.mark ∧ V.order ≤ G.order :=
  exists_sheetGraph_at X L weight0 V.room V.serves V.first_mark

#print axioms WideSquare.realLift_constant
#print axioms SheetGraph.first_tag
#print axioms exists_sheetGraph_at
#print axioms exists_sheetGraph
#print axioms exists_sheetGraph_served
#print axioms exists_sheetGraph_marked

end Hilbert16.CleanRoom
