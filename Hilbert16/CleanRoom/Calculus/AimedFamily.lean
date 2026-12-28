import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GaussianStrips
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.CleanRoom.Calculus.RegularFamily
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedFirst
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.FlagPaths.Pending.ExplicitGlobalRules
import Hilbert16.OneRateLayers.PathSupply.OnPath.Shift
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.RequestRooms.AngularRooms
/-! # Tracked tests through given real points

The explicit paths of a regular sequence pass through the scales of a given sequence, at their anchors or at a later point
which recedes from the anchors. The ordinary tests are interpolants on one scalar Gaussian about the times of the points.
Over a room service the family is served on new path objects at one prescribed request. Its working anchors are the
anchors of the paths, all its numerical comparisons are ready on the forward rays of its late members, and its
determinations at the given points are the real determinations of the chart.
Source: `02-flags.tex:288–407,429–487,581–697`; `03-separation.tex:78–112,1131–1166,1211–1299,1335–1381`;
`04-calculus.tex:34–77,223–241,663–694,704–794`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OrdinaryPacketPackages
open Hilbert16.OneRateLayers.PathSupply.OnPath (shiftPaths)
open scoped Topology

open private exists_aimedPaths from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}

/-! ### Explicit paths through the scales of a sequence -/

/-- Explicit paths of a regular sequence which reach the scales of a given sequence at a lead after their anchors.
Source: `02-flags.tex:288–350,429–487`. -/
structure AimedPaths (A : FlagSequence F) (lead : ℕ → ℝ) (B : ℝ) where
  sequence : FlagSequence F
  blocks : RegularBlocks sequence
  paths : ExplicitFlagPaths sequence B
  rules : paths.GlobalRules
  small : ∀ q l, F.SmallTuning (paths.tuning q l)
  index : ℕ → ℕ
  strict : StrictMono index
  hits : ∀ q l, (paths.path q).freeLog (((paths.path q).anchor + lead q : ℝ) : ℂ) l =
    ((Real.log (A.scale (index q) (F.freeNode l)) : ℝ) : ℂ)

private theorem small_tunings {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B) :
    ∃ d : ℕ, ∀ q l, F.SmallTuning ((shiftPaths X d).tuning q l) := by
  obtain ⟨d, late⟩ := eventually_atTop.mp X.eventually_smallTuning
  exact ⟨d, fun q l => late (q + d) (Nat.le_add_left _ _) l⟩

/-- The explicit paths pass through the scales at their anchors. Source: `02-flags.tex:288–350`. -/
theorem AimedPaths.exists_atAnchors {A : FlagSequence F} (sat : Saturated A) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) :
    Nonempty (AimedPaths A (fun _ => 0) B) := by
  let X := Hilbert16.FlagPaths.explicitFlagPaths A sat hm B hB
  have rules : X.GlobalRules := Hilbert16.FlagPaths.explicitFlagPaths_globalRules A sat hm B hB
  obtain ⟨d, small⟩ := small_tunings X
  refine ⟨⟨A, sat.regularBlocks, shiftPaths X d, fun q l => rules (q + d) l, small, fun q => X.subsequence (q + d),
    fun a c h => X.strictMono (Nat.add_lt_add_right h d), fun q l => ?_⟩⟩
  change (X.path (q + d)).freeLog (((X.path (q + d)).anchor + 0 : ℝ) : ℂ) l = _
  have past : (X.path (q + d)).start < (X.path (q + d)).anchor := by linarith [X.backstep (q + d)]
  rw [add_zero, ← X.through_anchor (q + d) (F.freeNode l), (X.path (q + d)).free_agreement l _ past]
  exact Complex.ext rfl ((X.path (q + d)).freeLog_real _ past l)

/-- The explicit paths pass through the scales at a receding lead after their anchors. Source: `02-flags.tex:429–487`. -/
theorem AimedPaths.exists_far {A : FlagSequence F} (sat : Saturated A) (hm : 0 < m) {B : ℝ} (hB : 0 < B) :
    ∃ lead : ℕ → ℝ, (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧ Nonempty (AimedPaths A lead B) := by
  obtain ⟨σ, A', sat', X, strict, -, rules, -, hits⟩ := exists_aimedPaths A sat hm B hB
  obtain ⟨d, small⟩ := small_tunings X
  refine ⟨fun q => ((q + d : ℕ) : ℝ), fun q => Nat.cast_nonneg _,
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat d),
    ⟨⟨A', sat'.regularBlocks, shiftPaths X d, fun q l => rules (q + d) l, small, fun q => σ (q + d),
      fun a c h => strict (Nat.add_lt_add_right h d), fun q l => hits (q + d) l⟩⟩⟩

/-! ### The family -/

/-- Tracked tests of a request through given real points at a lead after their anchors, with the profile of their ordinary
interpolants, their real determinations at the points and their forward thresholds.
Source: `02-flags.tex:288–407,429–487,581–697`; `03-separation.tex:78–112,1211–1299,1335–1381`;
`04-calculus.tex:34–77,223–241,663–694,704–794`. -/
structure AimedTests (V : ServedChart C) (near : Set (ComplexSpace n)) (W : PacketRequest m n k b) (x : ℕ → Space n)
    (p : ℕ → Space k) (lead : ℕ → ℝ) where
  family : ControlledPacketTests F b W ℕ
  seed : ∀ q, PacketFlagEvaluation C (family.test q)
  strips : StripTests n b ℕ
  box : Set (ComplexSpace n)
  scale : ℝ
  profile : ∀ N : ℕ, ℕ → OrdinaryTest 1 (0 : Space 1) N
  tracked : Tracked V near family strips box
  width : strips.width = 1
  angular : family.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl family W.taylorOrder)
  common : CommonFar family family.threshold
  working : ∀ q, (family.test q).workingAnchor = (family.test q).path.anchor
  recede : Tendsto (fun q => (family.test q).path.anchor) atTop atTop
  joins : ∀ q, (family.test q).geometry.epsilon = W.maximumJoinEpsilon
  side_power : ∀ q, (family.test q).geometry.sidePower = V.power
  lifts : ∀ q, (seed q).lift = V.mark (family.test q).path.freeLog
  gaussian : GaussianProfile strips x (fun q => (family.test q).path.anchor + lead q) scale profile
  slope : ∃ D : ℝ, ∀ q z, |z.im| < 1 →
    ‖deriv (strips.value q) z‖ ≤ D * gaussRate scale ((family.test q).path.anchor + lead q)
  plane : ∀ (d : ℕ) (M : Fin d → Fin n → ℝ) q, OrdinaryConstraint b M (fun j => (x q j : ℂ)) →
    ∀ z, OrdinaryConstraint b M (strips.value q z)
  through : ∀ q, strips.value q (((family.test q).path.anchor + lead q : ℝ) : ℂ) = fun j => (x q j : ℂ)
  hits : ∀ q l, (family.test q).path.freeLog (((family.test q).path.anchor + lead q : ℝ) : ℂ) l =
    ((Real.log (p q l) : ℝ) : ℂ)
  real_lift : ∀ q sign, (seed q).lift sign V.chart.firstBand = V.chart.realLift (Fin.append (x q) (p q))
  forward : family.UniformForwardThresholds
  speed : ∀ q j u, (family.test q).geometry.commonStart < u →
    (family.test q).path.referenceLog j u ≤ 2 * (family.test q).path.rate j u

set_option maxHeartbeats 2000000 in
/-- At a served request, late points of the sequence lie on selected
tracked tests in its ordinary neighbourhood.
Source: `02-flags.tex:288–407,429–487,581–697`; `03-separation.tex:78–112,1211–1299,1335–1381`;
`04-calculus.tex:34–77,223–241,663–694,704–794`. -/
theorem exists_aimedTests_of_service {V : ServedChart C} {near : Set (ComplexSpace n)}
    (neighbourhood : RealNeighbourhood V.chart near)
    (backgrounds : SlowBackgroundsIn V.chart near V.order) (slowOne : SlowBackgroundsIn V.chart near 1)
    (regime : PacketRegimeWitness C₀) (W : PacketRequest m n k b) (within : W.ordinary.larger ⊆ near)
    {jets : ℕ} (service : ServesStartsLed V.chart V.mark V.order V.power near jets W) :
    ∃ window : ℝ, 0 < window ∧ ∀ {A : FlagSequence F} {lead : ℕ → ℝ}, (∀ q, 0 ≤ lead q) →
      ∀ (P : AimedPaths A lead window) (x : ℕ → Space n), (∀ q, (fun j => (x q j : ℂ)) ∈ W.ordinary.smaller) →
      ∃ N : ℕ, Nonempty (AimedTests V near W (fun q => x (P.index (q + N)))
        (fun q l => A.scale (P.index (q + N)) (F.freeNode l)) (fun q => lead (q + N))) := by
  have backW := W.backstep_positive
  obtain ⟨rateJets, speeds⟩ := exists_firstRates_of_slow (V := V) slowOne regime
  -- the gap of the histories is fixed with the request before its backstep; the reference family starts that gap and
  -- four units before the anchors
  obtain ⟨gap, gap0, tracked⟩ := exists_firstTrackedLed_of_service (V := V) neighbourhood backgrounds regime W service
  refine ⟨2 * (W.backstep + gap + 4), by linarith, fun {A} {lead} nonneg P x real => ?_⟩
  let R₀ : PacketRequest m n k b := { W with
    jetOrder := rateJets
    taylorOrder := rateJets
    backstep := W.backstep + gap + 4
    backstep_positive := by linarith }
  have tuned (q : ℕ) : TunedFreeRules (P.paths.path q) :=
    ⟨P.sequence, P.paths.subsequence q, _, P.paths.tuning q, P.rules q, fun l => (P.small q l).le_one⟩
  obtain ⟨first, A₀, -, -, data, forward⟩ := P.blocks.exists_familyOn R₀ P.paths tuned
  have working (i : ℕ) := (data i).1
  have free (i : ℕ) := (data i).2.2.1
  have anchor (i : ℕ) := (data i).2.2.2.1
  have cut₀ (i : ℕ) : (A₀.test i).workingAnchor - R₀.backstep = (A₀.test i).path.anchor - (W.backstep + gap + 4) := by
    rw [working i]
  have explicit (i : ℕ) : ExplicitPath (A₀.test i).path ((A₀.test i).workingAnchor - R₀.backstep) := by
    refine ExplicitPath.of_flagPaths P.paths (i + first) (free i) (anchor i) (data i).2.2.2.2.1 (P.rules _) (P.small _)
      (data i).2.1 ?_
    rw [cut₀ i]
    linarith
  let centre (i : ℕ) : ℝ := (A₀.test i).path.anchor + lead (i + first)
  let start (i : ℕ) : ℝ := (A₀.test i).path.anchor - (W.backstep + gap + 4)
  obtain ⟨K, compact, inK, strips⟩ := exists_gaussianStrips W.ordinary
  obtain ⟨O, η, φ, width, starts, range, through, slow, profile, plane, D, slope⟩ :=
    strips ℕ (fun i => x (P.index (i + first))) centre start (fun i => real _)
  have near' : K ⊆ near := inK.trans within
  obtain ⟨far, common, serve⟩ := tracked (W.backstep + gap + 5) (by linarith) A₀
    (by change W.backstep + gap + 4 < W.backstep + gap + 5; linarith) explicit O compact near' inK range (slow _)
  obtain ⟨H, commonH, rates⟩ := speeds A₀ le_rfl le_rfl (fun i => (explicit i).tuned) O K compact near' range (slow _)
  obtain ⟨G, commonG, region⟩ := controlledFamily_farFree regime.flag_saturated A₀ (fun i => (explicit i).tuned)
    V.level_nonneg
  obtain ⟨N, ready⟩ := eventually_atTop.mp
    ((forward far common).and ((forward H commonH).and (forward G commonG)))
  let index (q : ℕ) : ℕ := q + N
  let anchors (q : ℕ) : ℝ := (A₀.test (index q)).path.anchor
  have readyAt (q : ℕ) (u : ℝ) (past : anchors q - (W.backstep + gap + 4) ≤ u) :
      far.Ready (A₀.test (index q)).path u ∧ H.Ready (A₀.test (index q)).path u ∧ G.Ready (A₀.test (index q)).path u := by
    obtain ⟨r₁, r₂, r₃⟩ := ready (index q) (Nat.le_add_left _ _)
    have late : (A₀.test (index q)).path.anchor - 2 * R₀.backstep < u := by
      change (A₀.test (index q)).path.anchor - 2 * (W.backstep + gap + 4) < u
      change (A₀.test (index q)).path.anchor - (W.backstep + gap + 4) ≤ u at past
      linarith
    exact ⟨r₁ u late, r₂ u late, r₃ u late⟩
  have ray (q : ℕ) (s : ℝ) (hs : anchors q - (W.backstep + gap + 4) ≤ s) : FreeRay V.chart (A₀.test (index q)).path s :=
    fun t past => V.region (region (index q) t (((cut₀ _).trans_le hs).trans_lt past) (readyAt q t (hs.trans past.le)).2.2)
  -- the tracked tests start one unit past the cut and the gap, and are served at a backstep one beyond the cut
  obtain ⟨B₁, E₁, T₁, angular₁, taylor₁, common₁, data₁, levels⟩ := serve index (fun q => anchors q - (W.backstep + 3))
    (fun q => anchors q - W.backstep - 2)
    (fun q => by
      have h := cut₀ (index q)
      show (A₀.test (index q)).workingAnchor - R₀.backstep < (A₀.test (index q)).path.anchor - (W.backstep + 3) - gap
      linarith)
    (fun q => by linarith)
    (fun q => by
      rw [starts]
      show (A₀.test (index q)).path.anchor - (W.backstep + gap + 4) ≤
        (A₀.test (index q)).path.anchor - (W.backstep + 3) - gap
      linarith)
    (fun q => ray q _ (by linarith)) (fun q => (readyAt q _ (by linarith)).1) (fun q => (readyAt q _ (by linarith)).1)
  have low (q : ℕ) := (data₁ q).2.2.2.2.1
  have high (q : ℕ) := (data₁ q).2.2.2.2.2.1
  obtain ⟨B, E, T, angular, taylor, threshold, same⟩ := Tracked.exists_atAnchors (W := W) (s := W.backstep + gap + 5)
    (positive := by linarith) T₁ angular₁ taylor₁ E₁ anchors
    (fun q => (data₁ q).2.1.le) (fun q => by linarith [high q])
  have path (q : ℕ) := (same q).1
  have anchorB (q : ℕ) : (B.test q).path.anchor = anchors q := by rw [path q]; exact (data₁ q).2.1
  have freeB (q : ℕ) : (B.test q).path.freeLog = (A₀.test (index q)).path.freeLog := by rw [path q]; exact (data₁ q).1
  have startB (q : ℕ) : (B.test q).geometry.commonStart = anchors q - W.backstep := by
    rw [(B.test q).geometry_backstep, (same q).2.1]
  have centres (q : ℕ) : (B.test q).path.anchor + lead (q + N + first) = centre (index q) := by
    rw [anchorB q]
  have hits (q : ℕ) (l : Fin k) : (A₀.test (index q)).path.freeLog ((centre (index q) : ℝ) : ℂ) l =
      ((Real.log (A.scale (P.index (q + N + first)) (F.freeNode l)) : ℝ) : ℂ) := by
    have h := P.hits (index q + first) l
    rw [← free (index q), ← anchor (index q)] at h
    exact h
  have assoc (q : ℕ) : q + (N + first) = q + N + first := (Nat.add_assoc _ _ _).symm
  refine ⟨N + first, ⟨?_⟩⟩
  simp only [assoc]
  exact {
    family := B
    seed := E
    strips := O.reindex index
    box := K
    scale := η
    profile := fun M q => φ M (index q)
    tracked := T
    width := width
    angular := angular
    taylor := taylor
    common := fun e he => common₁ e (threshold ▸ he)
    working := fun q => (same q).2.1.trans (anchorB q).symm
    recede := by
      have far₀ : Tendsto (fun i => (P.paths.path (i + first)).anchor) atTop atTop :=
        P.paths.anchors_diverge.comp (tendsto_add_atTop_nat first)
      have h := far₀.comp (tendsto_add_atTop_nat N)
      exact h.congr fun q => by
        rw [anchorB q]
        exact (anchor (index q)).symm
    joins := fun q => (same q).2.2.1.trans (data₁ q).2.2.2.2.2.2.1
    side_power := fun q => (same q).2.2.2.1.trans (data₁ q).2.2.2.2.2.2.2.1
    lifts := fun q => by rw [(same q).2.2.2.2, (data₁ q).2.2.2.2.2.2.2.2.1, path q]
    gaussian := by
      simp only [centres]
      exact profile.reindex index
    slope := ⟨D, fun q z thin => by rw [centres q]; exact slope (index q) z thin⟩
    plane := fun d M q held z => plane d M (index q) held z
    through := fun q => by rw [centres q]; exact through (index q)
    hits := fun q l => by rw [centres q, freeB q]; exact hits q l
    real_lift := fun q sign => by
      have late : (B₁.test q).geometry.commonStart < centre (index q) := by
        have := nonneg (index q + first)
        have := high q
        change _ < anchors q + lead (index q + first)
        linarith
      rw [(same q).2.2.2.2, (data₁ q).2.2.2.2.2.2.2.2.2 sign _ late, T₁.source]
      congr 1
      have value : O.reference (index q) (centre (index q)) = x (P.index (q + N + first)) := by
        have inside : ((centre (index q) : ℝ) : ℂ) ∈ (O.test 0 (index q)).domain := by
          rw [O.test_domain]
          change |((centre (index q) : ℝ) : ℂ).im| < O.width
          rw [Complex.ofReal_im, abs_zero]
          exact O.width_positive
        have h := (O.test 0 (index q)).real_agreement _ inside
        rw [O.test_value, O.test_reference, through (index q)] at h
        funext j
        exact Complex.ofReal_injective (congrFun h j).symm
      unfold freePathInput
      change Fin.append (O.reference (index q) (centre (index q))) _ = _
      rw [value]
      congr 1
      funext l
      rw [(data₁ q).1, hits q l, ← Complex.ofReal_exp, Complex.ofReal_re, Real.exp_log (A.positive _ _)]
    forward := fun L names s below => by
      have commonL : CommonFar B₁ L := fun e he => by
        obtain ⟨t, ht, eq⟩ := names e he
        rw [eq]
        exact common₁ t (threshold ▸ ht)
      obtain ⟨late, commonLate, pays⟩ := levels L commonL
      obtain ⟨N', ready'⟩ := eventually_atTop.mp (forward late commonLate)
      refine ⟨N', fun q large u past => ?_⟩
      rw [(same q).2.1] at past
      rw [path q]
      have behind := high q
      refine pays q u (by linarith) (readyAt q u (by linarith)).1 (ready' (index q) (large.trans (Nat.le_add_right _ _)) u ?_)
      change (A₀.test (index q)).path.anchor - 2 * (W.backstep + gap + 4) < u
      change (A₀.test (index q)).path.anchor - s ≤ u at past
      linarith
    speed := fun q j u past => by
      rw [startB q] at past
      have behind := high q
      have before : (A₀.test (index q)).path.anchor - (W.backstep + 3) ≤ (B₁.test q).geometry.commonStart := low q
      rw [path q]
      refine rates (index q) (B₁.test q).geometry.commonStart u (B₁.test q).path (by linarith)
        ((cut₀ _).trans_le (by linarith))
        (by
          rw [starts]
          show (A₀.test (index q)).path.anchor - (W.backstep + gap + 4) ≤ _
          linarith)
        (fun t beyond => ray q _
          (by show (A₀.test (index q)).path.anchor - (W.backstep + gap + 4) ≤ _; linarith) t beyond)
        (readyAt q u (by linarith)).2.1
        (data₁ q).1 (data₁ q).2.2.1 (fun v beyond => ?_) j
      have h := (T₁.references q v ((B₁.test q).geometry_backstep ▸ beyond)).2
      rw [h, T₁.source, freePathInput, freePathInput, (data₁ q).1]
      rfl }

/-- The late points of a sequence over a room service lie on tracked tests of every prescribed request whose ordinary room
lies in the neighbourhood of the service.
Source: `02-flags.tex:288–407,429–487,581–697`; `03-separation.tex:78–112,1211–1299,1335–1381`;
`04-calculus.tex:34–77,223–241,663–694,704–794`. -/
theorem exists_aimedTests {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near)
    (regime : PacketRegimeWitness C₀) (W : PacketRequest m n k b) (within : W.ordinary.larger ⊆ near)
    (bound : ℕ) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) :
    ∃ window : ℝ, 0 < window ∧ ∀ {A : FlagSequence F} {lead : ℕ → ℝ}, (∀ q, 0 ≤ lead q) →
      ∀ (P : AimedPaths A lead window) (x : ℕ → Space n), (∀ q, (fun j => (x q j : ℂ)) ∈ W.ordinary.smaller) →
      ∃ N : ℕ, Nonempty (AimedTests V near W (fun q => x (P.index (q + N)))
        (fun q l => A.scale (P.index (q + N)) (F.freeNode l)) (fun q => lead (q + N))) :=
  exists_aimedTests_of_service (V := V) S.neighbourhood (S.slow V.order) (S.slow 1) regime W within
    (S.servesStartsLed bound W jet taylor below)

#print axioms AimedPaths.exists_atAnchors
#print axioms AimedPaths.exists_far
#print axioms exists_aimedTests_of_service
#print axioms exists_aimedTests

end Hilbert16.CleanRoom.JointGrowth
