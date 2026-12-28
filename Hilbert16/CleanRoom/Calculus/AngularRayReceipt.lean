import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredStartService
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PrescribedFamily
import Hilbert16.CleanRoom.Calculus.PrescribedJets
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomRays
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # Window rays carrying a room receipt

Source: 03-separation.tex:91–112,1236–1287,1335–1427;
04-calculus.tex:46–77,504–537. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {K : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The service of a request in a neighbourhood with bounded real background jets serves the request along far real rays,
at the points with a history of one gap fixed before the family; the served tests start within half a unit past the lower
ends of the points.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`. -/
theorem windowRoomRays_of_ordersAt_withReceipt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} (N : RealNeighbourhood K near) {W : PacketRequest m n k b} {jets₁ : ℕ}
    {side lead : ℝ} (lead0 : 0 ≤ lead) {receipt : ∀ {κ : Type}, ControlledPacketTests F b W κ → Prop}
    (serves : WindowServesStartsAtWith K mark order power near jets₁ W side lead receipt)
    (slow : WindowBackgroundsIn K near order) (large : 2 < power) (anchors : PacketRegimeWitness C₀) :
    ∃ jets : ℕ, ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
          box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
          O.SlowAbout (fun i => (A.test i).path.anchor) (fun i => (A.test i).workingAnchor - R₁.backstep) →
          ∃ far : RateThreshold m, CommonFar A far ∧ ∃ S : RoomRays K mark power W A O far (lead + 1), S.Starts ∧ receipt S.actual := by
  obtain ⟨jets₂, slowly⟩ := slow
  refine ⟨max jets₂ (2 * jets₁ + 2), ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder shorter explicit O box compact fit within range flat
  have tuned (i : ι) := (explicit i).tuned
  let W' : PacketRequest m n k b := { W with
    minimumSideWeight := max side 1
    minimumSideWeight_positive := zero_lt_one.trans_le (le_max_right _ _)
    maximumJoinEpsilon := fun j => W.maximumJoinEpsilon j / 4
    maximumJoinEpsilon_positive := fun j => div_pos (W.maximumJoinEpsilon_positive j) four_pos
    jetOrder := jets₁
    taylorOrder := jets₁
    backstep := (R₁.backstep + W.backstep) / 2
    backstep_positive := by linarith [R₁.backstep_positive, W.backstep_positive] }
  let readingStrip := O.withStart (fun i => (A.test i).workingAnchor - R₁.backstep)
  obtain ⟨M, H₂, positive, common₂, small⟩ := slowly A ((le_max_left _ _).trans jetOrder)
    ((le_max_left _ _).trans taylorOrder) tuned readingStrip box compact fit range flat
  obtain ⟨size, sizePositive, prescribe⟩ := exists_prescribedJets (m := m) order O.width_positive positive
  have wanted : 2 * jets₁ + 2 ≤ R₁.jetOrder := (le_max_right _ _).trans jetOrder
  obtain ⟨H₃, common₃, member⟩ := StripEstimates.prescribedFamily_atLower anchors A W'
    (StripEstimates.of_orders anchors A (by omega) tuned (jets₁ + jets₁) (by omega) O.width_positive)
    (by change R₁.backstep < (R₁.backstep + W.backstep) / 2; linarith) tuned sizePositive O.width_positive
  let first : RateThreshold m := ⟨H₂.comparisons ++ H₃.comparisons⟩
  let κ := RealPoint K A O first (lead + 1)
  have both (a : κ) := (RateThreshold.ready_append H₂ H₃).mp a.ready
  have bothEarly (a : κ) := (RateThreshold.ready_append H₂ H₃).mp a.early_ready
  -- the prescribed members start one gap before the lower ends of the points
  let low (a : κ) : ℝ := a.lower - (lead + 1)
  have lowBefore (a : κ) : low a < a.time := by
    have := a.before
    change a.lower - (lead + 1) < a.time
    linarith
  let jet (a : κ) (r : ℕ) (l : Fin m) : ℝ := iteratedDeriv r (fun s : ℝ => K.realBackgroundFunction
    (freePathInput (A.test a.member).path (O.reference a.member) s) l) a.time
  have functions (a : κ) := prescribe a.time (jet a) (fun r few l =>
    small a.member (low a) a.time (lowBefore a) a.early_cut.le a.early_cut.le a.early_ray (both a).1 l r few)
  choose g analytic bounded real jets using functions
  obtain ⟨B, angular, -, data, same, startB, floors⟩ := member κ RealPoint.member RealPoint.time low g
    (O.reindex RealPoint.member) rfl (fun a z hz => within (range a.member hz)) (fun a => a.early_started)
    ((flat.reindex RealPoint.member).later (start' := low) fun a => a.early_cut.le)
    (fun a => (both a).2) lowBefore (fun a => a.early_cut.le) analytic bounded real
  have startEq (a : κ) : (B.test a).geometry.commonStart = low a := startB a a.early_cut (bothEarly a).2
  -- the prescribed members are explicit from their cuts, which lie after those of the given family
  have explicitB (a : κ) : ExplicitPath (B.test a).path ((B.test a).workingAnchor - W'.backstep) := by
    refine ((explicit a.member).of_same (data a).2.1 (data a).2.2.1 ((same a).2.1.trans (explicit a.member).free_marks)
      (same a).1.le (A.test a.member).path_backstep).mono ?_
    rw [← (B.test a).geometry_backstep]
    exact a.early_cut.le.trans (data a).2.2.2.2.2.1
  -- the trials start within half a unit past the lower ends of the points
  let start (a : κ) : ℝ := a.lower + min (1 / 2) ((a.time - a.lower) / 2)
  have startAbove (a : κ) : a.lower < start a := by
    have := a.before
    have : 0 < min (1 / 2 : ℝ) ((a.time - a.lower) / 2) := lt_min (by norm_num) (by linarith)
    change a.lower < a.lower + min (1 / 2) ((a.time - a.lower) / 2)
    linarith
  have startBelow (a : κ) : start a < a.time := by
    have := a.before
    have : min (1 / 2 : ℝ) ((a.time - a.lower) / 2) ≤ (a.time - a.lower) / 2 := min_le_right _ _
    change a.lower + min (1 / 2) ((a.time - a.lower) / 2) < a.time
    linarith
  have startNear (a : κ) : start a ≤ a.lower + 1 / 2 := by
    have : min (1 / 2 : ℝ) ((a.time - a.lower) / 2) ≤ 1 / 2 := min_le_left _ _
    change a.lower + min (1 / 2) ((a.time - a.lower) / 2) ≤ a.lower + 1 / 2
    linarith
  have path (a : κ) (t : ℝ) : freePathInput (B.test a).path (O.reference a.member) t =
      freePathInput (A.test a.member).path (O.reference a.member) t := by
    simp only [freePathInput, (data a).2.1]
  have anchorEq : (fun a : κ => (B.test a).path.anchor) = fun a => (A.test a.member).path.anchor :=
    funext fun a => (data a).2.2.1
  have flatB : (O.reindex (κ := κ) RealPoint.member).SlowAbout (fun a => (B.test a).path.anchor)
      (fun a => low a) := by
    rw [anchorEq]
    exact (flat.reindex RealPoint.member).later fun a => a.early_cut.le
  let X : WindowFrameTrials K near order B := {
    tests := O.reindex RealPoint.member
    box := box
    box_compact := compact
    box_near := fit
    range := fun a => range a.member
    sign := fun _ => true
    band := fun _ => K.firstBand
    point := fun a => (a.time : ℂ)
    usable := fun a => (data a).2.2.2.2.2.2.2.1 true K.firstBand K.firstBand_zero
    upward := fun a => by simp [signedHeight]
    start := start
    start_before := fun a => by rw [Complex.ofReal_re]; exact startBelow a
    start_after := fun a => (B.test a).geometry_backstep.ge.trans ((startEq a).le.trans (by
      change a.lower - (lead + 1) ≤ start a
      linarith [startAbove a]))
    slow := flatB.later (start' := start) fun a => by
      change a.lower - (lead + 1) ≤ start a
      linarith [startAbove a]
    tests_started := fun a => a.started.trans (startAbove a).le
    real_room := fun a t past => by
      change freePathInput (B.test a).path (O.reference a.member) t ∈ _
      rw [path]
      exact freePathInput_mem N fit range a.ray a.member ((startAbove a).trans past)
    background_jets := fun a l r low' => by
      change realJet r (fun t => (K.realBackgroundFunction
        (freePathInput (B.test a).path (O.reference a.member) t) l : ℂ)) (a.time : ℂ).re = _
      simp only [path, (data a).2.2.2.2.2.2.2.2, Complex.ofReal_re]
      rw [jets a r low' l]
      exact congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) a.time }
  obtain ⟨far₁, commonFar₁, admits⟩ := serves B ((le_max_left _ _).trans le_rfl)
    (fun j => (mul_div_cancel₀ (W.maximumJoinEpsilon j) (four_ne_zero (α := ℝ))).le) le_rfl le_rfl
    (by change (R₁.backstep + W.backstep) / 2 < W.backstep; linarith) angular explicitB 2 large
    (fun a => (data a).2.2.2.2.1.le) X fit within
  obtain ⟨far₂, commonFar₂, pays⟩ := floors far₁ commonFar₁
  obtain ⟨H₄, common₄, rayReady⟩ := CommonFar.exists_readyRay A commonFar₂
  let far : RateThreshold m := ⟨first.comparisons ++ H₄.comparisons⟩
  let index : RealPoint K A O far (lead + 1) → κ := RealPoint.weaken fun e he => List.mem_append_left _ he
  -- the threshold of the service is ready on the prescribed members from the start of their histories on
  have rayAt (a : RealPoint K A O far (lead + 1)) (u : ℝ) (late : a.lower - (lead + 1) < u) :
      far₁.Ready (B.test (index a)).path u := by
    have ready₄ : H₄.Ready (A.test a.member).path (a.lower - (lead + 1)) :=
      fun e he => a.early_ready e (List.mem_append_right _ he)
    exact pays (index a) u (by rw [startEq]; exact late) (rayReady a.member _ a.early_cut ready₄ u late.le)
  -- every trial leads its start by the lead of the service
  have leads (a : RealPoint K A O far (lead + 1)) : X.LeadsBy far₁ lead (index a) := by
    have above : a.lower < start (index a) := startAbove (index a)
    refine ⟨?_, rayAt a _ (by change a.lower - (lead + 1) < start (index a) - lead; linarith),
      rayAt a _ (by change a.lower - (lead + 1) < start (index a); linarith), ?_, fun t past => ?_⟩
    · rw [← (B.test (index a)).geometry_backstep, startEq]
      change a.lower - (lead + 1) < start (index a) - lead
      linarith
    · exact flatB.later (start' := fun c => X.start c - lead) fun c => by
        have := startAbove c
        change c.lower - (lead + 1) ≤ start c - lead
        linarith
    · change freePathInput (B.test (index a)).path (O.reference (index a).member) t ∈ _
      rw [path]
      change start (index a) - lead < t at past
      exact freePathInput_mem N fit range a.early_ray a.member (by linarith)
  obtain ⟨S, paidS, pathS, startS⟩ := admits _ index fun a =>
    WindowFrameTrials.ServedWith.of_leads (rayAt a _ (by
      have := a.before
      change a.lower - (lead + 1) < a.time
      linarith)) le_rfl (leads a)
  have startAt (a : RealPoint K A O far (lead + 1)) : (S.actual.test a).geometry.commonStart = start (index a) :=
    startS lead le_rfl a (leads a)
  refine ⟨far, (common₂.append common₃).append common₄, {
    actual := S.actual
    free_log := fun a => (S.free_log a).trans (data (index a)).2.1
    anchor := fun a => (S.anchor a).trans (data (index a)).2.2.1
    path_start := fun a => (pathS a).trans (same (index a)).1.le
    marks := fun a => (S.marks a).trans (freeMarks_of_marks (same (index a)).2.1)
    free_reference := fun a l => (S.free_reference a l).trans ((same (index a)).2.2 l)
    joins := S.joins
    side_power := S.side_power
    buffers := S.buffers
    ordinary := S.ordinary
    started := fun a => by
      rw [startAt a]
      exact (startAbove (index a)).le
    before := fun a => by
      have h := S.before a
      change _ < (a.time : ℂ).re at h
      rwa [Complex.ofReal_re] at h
    references := S.references
    angular := S.angular
    taylor := S.taylor
    seed := S.seed
    lifts := fun a => (S.lifts a).trans (congrArg mark (data (index a)).2.1)
    real_lift := S.real_lift
    levels := fun late commonLate => ?_ }, (fun a => ?_), paidS⟩
  · obtain ⟨late', commonLate', floors'⟩ := floors late commonLate
    refine ⟨late', commonLate', fun a ready e he => ?_⟩
    have same (l : Fin m) : (S.actual.test a).path.referenceLog l a.time = (B.test (index a)).path.referenceLog l a.time ∧
        (S.actual.test a).path.rate l a.time = (B.test (index a)).path.rate l a.time := by
      have h := And.intro (S.logarithm_eq a l) (S.rate_eq a l)
      change (S.actual.test a).path.referenceLog l (a.time : ℂ).re =
        (B.test (index a)).path.referenceLog l (a.time : ℂ).re ∧
        (S.actual.test a).path.rate l (a.time : ℂ).re = (B.test (index a)).path.rate l (a.time : ℂ).re at h
      rwa [Complex.ofReal_re] at h
    rw [rateEval_eq_of_at (fun l => (same l).1) (fun l => (same l).2) e.1 (commonLate e he).clockFree]
    exact floors' (index a) a.time (data (index a)).2.2.2.2.2.2.1 ready e he
  · have close := startNear (index a)
    change start (index a) ≤ a.lower + 1 / 2 at close
    rw [startAt a]
    linarith

/-- Over explicit free paths every request is served along far real rays, whatever the orders of the given family are, at
the points with a history of one gap fixed before the family.
Source: `02-flags.tex:288–407`; `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`. -/
theorem windowRoomRays_of_explicitAt_withReceipt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} (N : RealNeighbourhood K near) {W : PacketRequest m n k b}
    {jets₀ : ℕ} {side lead : ℝ} (lead0 : 0 ≤ lead) {receipt : ∀ {κ : Type}, ControlledPacketTests F b W κ → Prop}
    (serves : WindowServesStartsAtWith K mark order power near jets₀ W side lead receipt)
    (reindex : ∀ {κ ν : Type} {B : ControlledPacketTests F b W κ}, receipt B → ∀ g : ν → κ, receipt (B.reindex g))
    (slow : WindowBackgroundsIn K near order) (large : 2 < power) (anchors : PacketRegimeWitness C₀) :
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), R₁.backstep < W.backstep →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near → box ⊆ W.ordinary.larger →
        (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
        O.SlowAbout (fun i => (A.test i).path.anchor) (fun i => (A.test i).workingAnchor - R₁.backstep) →
        ∃ far : RateThreshold m, CommonFar A far ∧ ∃ S : RoomRays K mark power W A O far (lead + 1 + 1), receipt S.actual := by
  obtain ⟨jets, serve⟩ := windowRoomRays_of_ordersAt_withReceipt N lead0 serves slow large anchors
  set gap : ℝ := lead + 1 with hgap
  have gap0 : 0 ≤ gap := by rw [hgap]; linarith
  intro n₁ b₁ R₁ ι A shorter explicit O box compact fit within range flat
  let W' : PacketRequest m n k b := { W with
    jetOrder := jets
    taylorOrder := jets
    backstep := (R₁.backstep + W.backstep) / 2
    backstep_positive := by linarith [R₁.backstep_positive, W.backstep_positive] }
  have tuned (i : ι) := (explicit i).tuned
  obtain ⟨H, common, member⟩ := StripEstimates.prescribedFamily_atLower anchors A W'
    (StripEstimates.of_explicit anchors A explicit (jets + jets) O.width_positive)
    (by change R₁.backstep < (R₁.backstep + W.backstep) / 2; linarith) tuned one_pos O.width_positive
  let κ := RealPoint K A O H (gap + 1)
  -- the prescribed members start one gap before the lower ends of the points
  let low (a : κ) : ℝ := a.lower - (gap + 1)
  have lowBefore (a : κ) : low a < a.time := by
    have := a.before
    change a.lower - (gap + 1) < a.time
    linarith
  obtain ⟨B, angular, -, data, same, startB, floors⟩ := member κ RealPoint.member RealPoint.time low (fun _ _ _ => 0)
    (O.reindex RealPoint.member) rfl (fun a z hz => within (range a.member hz)) (fun a => a.early_started)
    ((flat.reindex RealPoint.member).later (start' := low) fun a => a.early_cut.le) RealPoint.ready
    lowBefore (fun a => a.early_cut.le) (fun _ => analyticOnNhd_const) (fun _ _ _ _ => by simp) (fun _ _ _ => rfl)
  have startEq (a : κ) : (B.test a).geometry.commonStart = low a := startB a a.early_cut a.early_ready
  have explicitB (a : κ) : ExplicitPath (B.test a).path ((B.test a).workingAnchor - W'.backstep) := by
    refine ((explicit a.member).of_same (data a).2.1 (data a).2.2.1 ((same a).2.1.trans (explicit a.member).free_marks)
      (same a).1.le (A.test a.member).path_backstep).mono ?_
    rw [← (B.test a).geometry_backstep]
    exact a.early_cut.le.trans (data a).2.2.2.2.2.1
  let O' := O.reindex (κ := κ) RealPoint.member
  have anchorEq : (fun a : κ => (B.test a).path.anchor) = fun a => (A.test a.member).path.anchor :=
    funext fun a => (data a).2.2.1
  have flat' : O'.SlowAbout (fun a => (B.test a).path.anchor) (fun a => (B.test a).workingAnchor - W'.backstep) := by
    rw [anchorEq]
    refine (flat.reindex RealPoint.member).later fun a => ?_
    rw [← (B.test a).geometry_backstep, startEq]
    exact a.early_cut.le
  obtain ⟨far₁, common₁, S, _, paidS⟩ := serve B le_rfl le_rfl (by change (R₁.backstep + W.backstep) / 2 < W.backstep; linarith)
    explicitB O' box compact fit within (fun a => range a.member) flat'
  obtain ⟨far₂, common₂, pays⟩ := floors far₁ common₁
  obtain ⟨H₅, common₅, rayReady⟩ := CommonFar.exists_readyRay A common₂
  let far : RateThreshold m := ⟨H.comparisons ++ H₅.comparisons⟩
  let point (a : RealPoint K A O far (gap + 1)) : κ := a.weaken fun e he => List.mem_append_left _ he
  have readyB (a : RealPoint K A O far (gap + 1)) (u : ℝ) (late : a.lower - (gap + 1) < u) :
      far₁.Ready (B.test (point a)).path u := by
    have ready₅ : H₅.Ready (A.test a.member).path (a.lower - (gap + 1)) :=
      fun e he => a.early_ready e (List.mem_append_right _ he)
    exact pays (point a) u (by rw [startEq]; exact late) (rayReady a.member _ a.early_cut ready₅ u late.le)
  have rayB (a : RealPoint K A O far (gap + 1)) {u : ℝ} (late : a.lower - (gap + 1) ≤ u) :
      FreeRay K (B.test (point a)).path u := fun t past => by
    rw [(data (point a)).2.1]
    exact a.early_ray t (by linarith)
  have before (a : RealPoint K A O far (gap + 1)) := a.before
  let index (a : RealPoint K A O far (gap + 1)) : RealPoint K B O' far₁ gap := {
    member := point a
    time := a.time
    lower := a.lower
    before := a.before
    cut := (B.test (point a)).geometry_backstep.ge.trans ((startEq (point a)).le.trans (by
      change a.lower - (gap + 1) ≤ a.lower
      linarith))
    started := a.started
    ray := rayB a (by linarith)
    ready := readyB a a.time (by linarith [before a])
    early_cut := (B.test (point a)).geometry_backstep.ge.trans_lt ((startEq (point a)).le.trans_lt (by
      change a.lower - (gap + 1) < a.lower - gap
      linarith))
    early_started := by
      have := a.early_started
      change O.start a.member ≤ a.lower - gap
      linarith
    early_ray := rayB a (by linarith)
    early_ready := readyB a _ (by linarith) }
  refine ⟨far, common.append common₅, {
    actual := S.actual.reindex index
    free_log := fun a => (S.free_log (index a)).trans (data (point a)).2.1
    anchor := fun a => (S.anchor (index a)).trans (data (point a)).2.2.1
    path_start := fun a => (S.path_start (index a)).trans (same (point a)).1.le
    marks := fun a => (S.marks (index a)).trans (freeMarks_of_marks (same (point a)).2.1)
    free_reference := fun a l => (S.free_reference (index a) l).trans ((same (point a)).2.2 l)
    joins := fun a => S.joins (index a)
    side_power := fun a => S.side_power (index a)
    buffers := fun a => S.buffers (index a)
    ordinary := fun a => S.ordinary (index a)
    started := fun a => S.started (index a)
    before := fun a => S.before (index a)
    references := fun a t past => S.references (index a) t past
    angular := S.angular.elim fun p h => ⟨p, h.1, fun a => h.2 (index a)⟩
    taylor := S.taylor.map fun T => {
      constant := T.constant
      constant_positive := T.constant_positive
      smallJets := T.smallJets
      real_jet_bound := fun a => T.real_jet_bound (index a)
      positive_jet_small := fun L a => T.positive_jet_small L (index a)
      comparison := fun a => T.comparison (index a) }
    seed := fun a => S.seed (index a)
    lifts := fun a => (S.lifts (index a)).trans (congrArg mark (data (point a)).2.1)
    real_lift := fun a => S.real_lift (index a)
    levels := fun late commonLate => ?_ }, reindex paidS index⟩
  obtain ⟨late₁, commonLate₁, floors₁⟩ := S.levels late commonLate
  obtain ⟨late₂, commonLate₂, floors₂⟩ := floors late₁ commonLate₁
  exact ⟨late₂, commonLate₂, fun a ready =>
    floors₁ (index a) (floors₂ (point a) a.time (data (point a)).2.2.2.2.2.2.1 ready)⟩

#print axioms windowRoomRays_of_ordersAt_withReceipt
#print axioms windowRoomRays_of_explicitAt_withReceipt

end Hilbert16.CleanRoom
