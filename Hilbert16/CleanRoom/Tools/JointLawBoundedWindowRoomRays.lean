import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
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
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # Room bounds over real columns of bounded ordinary strips -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {K : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}

set_option maxHeartbeats 2000000 in
/-- The service of a request with the bounds of its rooms serves the request at the far real points with a history of one
gap of strip tests at or after the anchors of their paths, a step and one backstep after the starts of the strips, with
the same bounds, for every step beyond a lead fixed with the request; the gap is fixed with the request. The served tests
start at the later of the lower end and one backstep before the point, so exactly one backstep before the point when the
lower end lies at least a step earlier.
Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`; `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`. -/
theorem windowRoomRaysBounded_at_fixedLead {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} (N : RealNeighbourhood K near) {depth : RayDepth K}
    (slow : WindowBackgroundsIn K near order) (large : 2 < power) (anchors : PacketRegimeWitness C₀) :
    ∃ jets₂ : ℕ, ∀ {jets₁ : ℕ} {W : PacketRequest m n k b} {side lead : ℝ},
      0 ≤ lead → WindowServesRoomsAt K mark order power near depth jets₁ W side lead →
        let gap := lead + 1
        ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι), max jets₂ (2 * jets₁ + 2) ≤ R₁.jetOrder →
          max jets₂ (2 * jets₁ + 2) ≤ R₁.taylorOrder →
          (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) → ∀ step : ℝ, lead < step →
          ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
            box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
            O.SlowAbout (fun i => (A.test i).path.anchor) O.start →
            ∃ far : RateThreshold m, CommonFar A far ∧
              ∃ (X : PointRays K mark power W A O far
                (Subtype.val : AnchoredPoint K A O far gap (W.backstep + step) → RealPoint K A O far gap)) (D : ℝ),
                0 < D ∧ RaysBounded X.actual side depth D ∧
                (∀ a, a.1.time - W.backstep ≤ (X.actual.test a).geometry.commonStart) ∧
                ∃ E : RateThreshold m, CommonFar A E ∧ ∀ a : AnchoredPoint K A O far gap (W.backstep + step),
                  (A.test a.1.member).workingAnchor - R₁.backstep < a.1.lower →
                  a.1.lower ≤ a.1.time - W.backstep - step →
                  E.Ready (A.test a.1.member).path a.1.lower → E.Ready (A.test a.1.member).path (a.1.time - W.backstep) →
                  (X.actual.test a).geometry.commonStart = a.1.time - W.backstep := by
  obtain ⟨jets₂, slowly⟩ := slow
  refine ⟨jets₂, fun {jets₁} {W} {side} {lead} lead0 families => ?_⟩
  intro gap n₁ b₁ R₁ ι A jetOrder taylorOrder explicit step leadStep O box compact fit within range flat
  have tuned (i : ι) := (explicit i).tuned
  have stepPos : 0 < step := lead0.trans_lt leadStep
  let W' : PacketRequest m n k b := { W with
    minimumSideWeight := max side 1
    minimumSideWeight_positive := zero_lt_one.trans_le (le_max_right _ _)
    maximumJoinEpsilon := fun j => W.maximumJoinEpsilon j / 4
    maximumJoinEpsilon_positive := fun j => div_pos (W.maximumJoinEpsilon_positive j) four_pos
    jetOrder := jets₁
    taylorOrder := jets₁
    backstep := R₁.backstep + 1
    backstep_positive := by linarith [R₁.backstep_positive] }
  obtain ⟨M, H₂, positive, common₂, small⟩ := slowly A ((le_max_left _ _).trans jetOrder)
    ((le_max_left _ _).trans taylorOrder) tuned O box compact fit range flat
  obtain ⟨size, sizePositive, prescribe⟩ := exists_prescribedJets (m := m) order O.width_positive positive
  have wanted : 2 * jets₁ + 2 ≤ R₁.jetOrder := (le_max_right _ _).trans jetOrder
  obtain ⟨H₃, common₃, member⟩ := StripEstimates.prescribedFamily_atLower anchors A W'
    (StripEstimates.of_orders anchors A (by omega) tuned (jets₁ + jets₁) (by omega) O.width_positive)
    (by change R₁.backstep < R₁.backstep + 1; linarith) tuned sizePositive O.width_positive
  let first : RateThreshold m := ⟨H₂.comparisons ++ H₃.comparisons⟩
  let κ := AnchoredPoint K A O first (lead + 1) (W.backstep + step)
  have both (a : κ) := (RateThreshold.ready_append H₂ H₃).mp a.1.ready
  have bothEarly (a : κ) := (RateThreshold.ready_append H₂ H₃).mp a.1.early_ready
  -- the prescribed members start one gap before the lower ends of the points
  let low (a : κ) : ℝ := a.1.lower - (lead + 1)
  have lowBefore (a : κ) : low a < a.1.time := by
    have := a.1.before
    change a.1.lower - (lead + 1) < a.1.time
    linarith
  let jet (a : κ) (r : ℕ) (l : Fin m) : ℝ := iteratedDeriv r (fun s : ℝ => K.realBackgroundFunction
    (freePathInput (A.test a.1.member).path (O.reference a.1.member) s) l) a.1.time
  have functions (a : κ) := prescribe a.1.time (jet a) (fun r few l =>
    small a.1.member (low a) a.1.time (lowBefore a) a.1.early_cut.le a.1.early_started a.1.early_ray (both a).1 l r few)
  choose g analytic bounded real jets using functions
  obtain ⟨B, angular, -, data, same, exactB, floors⟩ := member κ (fun a => a.1.member) (fun a => a.1.time)
    low g (O.reindex fun a : κ => a.1.member) rfl (fun a z hz => within (range a.1.member hz))
    (fun a => a.1.early_started)
    ((flat.reindex fun a : κ => a.1.member).later (start' := low) fun a => a.1.early_started)
    (fun a => (both a).2) lowBefore (fun a => a.1.early_cut.le) analytic bounded real
  have startEq (a : κ) : (B.test a).geometry.commonStart = low a := exactB a a.1.early_cut (bothEarly a).2
  -- the prescribed members are explicit from their cuts, which lie after those of the given family
  have explicitB (a : κ) : ExplicitPath (B.test a).path ((B.test a).workingAnchor - W'.backstep) := by
    refine ((explicit a.1.member).of_same (data a).2.1 (data a).2.2.1
      ((same a).2.1.trans (explicit a.1.member).free_marks) (same a).1.le (A.test a.1.member).path_backstep).mono ?_
    rw [← (B.test a).geometry_backstep]
    exact a.1.early_cut.le.trans (data a).2.2.2.2.2.1
  have path (a : κ) (t : ℝ) : freePathInput (B.test a).path (O.reference a.1.member) t =
      freePathInput (A.test a.1.member).path (O.reference a.1.member) t := by
    simp only [freePathInput, (data a).2.1]
  -- the trials start at the later of the lower end and one backstep before the point
  let trialStart (a : κ) : ℝ := max a.1.lower (a.1.time - W.backstep)
  have lowerLe (a : κ) : a.1.lower ≤ trialStart a := le_max_left _ _
  have startLe (a : κ) : (B.test a).geometry.commonStart ≤ trialStart a := by
    rw [startEq a]
    change a.1.lower - (lead + 1) ≤ trialStart a
    linarith [lowerLe a]
  have anchorEq : (fun a : κ => (B.test a).path.anchor) = fun a => (A.test a.1.member).path.anchor :=
    funext fun a => (data a).2.2.1
  have flatB : (O.reindex (κ := κ) fun a => a.1.member).SlowAbout (fun a => (B.test a).path.anchor) low := by
    rw [anchorEq]
    exact (flat.reindex fun a : κ => a.1.member).later fun a => a.1.early_started
  let X : WindowFrameTrials K near order B := {
    tests := O.reindex fun a : κ => a.1.member
    box := box
    box_compact := compact
    box_near := fit
    range := fun a => range a.1.member
    sign := fun _ => true
    band := fun _ => K.firstBand
    point := fun a => (a.1.time : ℂ)
    usable := fun a => (data a).2.2.2.2.2.2.2.1 true K.firstBand K.firstBand_zero
    upward := fun a => by simp [signedHeight]
    start := trialStart
    start_before := fun a => by
      rw [Complex.ofReal_re]
      exact max_lt a.1.before (sub_lt_self _ W.backstep_positive)
    start_after := fun a => (B.test a).geometry_backstep.ge.trans (startLe a)
    slow := flatB.later (start' := trialStart) fun a => by
      change a.1.lower - (lead + 1) ≤ trialStart a
      linarith [lowerLe a]
    tests_started := fun a => a.1.started.trans (lowerLe a)
    real_room := fun a t past => by
      change freePathInput (B.test a).path (O.reference a.1.member) t ∈ _
      rw [path]
      exact freePathInput_mem N fit range a.1.ray a.1.member ((lowerLe a).trans_lt past)
    background_jets := fun a l r low => by
      change realJet r (fun t => (K.realBackgroundFunction
        (freePathInput (B.test a).path (O.reference a.1.member) t) l : ℂ)) (a.1.time : ℂ).re = _
      simp only [path, (data a).2.2.2.2.2.2.2.2, Complex.ofReal_re]
      rw [jets a r low l]
      exact congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) a.1.time }
  obtain ⟨far₁, commonFar₁, D, Dpos, admits⟩ := families B ((le_max_left _ _).trans le_rfl)
    (fun j => (mul_div_cancel₀ (W.maximumJoinEpsilon j) (four_ne_zero (α := ℝ))).le) le_rfl le_rfl
    angular explicitB 2 large (fun a => (data a).2.2.2.2.1.le) X fit within
    (fun a => by
      change (B.test a).path.anchor - W.backstep ≤ trialStart a
      rw [(data a).2.2.1]
      exact (sub_le_sub_right a.2.1 _).trans (le_max_right _ _))
  obtain ⟨far₂, commonFar₂, pays⟩ := floors far₁ commonFar₁
  obtain ⟨H₄, common₄, rayReady⟩ := CommonFar.exists_readyRay A commonFar₂
  let far : RateThreshold m := ⟨first.comparisons ++ H₄.comparisons⟩
  let index (a : AnchoredPoint K A O far (lead + 1) (W.backstep + step)) : κ :=
    ⟨a.1.weaken fun e he => List.mem_append_left _ he, a.2⟩
  -- the threshold of the service is ready on the prescribed members from the start of their histories on
  have rayAt (a : AnchoredPoint K A O far (lead + 1) (W.backstep + step)) (u : ℝ) (late : a.1.lower - (lead + 1) < u) :
      far₁.Ready (B.test (index a)).path u := by
    have ready₄ : H₄.Ready (A.test a.1.member).path (a.1.lower - (lead + 1)) :=
      fun e he => a.1.early_ready e (List.mem_append_right _ he)
    exact pays (index a) u (by rw [startEq]; exact late) (rayReady a.1.member _ a.1.early_cut ready₄ u late.le)
  -- every trial leads its start by the lead of the service
  have leads (a : AnchoredPoint K A O far (lead + 1) (W.backstep + step)) : X.LeadsBy far₁ lead (index a) := by
    have above : a.1.lower ≤ trialStart (index a) := lowerLe (index a)
    refine ⟨?_, rayAt a _ (by change a.1.lower - (lead + 1) < trialStart (index a) - lead; linarith),
      rayAt a _ (by change a.1.lower - (lead + 1) < trialStart (index a); linarith), ?_, fun t past => ?_⟩
    · rw [← (B.test (index a)).geometry_backstep, startEq]
      change a.1.lower - (lead + 1) < trialStart (index a) - lead
      linarith
    · exact flatB.later (start' := fun c => X.start c - lead) fun c => by
        have := lowerLe c
        change c.1.lower - (lead + 1) ≤ trialStart c - lead
        linarith
    · change freePathInput (B.test (index a)).path (O.reference (index a).1.member) t ∈ _
      rw [path]
      change trialStart (index a) - lead < t at past
      exact freePathInput_mem N fit range a.1.early_ray a.1.member (by linarith)
  obtain ⟨S, bounds, pathS, exactS⟩ := admits _ index fun a =>
    WindowFrameTrials.ServedWith.of_leads (rayAt a _ (by
      have := a.1.before
      change a.1.lower - (lead + 1) < a.1.time
      linarith)) le_rfl (leads a)
  have startAt (a : AnchoredPoint K A O far (lead + 1) (W.backstep + step)) :
      (S.actual.test a).geometry.commonStart = trialStart (index a) :=
    exactS lead le_rfl a (leads a)
  refine ⟨far, (common₂.append common₃).append common₄, {
    actual := S.actual
    free_log := fun a => (S.free_log a).trans (data (index a)).2.1
    anchor := fun a => (S.anchor a).trans (data (index a)).2.2.1
    path_start := fun a => (pathS a).trans (same (index a)).1.le
    marks := fun a => (S.marks a).trans (freeMarks_of_marks (same (index a)).2.1)
    free_reference := fun a l => (S.free_reference a l).trans ((same (index a)).2.2 l)
    joins := S.joins
    side_power := S.side_power
    ordinary := S.ordinary
    started := fun a => (lowerLe (index a)).trans (S.started a)
    before := fun a => by
      have h := S.before a
      change _ < (a.1.time : ℂ).re at h
      rwa [Complex.ofReal_re] at h
    references := S.references
    angular := S.angular
    taylor := S.taylor
    seed := S.seed
    lifts := fun a => (S.lifts a).trans (congrArg mark (data (index a)).2.1)
    real_lift := S.real_lift
    levels := fun late commonLate => ?_ }, D, Dpos, ⟨bounds.weight, bounds.buffer, bounds.positive, bounds.first⟩,
    fun a => (le_max_right _ _).trans (S.started a),
    first, common₂.append common₃, fun a _ lowEarly _ _ => ?_⟩
  · obtain ⟨late', commonLate', floors'⟩ := floors late commonLate
    refine ⟨late', commonLate', fun a ready e he => ?_⟩
    have same (l : Fin m) : (S.actual.test a).path.referenceLog l a.1.time =
        (B.test (index a)).path.referenceLog l a.1.time ∧
        (S.actual.test a).path.rate l a.1.time = (B.test (index a)).path.rate l a.1.time := by
      have h := And.intro (S.logarithm_eq a l) (S.rate_eq a l)
      change (S.actual.test a).path.referenceLog l (a.1.time : ℂ).re =
          (B.test (index a)).path.referenceLog l (a.1.time : ℂ).re ∧
        (S.actual.test a).path.rate l (a.1.time : ℂ).re = (B.test (index a)).path.rate l (a.1.time : ℂ).re at h
      rwa [Complex.ofReal_re] at h
    rw [rateEval_eq_of_at (fun l => (same l).1) (fun l => (same l).2) e.1 (commonLate e he).clockFree]
    exact floors' (index a) a.1.time (data (index a)).2.2.2.2.2.2.1 ready e he
  · -- the exact start
    rw [startAt a]
    change max a.1.lower (a.1.time - W.backstep) = a.1.time - W.backstep
    exact max_eq_right (by linarith)

/-- The service of a request with the bounds of its rooms serves the request at the far real points with a history of one
gap of strip tests at or after the anchors of their paths, at some number of jets. Source: `02-flags.tex:581–634`;
`03-separation.tex:276–277`; `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`. -/
theorem windowRoomRaysBounded_of_orders {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} (N : RealNeighbourhood K near) {depth : RayDepth K} {W : PacketRequest m n k b}
    (serves : ∃ (side lead : ℝ) (jets : ℕ), 0 ≤ lead ∧ WindowServesRoomsAt K mark order power near depth jets W side lead) (slow : WindowBackgroundsIn K near order) (large : 2 < power)
    (anchors : PacketRegimeWitness C₀) :
    ∃ (jets : ℕ) (side lead gap : ℝ), 0 ≤ lead ∧ 0 ≤ gap ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) → ∀ step : ℝ, lead < step →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
          box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
          O.SlowAbout (fun i => (A.test i).path.anchor) O.start →
          ∃ far : RateThreshold m, CommonFar A far ∧
            ∃ (X : PointRays K mark power W A O far
              (Subtype.val : AnchoredPoint K A O far gap (W.backstep + step) → RealPoint K A O far gap)) (D : ℝ),
              0 < D ∧ RaysBounded X.actual side depth D ∧
              (∀ a, a.1.time - W.backstep ≤ (X.actual.test a).geometry.commonStart) ∧
              ∃ E : RateThreshold m, CommonFar A E ∧ ∀ a : AnchoredPoint K A O far gap (W.backstep + step),
                (A.test a.1.member).workingAnchor - R₁.backstep < a.1.lower →
                a.1.lower ≤ a.1.time - W.backstep - step →
                E.Ready (A.test a.1.member).path a.1.lower → E.Ready (A.test a.1.member).path (a.1.time - W.backstep) →
                (X.actual.test a).geometry.commonStart = a.1.time - W.backstep := by
  obtain ⟨side, lead, jets₁, lead0, families⟩ := serves
  obtain ⟨jets₂, rays⟩ := windowRoomRaysBounded_at_fixedLead (mark := mark) (depth := depth) N slow large anchors
  exact ⟨max jets₂ (2 * jets₁ + 2), side, lead, lead + 1, lead0, by linarith, rays lead0 families⟩

#print axioms windowRoomRaysBounded_at_fixedLead
#print axioms windowRoomRaysBounded_of_orders

end Hilbert16.CleanRoom
