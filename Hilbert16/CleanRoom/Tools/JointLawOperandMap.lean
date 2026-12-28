import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.RawPackets.Pending.FrameAtomFlagSeed
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # A scalar which is computed from one member of a list

A loose evaluation map gives the estimates of a scalar from those of one operand on the same family, at a prepared
demand. The sources of the scalar are those of the operand, its factors are bounded by those of the operand and its
safe columns are those of the operand. The canonical truncations are used for the scalar, and the truncations of the
backgrounds are those of the operand. When the demands on the scalar have a closure under the children of their
transitions, the map is a rule which adds the scalar to a list.
Source: `03-separation.tex:91–112,132–205,1107–1115,1146–1162`; `04-calculus.tex:34–77,95–158,288–402,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k u v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

/-! ### Estimates which come from one operand -/

/-- The estimates `B'` of a scalar come from the estimates `B` of its operand on the same paths.
Source: `03-separation.tex:132–205`; `04-calculus.tex:95–127,288–354,407–452`. -/
structure OperandOutput {P Z : FrameAtom C} {R₁ R₂ : PacketRequest m n k b} {A₁ : ControlledPacketTests F b R₁ ι}
    {A₂ : ControlledPacketTests F b R₂ ι} {E : ∀ i, PacketEvaluation P.core (A₁.test i)}
    (B : DifferentiatedPacketBounds A₁ E) {E' : ∀ i, PacketEvaluation Z.core (A₂.test i)}
    (B' : DifferentiatedPacketBounds A₂ E') : Prop where
  lift : ∀ i, (E' i).lift = (E i).lift
  safe : ∀ i v, SafeColumn (E i) B.threshold B.constant v → SafeColumn (E' i) B'.threshold B'.constant v
  sources : ∀ s' : PacketSourceIndex B'.toUniformPacketBounds, s'.term.mechanism.joinIndex = none →
    ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = none ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      s'.active ⊆ s.active ∧ ∀ z ∈ s'.active, s'.term.cost z = s.term.cost z
  joins : ∀ (s' : PacketSourceIndex B'.toUniformPacketBounds) (j : Fin m), s'.term.mechanism.joinIndex = some j →
    ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j ∧
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧ s'.active ⊆ s.active ∧
      B.joinReserve * (s.term.precision * s.term.costLower) ≤
        B'.joinReserve * (s'.term.precision * s'.term.costLower)
  cross : CrossFactorTransport B B'
  transition : ∀ t ht, (B'.transition t ht).truncation =
    sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget
  background : ∀ l sign j t ht ht' matchAt, (B'.background_transition l sign j t ht matchAt).truncation =
    moveCut (sameAtlas P Z) (B.background_transition l sign j t ht' matchAt).truncation

/-- The estimates of the scalar at fewer demands come from the same operand. -/
theorem OperandOutput.read {P Z : FrameAtom C} {R₁ R₂ R₃ : PacketRequest m n k b} {A₁ : ControlledPacketTests F b R₁ ι}
    {A₂ : ControlledPacketTests F b R₂ ι} {A₃ : ControlledPacketTests F b R₃ ι}
    {E : ∀ i, PacketEvaluation P.core (A₁.test i)} {B : DifferentiatedPacketBounds A₁ E}
    {E' : ∀ i, PacketEvaluation Z.core (A₂.test i)} {B' : DifferentiatedPacketBounds A₂ E'}
    {E'' : ∀ i, PacketEvaluation Z.core (A₃.test i)} {B'' : DifferentiatedPacketBounds A₃ E''}
    (out : OperandOutput B B') (reads : ReadsEstimates B' B'')
    (small : ∀ t ∈ R₃.transitions, t ∈ R₂.transitions) : OperandOutput B B'' where
  lift i := (reads.lift i).trans (out.lift i)
  safe i v h := reads.column i v (out.safe i v h)
  sources s'' none := by
    obtain ⟨s', member, sign, band, join, cost, _, active⟩ := reads.source s''
    obtain ⟨s, noneAt, member', sign', band', active', cost'⟩ := out.sources s' (join.symm.trans none)
    exact ⟨s, noneAt, member'.trans member, sign'.trans sign, band'.trans band, fun z hz => active' (active z hz),
      fun z hz => (congrFun cost z).trans (cost' z (active z hz))⟩
  joins s'' j some := by
    obtain ⟨s', member, sign, band, join, _, reserve, active⟩ := reads.source s''
    obtain ⟨s, someAt, member', sign', band', active', reserve'⟩ := out.joins s' j (join.symm.trans some)
    exact ⟨s, someAt, member'.trans member, sign'.trans sign, band'.trans band, fun z hz => active' (active z hz),
      reserve'.trans reserve.ge⟩
  cross := by
    obtain ⟨κ, offset, hκ, hoffset, cutoffs, joins⟩ := out.cross
    exact ⟨κ, offset, hκ, hoffset,
      fun η c η' c' hη hc hη' hc' i sign j z cost hz scales h =>
        reads.factors _ _ _ _ _ _ _ (cutoffs η c η' c' hη hc hη' hc' i sign j z cost hz scales h),
      fun η c hη hc w i sign j z h => reads.join_factors _ _ _ _ _ _ _ (joins η c hη hc w i sign j z h)⟩
  transition t ht := (reads.transition t (small t ht) ht).trans (out.transition t (small t ht))
  background l sign j t ht ht' matchAt := (reads.background l sign j t (small t ht) ht matchAt).trans
    (out.background l sign j t (small t ht) ht' matchAt)

variable {W : ListRequest m n k u b} {A : ControlledPacketTests F b W.controls ι} {L : Fin u → FrameAtom C}
  {B : OwnEstimates W A L}

/-- Estimates which come from one member of an estimated list are those of a new member.
Source: `03-separation.tex:149–205`; `04-calculus.tex:407–452`. -/
theorem ListMember.of_operand {Z : FrameAtom C} {e : Fin u} {U : PacketRequest m n k b}
    {E' : ∀ i, PacketEvaluation Z.core ((A.withItems U).test i)} {B' : DifferentiatedPacketBounds (A.withItems U) E'}
    (out : OperandOutput (P := L e) (B.bounds e) B') (rates : CommonFar A A.threshold) {g : PacketRequest m n k b → ℝ}
    (growth : ∀ Q, Q.Refines (W.controls.withItems U) → PacketLabelGrowth (A.withItems U) E' Q (g Q)) :
    ∃ (cut : RateThreshold m) (M : ListMember B cut Z U g), CommonFar A cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧ M.evaluation = E' ∧
      ∀ {S} {E'' : ∀ i, PacketEvaluation Z.core ((A.withItems S).test i)}
        {B'' : DifferentiatedPacketBounds (A.withItems S) E''}, ReadsEstimates M.bounds B'' → ReadsEstimates B' B'' := by
  refine ⟨B'.threshold, {
    evaluation := E'
    bounds := B'
    growth := growth
    ready := fun _ _ h => h
    own_losses := numericalSourceLosses_of_rate_family E' B' rates
    source_origin := fun src => ?_
    factor_transport := ?_
    source_room := fun src j hj => ?_
    column := fun i v h => out.safe i v (h e) }, fun d hd => ?_, B'.threshold_expressions, rfl, fun reads => reads⟩
  · rcases joined : src.term.mechanism.joinIndex with _ | j
    · obtain ⟨s, none, member, sign, band, active, cost⟩ := out.sources src joined
      exact ⟨e, s, member, sign, band, none.symm, fun z hz _ => ⟨active hz, fun _ => cost z hz⟩⟩
    · obtain ⟨s, some, member, sign, band, active, _⟩ := out.joins src j joined
      exact ⟨e, s, member, sign, band, some.symm, fun z hz _ => ⟨active hz, fun h => (Option.some_ne_none j h).elim⟩⟩
  · obtain ⟨κ, offset, hκ, hoffset, cutoffs, joins⟩ := out.cross
    exact ⟨κ, offset, hκ, hoffset,
      fun η c η' c' hη hc hη' hc' i sign j z cost _ hz _ scales h =>
        cutoffs η c η' c' hη hc hη' hc' i sign j z cost hz scales (h e),
      fun η c hη hc w i sign j z _ h => joins η c hη hc w i sign j z (h e)⟩
  · obtain ⟨s, some, member, _, _, _, reserve⟩ := out.joins src j hj
    have h := B.join_room e s j some
    generalize (B.bounds e).joinReserve * (s.term.precision * s.term.costLower) = room at h reserve
    rw [member] at h
    exact h.trans reserve
  · obtain ⟨t, ht, same⟩ := B'.threshold_expressions d hd
    exact same ▸ rates t ht

/-! ### Rules of one operand -/

/-- The demand on the output with the side weight which the growth of the operand needs.
Source: `03-separation.tex:93–103,142–147`; `04-calculus.tex:59–77`. -/
def raisedDemand {P Q : PacketCore Tag F n b} (M : LooseEvaluationMap P Q) (G : PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  R.raiseSideWeight (M.sideNeed R (G (M.prepare R)))

/-- A scalar which is computed from one operand by a loose evaluation map, with the cutoffs of the operand and with a
closure of the demands. The estimates at the overlay of a demand come from the operand.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:95–158,288–402,407–452`. -/
structure OperandMap (P Z : FrameAtom C) extends DemandClosure Z.core where
  map : LooseEvaluationMap P.core Z.core
  prepare_items : ∀ {R R'}, R.SameItems R' → (map.prepare R).SameItems (map.prepare R')
  /-- The items and the words of the preparation read, of a request, only its items of a list and its words: not the
  ordinary room and not the numerical controls. -/
  prepare_listItems : ∀ {R R'}, R.SameListItems R' → R'.derivatives = R.derivatives →
    (map.prepare R).SameListItems (map.prepare R') ∧ (map.prepare R').derivatives = (map.prepare R).derivatives
  prepare_before : ∀ {R R'}, R.SameBeforeCeiling R' → (map.prepare R).SameBeforeCeiling (map.prepare R')
  /-- The preparation asks no higher order. -/
  prepare_orders : ∀ R, (map.prepare R).jetOrder ≤ R.jetOrder ∧ (map.prepare R).taylorOrder ≤ R.taylorOrder
  cutoffs : Z.core.Cutoff ≃ P.core.Cutoff
  cutoff_same : ∀ c, Z.core.cutoff c = P.core.cutoff (cutoffs c)
  ordinary : P.core.ordinaryDomain ⊆ Z.core.ordinaryDomain
  estimates : ∀ {ι : Type} (R O : PacketRequest m n k b) (paid : (map.prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P.core (A.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A E), PacketLabelGrowth A E (map.prepare R) K →
    map.sideNeed R K ≤ R.minimumSideWeight →
    ∃ (E' : ∀ i, PacketEvaluation Z.core
        ((A.weaken (PacketRequest.overlay_refines_right ((map.refines R).trans paid)) rfl).test i))
      (B' : DifferentiatedPacketBounds
        (A.weaken (PacketRequest.overlay_refines_right ((map.refines R).trans paid)) rfl) E'),
      OperandOutput B B' ∧
      (∀ i c, (E' i).cutoffDomain c ⊆ (E i).cutoffDomain (cutoffs c) ∧ ∀ word z, z ∈ (E' i).cutoffDomain c →
        ((E' i).cutoff c).jet word z = ((E i).cutoff (cutoffs c)).jet word z) ∧
      ∀ Q K', Q.GrowthExtension R → PacketLabelGrowth A E (map.prepare Q) K' →
        PacketLabelGrowth (A.weaken (PacketRequest.overlay_refines_right ((map.refines R).trans paid)) rfl) E' Q
          (map.growthTransport Q K')

namespace OperandMap

variable {P Z : FrameAtom C} (f : OperandMap P Z) {G : PacketRequest m n k b → ℝ}

/-- The demand on the operand. Source: `04-calculus.tex:46–77,95–109`. -/
def need (G : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  f.map.prepare (raisedDemand f.map G R)

/-- The growth of the scalar. Source: `03-separation.tex:93–103`; `04-calculus.tex:288–306`. -/
def growth (G : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) : ℝ :=
  f.map.growthTransport R (G (f.map.prepare R))

theorem need_eq (G : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) :
    f.need G R = (f.map.prepare R).raiseSideWeight (f.map.sideNeed R (G (f.map.prepare R))) :=
  f.map.prepare_raiseSideWeight R _

theorem refines_raised (R : PacketRequest m n k b) : R.Refines (raisedDemand f.map G R) :=
  (R.growthExtension_raiseSideWeight _).refines

theorem prepare_refines_need (R : PacketRequest m n k b) : (f.map.prepare R).Refines (f.need G R) := by
  rw [need_eq]
  exact ((f.map.prepare R).growthExtension_raiseSideWeight _).refines

theorem growth_sameShape (shape : ∀ Q Q', Q.SameGrowthShape Q' → G Q = G Q') (Q Q' : PacketRequest m n k b)
    (same : Q.SameGrowthShape Q') : f.growth G Q = f.growth G Q' := by
  obtain ⟨transport, prepared⟩ := f.map.growthControlInvariant Q Q' same
  exact (transport _).trans (congrArg _ (shape _ _ prepared))

/-- The determinations of the operand which an occurrence of the scalar reads.
Source: `04-calculus.tex:90–109,223–241`. -/
theorem seed_exists {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketFlagEvaluation Z.core T) :
    ∃ src : PacketFlagEvaluation P.core T, src.lift = E.lift ∧
      ∀ c, src.cutoffDomain (f.cutoffs c) = E.cutoffDomain c ∧
        ∀ word z, (src.cutoff (f.cutoffs c)).jet word z = (E.cutoff c).jet word z := by
  let atom : FrameAtom Z.core := {
    core := P.core
    backgroundAtlas_frame := sameAtlas P Z
    background_frame := P.background_frame.trans Z.background_frame.symm
    logarithm_frame := P.logarithm_frame.trans Z.logarithm_frame.symm
    realLift_frame := P.realLift_frame.trans Z.realLift_frame.symm
    freeDomain_frame := P.freeDomain_frame.trans Z.freeDomain_frame.symm }
  obtain ⟨src, bands⟩ := Hilbert16.RawPackets.frameAtom_flagSeed_exists atom T E
  have move : ∀ c' : P.core.Cutoff, Z.core.cutoff (f.cutoffs.symm c') = P.core.cutoff c' :=
    fun c' => (f.cutoff_same _).trans (congrArg _ (f.cutoffs.apply_symm_apply c'))
  refine ⟨{ src with
    cutoffDomain := fun c' => E.cutoffDomain (f.cutoffs.symm c')
    cutoff := fun c' => move c' ▸ E.cutoff (f.cutoffs.symm c') }, bands, fun c => ?_⟩
  have back := f.cutoffs.symm_apply_apply c
  have jets : ∀ (c₀ : Z.core.Cutoff) (h : c₀ = c) (g : LiftedFunction Tag (n + k)) (same : Z.core.cutoff c₀ = g)
      (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      (same ▸ E.cutoff c₀ : LiftedEvaluation g (E.cutoffDomain c₀) T.input).jet word z = (E.cutoff c).jet word z := by
    rintro c₀ rfl g rfl word z
    rfl
  exact ⟨congrArg E.cutoffDomain back, fun word z => jets _ back _ (move _) word z⟩

set_option maxHeartbeats 800000 in
/-- A scalar which is computed from a member of an estimated list, at its own demands.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,288–402,407–452`. -/
theorem member_exists {B : OwnEstimates W A L} {e : Fin u} (same : L e = P)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G Q = G Q') (rates : CommonFar A A.threshold)
    (grows : ∀ Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (B.evaluation e) Q (G Q))
    (S : PacketRequest m n k b) (paid : (f.need G S).Refines (W.member e)) :
    ∃ (cut : RateThreshold m) (M : ListMember B cut Z S (f.growth G)), CommonFar A cut ∧
      (∀ d ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      (∀ i, (M.evaluation i).lift = (B.evaluation e i).lift) ∧
      (∀ i c, (M.evaluation i).cutoffDomain c ⊆
          (evaluationCastCore (congrArg FrameAtom.core same) (B.evaluation e i)).cutoffDomain (f.cutoffs c) ∧
        ∀ word z, z ∈ (M.evaluation i).cutoffDomain c → ((M.evaluation i).cutoff c).jet word z =
          ((evaluationCastCore (congrArg FrameAtom.core same) (B.evaluation e i)).cutoff (f.cutoffs c)).jet word z) ∧
      (∀ t ht, (M.bounds.transition t ht).truncation =
        sourcePrefixTruncation Z.core.tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht ht' matchAt, (M.bounds.background_transition l sign j t ht matchAt).truncation =
        moveCut (sameAtlas (L e) Z) ((B.bounds e).background_transition l sign j t ht' matchAt).truncation := by
  subst same
  let R := raisedDemand f.map G S
  let O := W.member e
  have whole : R.Refines O := (f.map.refines R).trans paid
  have raised : f.map.prepare R = (f.map.prepare S).raiseSideWeight (f.map.sideNeed S (G (f.map.prepare S))) :=
    f.need_eq G S
  have constant : G (f.map.prepare R) = G (f.map.prepare S) := shape _ _ (by rw [raised]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have side : f.map.sideNeed R (G (f.map.prepare R)) ≤ R.minimumSideWeight := by
    rw [constant]
    exact (f.map.sideNeed_raiseSideWeight S _ _).le.trans (le_max_right _ _)
  let U := R.overlay O
  let Good (T : ControlledPacketTests F b (W.controls.withItems U) ι) : Prop :=
    ∃ (E' : ∀ i, PacketEvaluation Z.core (T.test i)) (B' : DifferentiatedPacketBounds T E'),
      OperandOutput (P := L e) (B.bounds e) B' ∧
      (∀ i c, (E' i).cutoffDomain c ⊆ (B.evaluation e i).cutoffDomain (f.cutoffs c) ∧
        ∀ word z, z ∈ (E' i).cutoffDomain c →
          ((E' i).cutoff c).jet word z = ((B.evaluation e i).cutoff (f.cutoffs c)).jet word z) ∧
      ∀ Q, Q.Refines (W.controls.withItems U) → PacketLabelGrowth T E' Q (f.growth G Q)
  have fits : (W.controls.withItems U).Refines (W.controls.withItems (W.items e)) :=
    PacketRequest.overlay_refines_right (S := R) (Q := O) whole
  have good : Good ((A.withItems (W.items e)).weaken fits rfl) := by
    obtain ⟨E', B', out, cutoffs, labels⟩ :=
      f.estimates R O paid (A.withItems (W.items e)) (B.evaluation e) _ (B.bounds e) (grows _ paid) side
    refine ⟨E', B', out, cutoffs, fun Q small => ?_⟩
    have inside : (Q.overlay R).Refines R :=
      ⟨small.1, Finset.Subset.refl _, small.2.2.1, small.2.2.2.1, le_rfl, fun _ => le_rfl, small.2.2.2.2.2.2.1,
        Finset.Subset.refl _, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
    have extension : (Q.overlay R).GrowthExtension R := ⟨inside, rfl, small.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have grown := labels (Q.overlay R) _ extension
      (grows _ ((f.map.prepare_growthExtension _ _ extension).refines.trans paid))
    have equal : f.growth G (Q.overlay R) = f.growth G Q := f.growth_sameShape shape _ _ ⟨rfl, rfl, rfl, rfl⟩
    rw [← equal]
    exact PacketLabelGrowth.of_sameShape (L := Q) (L' := Q.overlay R) ⟨rfl, rfl, rfl, rfl⟩ grown
  have placed : Good (A.withItems U) := cast (congrArg Good (withItems_weaken A fits)) good
  obtain ⟨E', B', out, cutoffs, labels⟩ := placed
  have demands : (W.controls.withItems S).Refines (W.controls.withItems U) := by
    have inner := (refines_iff.mp whole).2
    exact DemandsIn.refines ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, inner.normalizations, inner.named⟩
  obtain ⟨cut, M, far, names, evaluation, reading⟩ := ListMember.of_operand out rates labels
  obtain ⟨M', reads⟩ := M.restrict demands
  have read := reading reads
  have last := out.read read fun _ h => h
  refine ⟨cut, M', far, names, last.lift, fun i c => ?_, last.transition, last.background⟩
  obtain ⟨inside, jets⟩ := cutoffs i c
  have domain := (read.cutoffDomain i c).subset
  exact ⟨domain.trans inside, fun word z hz => (read.cutoff i c word z).trans (jets word z (domain hz))⟩

variable {Y : Fin v → FrameAtom C}

set_option maxHeartbeats 800000 in
/-- A scalar which is computed from one member of a list, as a rule.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:46–77,95–158,288–402,407–452`. -/
def rule {V : ServedChart C} {x : Fin v} (f : OperandMap (Y x) Z) (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q') : ListRule V Y G Z (f.growth (G x)) where
  toDemandClosure := f.toDemandClosure
  Slot := Unit
  slots := inferInstance
  operand := fun _ => x
  top := ()
  need := fun _ R => f.need (G x) R
  backgrounds := some ()
  need_pays _ R := by
    have controls := f.map.controlsLoose (raisedDemand f.map (G x) R)
    exact ⟨(f.refines_raised R).trans (f.map.refines _), fun p h => controls.angularBufferPowers ▸ h,
      controls.safeIntervalLength.le, controls.collarWindowConstant.ge⟩
  need_top _ R := PacketRequest.refines_refl _
  need_joins _ R := (f.map.controlsLoose (raisedDemand f.map (G x) R)).retainedJoins
  need_ceilings _ R := (f.map.controlsLoose (raisedDemand f.map (G x) R)).maximumJoinEpsilon
  need_items _ {R R'} h := by
    have prepared := f.prepare_items h
    rw [f.need_eq, f.need_eq]
    exact ⟨prepared.labels, prepared.retainedJoins, prepared.domainUses, prepared.transitions, prepared.normalizations,
      prepared.ordinary, prepared.ordinaryDomainRequirements⟩
  need_listItems _ {R R'} h words := by
    have prepared := f.prepare_listItems (R := raisedDemand f.map (G x) R) (R' := raisedDemand f.map (G x) R')
      ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩ words
    change (f.map.prepare (raisedDemand f.map (G x) R)).SameListItems (f.map.prepare (raisedDemand f.map (G x) R')) ∧
      (f.map.prepare (raisedDemand f.map (G x) R')).derivatives = (f.map.prepare (raisedDemand f.map (G x) R)).derivatives
    exact prepared
  need_before _ {R R'} h := by
    have prepared := f.prepare_before (R := raisedDemand f.map (G x) R) (R' := raisedDemand f.map (G x) R')
      ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder,
        h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary,
        h.ordinaryDomainRequirements⟩
    change (f.map.prepare (raisedDemand f.map (G x) R)).SameBeforeCeiling (f.map.prepare (raisedDemand f.map (G x) R'))
    exact prepared
  need_orders _ R := f.prepare_orders (raisedDemand f.map (G x) R)
  need_normalizations _ R := (f.map.controlsLoose (raisedDemand f.map (G x) R)).normalizations.subset
  need_transitions _ R S := f.map.prepare_transitions (raisedDemand f.map (G x) R) (raisedDemand f.map (G x) S)
  need_fits _ R S B room paid later smaller larger fit := by
    have base : (f.map.prepare R).Refines B := (f.prepare_refines_need R).trans paid
    have inside := (refines_iff.mp ((f.map.refines R).trans base)).2
    have h := f.map.prepare_roomFit.prepare_roomFits R S (B.withRoom room) later
      (fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, inside.normalizations, inside.named⟩ subset_rfl)
      (refines_withRoom base smaller larger)
    rw [f.need_eq]
    exact h
  need_keeps {R S B room} paid later smaller larger fit inner outer := by
    have base : (f.map.prepare R).Refines B := (f.prepare_refines_need R).trans paid
    have inside := (refines_iff.mp ((f.map.refines R).trans base)).2
    have h := f.map.prepare_keepsIn R S (B.withRoom room) later inner outer
      (fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, inside.normalizations, inside.named⟩ subset_rfl)
      (refines_withRoom base smaller larger)
    rw [f.need_eq]
    exact h
  ordinary t read := f.ordinary (read ())
  side _ := 1
  ceil _ _ := 1
  side_positive _ := one_pos
  ceil_positive _ _ := one_pos
  side_shape _ _ _ := rfl
  ceil_shape _ _ _ := rfl
  ceil_band _ _ _ _ := rfl
  reply {u W ι} A _ _ S _ _ E := by
    choose src lifts reads using fun i => f.seed_exists (E i)
    refine ⟨fun _ i => src i, fun _ i => lifts i, ?_⟩
    intro L B place same rates sameLift liftE G' grows growths paid agree _ _
    obtain ⟨cut, M, far, names, lift, cutoffs, main, background⟩ := f.member_exists (B := B) (same ()) shape rates
      (fun Q small => by
        have h := grows (place ()) Q small
        rwa [growths ()] at h) S (paid ())
    refine ⟨cut, M, far, names, fun i => (lift i).trans (liftE i), fun i c word z here there => ?_, main, background⟩
    obtain ⟨inside, jets⟩ := cutoffs i c
    obtain ⟨domain, seedJets⟩ := reads i c
    exact (jets word z here).trans ((agree () i (f.cutoffs c) word z (inside here) (domain.symm ▸ there)).trans
      (seedJets word z))

end OperandMap

/-- The law of a finite list passes to a scalar which is computed from one of its members.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,288–402,407–432`. -/
theorem FiniteListLaw.operand {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom C}
    (law : FiniteListLaw V near order Y) {x : Fin v} {Z : FrameAtom C}
    (f : OperandMap (Y x) Z) (marks : TerminalMarksFree Z.core.toPacketAtlas)
    (germs : ∀ sign j t t' y, FrameAt C sign j t y → SameGerms (Y x).core sign j t t' y → SameGerms Z.core sign j t t' y)
    (injective : Function.Injective Z.core.primitiveLift) (inside : Z.core.realDomain ⊆ (Y x).core.realDomain)
    (pruned : ZeroPrefixPruned Z.core) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom C) Y Z) :=
  law.append Z marks (fun sign j t t' y frame h => germs sign j t t' y frame (h x)) (coherence_of_injective_lift Z.core injective)
    (fun G shape => ⟨_, f.growth_sameShape (shape x), ⟨f.rule G (shape x)⟩⟩) (inside.trans (law.inside x)) pruned

#print axioms OperandOutput.read
#print axioms ListMember.of_operand
#print axioms OperandMap.member_exists
#print axioms OperandMap.rule
#print axioms FiniteListLaw.operand

end Hilbert16.CleanRoom.JointGrowth
