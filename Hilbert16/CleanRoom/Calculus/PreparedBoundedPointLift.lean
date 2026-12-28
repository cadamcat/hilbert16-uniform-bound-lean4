import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FinitePreparedLeavesCut
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.ReservedChosenCompanionLeaves
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Separation.SuccessorFamilies
/-! # Place finite terminal leaves on the exact selected samples

The lift and its terminal comparison use the same prepared starting
answer. The comparison's lead is measured from the selected working cut.
Source: `03-separation.tex:91–112,1211–1299,1335–1392`;
`04-calculus.tex:46–77,695–817`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The exact lift at a prepared answer keeps the admitted continuation
state available for the terminal chain. -/
def PreparedBoundedPointLift (P : PreparedTerminalSuccessors D) (a : P.Answer)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  let R := P.request a
  ∃ (jets : ℕ) (side width : ℝ) (θ : Fin m → ℝ), (∀ j, 0 < θ j) ∧
  ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
    (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ R.ordinary.smaller →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag)
    (controls : FamilyControls m), A.WithinWindowControls controls → D.carrier.Carries A →
    (∀ i, lift i = mark (A.test i).path.freeLog) →
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
    (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R), StrictMono ψ ∧ P.admits a S ∧
      ClockValuesAtMost S.family.threshold 0 ∧ BoundedTestStrips S.family.test ∧ WithinControls S.family K H side ∧
      (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc ≤ (z (ψ q)).re) ∧
      ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
        (z (ψ q))

/-- The exact lift at a prepared answer keeps the admitted continuation
state available for the terminal chain. -/
def PreparedBoundedPointLiftWith (P : PreparedTerminalSuccessors D) (a : P.Answer)
    (readRoot : ControlledHistoryFamily D (P.request a) → Prop)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  let R := P.request a
  ∃ (jets : ℕ) (side width : ℝ) (θ : Fin m → ℝ), (∀ j, 0 < θ j) ∧
  ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
    (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ R.ordinary.smaller →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag)
    (controls : FamilyControls m), A.WithinWindowControls controls → D.carrier.Carries A →
    (∀ i, lift i = mark (A.test i).path.freeLog) →
  ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
  ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) →
    (∀ q, 0 ≤ signedHeight sign (z q)) →
    (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
    (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max Lc 0) ≤ (z q).re) →
    (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R), StrictMono ψ ∧ P.admits a S ∧ readRoot S ∧
      ClockValuesAtMost S.family.threshold 0 ∧ BoundedTestStrips S.family.test ∧ WithinControls S.family K H side ∧
      (∀ q, (S.family.test q).workingAnchor - R.backstep + Lc ≤ (z (ψ q)).re) ∧
      ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
        (z (ψ q))

private theorem FamilyFollows.boundedStrip {C₁ C₂ : PacketCore Tag F n b} {D₁ : PacketData C₁}
    {D₂ : PacketData C₂} {Q R : PacketRequest m n k b} {T : ControlledHistoryFamily D₁ Q}
    {U : ControlledHistoryFamily D₂ R} (follows : FamilyFollows U T) (backstep : R.backstep ≤ Q.backstep)
    (strip : BoundedTestStrips T.family.test) : BoundedTestStrips U.family.test := by
  obtain ⟨width, M, width0, M0, whole⟩ := strip
  refine ⟨width, M, width0, M0, fun q z past height => ?_⟩
  have same := follows.same q
  have start : (T.family.test q).workingAnchor - Q.backstep ≤ z.re := by
    linarith [same.2.1]
  rw [follows.ordinaryDomain q, same.2.2.1]
  exact whole q z start height

private theorem terminalPlacement_cast {R R' : PacketRequest m n k b}
    {T : ControlledHistoryFamily D R} {ell : Space m} {L : ℝ}
    (placed : TerminalLeafPlacementAtWorkingCut T ell L) (eq : R = R') :
    TerminalLeafPlacementAtWorkingCut (eq ▸ T : ControlledHistoryFamily D R') ell L := by
  subst R'
  exact placed

private theorem follows_cast {C₁ C₂ : PacketCore Tag F n b} {D₁ : PacketData C₁} {D₂ : PacketData C₂}
    {Q R R' : PacketRequest m n k b} {T : ControlledHistoryFamily D₁ Q} {U : ControlledHistoryFamily D₂ R}
    (follows : FamilyFollows U T) (eq : R = R') :
    FamilyFollows (eq ▸ U : ControlledHistoryFamily D₂ R') T := by
  subst R'
  exact follows

set_option maxHeartbeats 6500000 in
private theorem preparedBoundedJoint_of_placedLift {hm : 0 < m} (Dc : DerivativeChain C hm)
    (P : PreparedTerminalSuccessors D) (a : P.Answer)
    (readRoot : ControlledHistoryFamily D (P.request a) → Prop)
    (lift : PreparedBoundedPointLiftWith P a readRoot mark)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ))
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (Lc : ℝ) (Rw : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ L} → PacketRequest m n k b)
    (sharedBackstep : ∀ w, (Rw w).backstep = (P.request a).backstep)
    (fromLift : ∀ S : ControlledHistoryFamily D (P.request a), P.admits a S → readRoot S →
      ClockValuesAtMost S.family.threshold 0 →
      ∃ U : ∀ w, ControlledHistoryFamily (Dc.data w.val) (Rw w),
        (∀ w, FamilyFollows (U w) S) ∧
          ∀ (x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (hx : x ∈ leaves),
            TerminalLeafPlacementAtWorkingCut (U ⟨x.1, length x hx⟩) x.2.1 Lc) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (lead Lc : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < θ j) ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
        room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
        jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
        (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
        PreparedBoundedJointAlong c Dc leaves lead Lc := by
  classical
  let W₀ := P.request a
  obtain ⟨jets, side, width, θ, θ0, sample⟩ := lift
  refine ⟨W₀.ordinary.smaller, jets, side, θ, width + 2 * max Lc 0, Lc, W₀.ordinary.smaller_open,
    W₀.ordinary.contains_germ, θ0, ?_⟩
  intro room words c inside marked within lengthC jet taylor minSide angles
  have fits : (D.plan c.Q).working.ordinary.larger ⊆ W₀.ordinary.smaller :=
    subset_closure.trans (c.closed.trans inside)
  obtain ⟨controls, admitted⟩ := within
  obtain ⟨-, -, -, -, -, -, -, -, jetWorking, taylorWorking, -, -, -, -⟩ := c.working
  obtain ⟨Kc, Hc, points⟩ := sample (D.plan c.Q).working (jet.trans jetWorking)
    (taylor.trans taylorWorking) minSide angles fits c.ι c.A
    (fun i => (c.seed i).lift) controls admitted c.carried marked
  let rq (w : List (ComplexDerivativeSlot (n + k))) := if hw : w.length ≤ L then Rw ⟨w, hw⟩ else W₀
  refine ⟨rq, Kc.constant, side, Kc.polylogPower, fun sign j i z inRoom heights below lead far => ?_⟩
  obtain ⟨ψ, T, strict, admitted, reference, clock, bounded, controlsT, past, holds⟩ :=
    points Lc sign j i z inRoom heights below (Filter.Eventually.of_forall fun q => by
      have h := lead q
      unfold familyLead at h
      linarith) far
  obtain ⟨Uw, follows, terminal⟩ := fromLift T admitted reference clock
  have requestEq (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ L) : Rw ⟨w, hw⟩ = rq w := by
    simp [rq, hw]
  let select (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ wordBound c.request') :
      ControlledHistoryFamily (Dc.data w) (rq w) :=
    (requestEq w (hw.trans lengthC)) ▸ Uw ⟨w, hw.trans lengthC⟩
  have follow (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ wordBound c.request') :
      FamilyFollows (select w hw) T :=
    follows_cast (follows ⟨w, hw.trans lengthC⟩) (requestEq w (hw.trans lengthC))
  refine ⟨ψ, W₀, fun q => T.family.test q, strict, select, ?_, ?_⟩
  · intro w hw
    have read := follow w hw
    have back : (rq w).backstep = W₀.backstep := by
      rw [show rq w = Rw ⟨w, hw.trans lengthC⟩ from (requestEq w (hw.trans lengthC)).symm]
      exact sharedBackstep ⟨w, hw.trans lengthC⟩
    have bounds := read.within _ _ _ controlsT
    refine ⟨read.boundedStrip back.le bounded, ?_, ?_, fun q => read.clauses (holds q), read.same⟩
    · intro q
      rw [(read.same q).2.1, back]
      exact past q
    · intro q
      exact ⟨((select w hw).family.geometry_bound q).trans bounds.2.1,
        (bounds.2.2.2.2 q).2.2, (bounds.2.2.2.2 q).1⟩
  · intro x hx active
    exact terminalPlacement_cast (terminal x hx) (requestEq x.1 (active.trans lengthC))

set_option maxHeartbeats 6500000 in
/-- Fix the admitted seed and all word requests before taking the bounded
samples. Their family and the placed leaves share the selected input. -/
theorem preparedBoundedJoint_of_liftWith {hm : 0 < m} (Dc : DerivativeChain C hm)
    (root : ∀ P : PreparedTerminalSuccessors D, P.Answer → Prop)
    (readRoot : ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), ControlledHistoryFamily D (P.request a) → Prop)
    (initial : ∀ R : PacketRequest m n k b, R.retainedJoins = ∅ →
      ∃ (P : PreparedTerminalSuccessors D) (a : P.Answer),
        R.Refines (P.request a) ∧ (P.request a).retainedJoins = ∅ ∧ root P a ∧ PreparedBoundedPointLiftWith P a (readRoot P a) mark)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (Dc.packet x.1).tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c))
    (wordAnswers : TerminalWordAnswersWith Dc.data L root readRoot) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (lead Lc : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < θ j) ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
        room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
        jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
        (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
        PreparedBoundedJointAlong c Dc leaves lead Lc := by
  classical
  obtain ⟨r, hr, readyAll⟩ :=
    PreparedTerminalSuccessors.finiteLeavesAtWorkingCutWith (D := D)
      Dc.packet Dc.data root readRoot L leaves finite length zero wordAnswers
  let Q : PacketRequest m n k b := PacketRequest.empty (concentricRoom b (half_pos hr))
  have boxQ : Q.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r := by
    intro x hx
    have d : dist x (complexify b) < 2 * (r / 2) := Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (by unfold complexify at d; linarith)
  obtain ⟨B, joins, prepare⟩ := readyAll Q rfl boxQ
  obtain ⟨P, a, refines, joinless, allowed, lift⟩ := initial B joins
  obtain ⟨Lc, Rw, _, refinesWord, fromLift⟩ := prepare P a refines joinless allowed
  exact preparedBoundedJoint_of_placedLift Dc P a (readRoot P a) lift L leaves length Lc Rw
    (fun w => (refinesWord w).2.2) fromLift

set_option maxHeartbeats 6500000 in
/-- The terminal radius fixes the finite ask. Choose one admitted root
and its companion answers for that ask, and only then sample the family.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:42–77,223–241,494–605,695–817`. -/
theorem preparedBoundedJoint_of_chosenLift {hm : 0 < m} (Dc : DerivativeChain C hm)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (Dc.packet x.1).tree (PacketLabel.child p (prefixCoefficients x.2.1 p) c))
    (choose : ∀ Q : PacketRequest m n k b, Q.retainedJoins = ∅ →
      ∃ (P : PreparedTerminalSuccessors D) (a : P.Answer)
        (readRoot : ControlledHistoryFamily D (P.request a) → Prop),
        PreparedBoundedPointLiftWith P a readRoot mark ∧
        ∃ (T : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L → PreparedTerminalSuccessors (Dc.data w))
          (aw : ∀ w hw, (T w hw).Answer),
          (∀ w hw, Q.Refines ((T w hw).request (aw w hw)) ∧ ((T w hw).request (aw w hw)).retainedJoins = ∅ ∧
            ((T w hw).request (aw w hw)).backstep = (P.request a).backstep) ∧
          ∀ (S : ControlledHistoryFamily D (P.request a)), P.admits a S → readRoot S →
            ClockValuesAtMost S.family.threshold 0 →
            ∀ w hw, ∃ U : ControlledHistoryFamily (Dc.data w) ((T w hw).request (aw w hw)),
              (T w hw).admits (aw w hw) U ∧ FamilyFollows U S ∧ ClockValuesAtMost U.family.threshold 0) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (lead Lc : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < θ j) ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
        room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
        jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
        (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
        PreparedBoundedJointAlong c Dc leaves lead Lc := by
  obtain ⟨r, hr, readyAll⟩ :=
    PreparedTerminalSuccessors.finiteLeavesOnChosenCompanions (D := D) Dc leaves finite length zero
  let Q : PacketRequest m n k b := PacketRequest.empty (concentricRoom b (half_pos hr))
  have boxQ : Q.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r := by
    intro x hx
    have d : dist x (complexify b) < 2 * (r / 2) := Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (by unfold complexify at d; linarith)
  obtain ⟨P, a, readRoot, lift, T, aw, fits, companions⟩ := choose Q rfl
  obtain ⟨Lc, _, fromLift⟩ := readyAll (fun S => P.admits a S ∧ readRoot S) T aw
    (fun x hx => (fits x.1 (length x hx)).2.1)
    (fun x hx => (fits x.1 (length x hx)).1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans boxQ)
    (fun S held clock => companions S held.1 held.2 clock)
  let Rw (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ L}) :=
    (T w.val w.property).request (aw w.val w.property)
  refine preparedBoundedJoint_of_placedLift Dc P a readRoot lift L leaves length Lc Rw
    (fun w => (fits w.val w.property).2.2) ?_
  intro S held earlier clock
  obtain ⟨U, follows, terminal⟩ := fromLift S ⟨held, earlier⟩ clock
  exact ⟨fun w => U w.val w.property, fun w => follows w.val w.property, terminal⟩

set_option maxHeartbeats 6500000 in
/-- Fix the admitted seed and all word requests before taking the bounded
samples. Their family and the placed leaves share the selected input. -/
theorem preparedBoundedJoint_of_liftUsing {hm : 0 < m} (Dc : DerivativeChain C hm)
    (root : ∀ P : PreparedTerminalSuccessors D, P.Answer → Prop)
    (initial : ∀ R : PacketRequest m n k b, R.retainedJoins = ∅ →
      ∃ (P : PreparedTerminalSuccessors D) (a : P.Answer),
        R.Refines (P.request a) ∧ (P.request a).retainedJoins = ∅ ∧ root P a ∧ PreparedBoundedPointLift P a mark)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (Dc.packet x.1).tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c))
    (wordAnswers : TerminalWordAnswersOn Dc.data L root) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (lead Lc : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < θ j) ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
        room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
        jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
        (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
        PreparedBoundedJointAlong c Dc leaves lead Lc := by
  refine preparedBoundedJoint_of_liftWith Dc root (fun _ _ _ => True) ?_ L leaves finite length zero wordAnswers.withReference
  intro R joins
  obtain ⟨P, a, refines, held, allowed, jets, side, width, θ, θ0, sample⟩ := initial R joins
  refine ⟨P, a, refines, held, allowed, jets, side, width, θ, θ0, ?_⟩
  intro W jet taylor sideBound angles fits ι A lift F within carried marked
  obtain ⟨K, H, points⟩ := sample W jet taylor sideBound angles fits ι A lift F within carried marked
  refine ⟨K, H, fun Lc sign j i z room height below past far => ?_⟩
  obtain ⟨ψ, S, strict, admitted, clock, strips, controls, lead, read⟩ :=
    points Lc sign j i z room height below past far
  exact ⟨ψ, S, strict, admitted, True.intro, clock, strips, controls, lead, read⟩

set_option maxHeartbeats 6500000 in
/-- Fix the admitted seed and all word requests before taking the bounded
samples. Their family and the placed leaves share the selected input. -/
theorem preparedBoundedJoint_of_lift
    (initial : ∀ R : PacketRequest m n k b, R.retainedJoins = ∅ →
      ∃ (P : PreparedTerminalSuccessors D) (a : P.Answer),
        R.Refines (P.request a) ∧ (P.request a).retainedJoins = ∅ ∧ PreparedBoundedPointLift P a mark)
    (hm : 0 < m) (positive : C.tree.array.IsPositive)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c)) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (lead Lc : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < θ j) ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words),
        room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
        jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
        (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
        PreparedBoundedJointAlong c (retainedChain hm C D positive) leaves lead Lc := by
  refine preparedBoundedJoint_of_liftUsing (retainedChain hm C D positive) (fun _ _ => True)
    ?_ L leaves finite length zero (PreparedTerminalSuccessors.retainedWordAnswers hm L)
  intro R joins
  obtain ⟨P, a, pays, held, lift⟩ := initial R joins
  exact ⟨P, a, pays, held, True.intro, lift⟩

#print axioms preparedBoundedJoint_of_chosenLift
#print axioms preparedBoundedJoint_of_liftWith
#print axioms preparedBoundedJoint_of_liftUsing
#print axioms preparedBoundedJoint_of_lift

end Hilbert16.CleanRoom.JointGrowth
