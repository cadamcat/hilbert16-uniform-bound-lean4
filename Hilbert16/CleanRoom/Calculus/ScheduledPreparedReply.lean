import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularInitialPrecision
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
/-! # Cutoff precision and side power in a scheduled reply -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The source precision and admitted side power of a finite class,
fixed before its angles.
Source: `04-calculus.tex:34–77,407–432,505–537`. -/
structure ScheduledReplyControls (V : ServedChart C) where
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  power : ℝ
  power_gt_two : 2 < power
  power_le : power ≤ V.power

/-- A bound for both the cutoff precision and the precision multiplied
by its cost lower bound. -/
def ScheduledReplyControls.cutoffFloor (controls : ScheduledReplyControls V) : ℝ :=
  min controls.sourcePrecision (controls.sourcePrecision ^ 2)

theorem ScheduledReplyControls.cutoffFloor_positive (controls : ScheduledReplyControls V) :
    0 < controls.cutoffFloor :=
  lt_min controls.sourcePrecision_positive (pow_pos controls.sourcePrecision_positive _)

/-- A reply with the announced precision pays the cutoff floor on each
source of those same bounds. -/
theorem ScheduledReplyControls.source_floor (controls : ScheduledReplyControls V)
    {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation K (A.test i)}
    (B : UniformPacketBounds A E) (paid : controls.sourcePrecision ≤ B.sourcePrecision) :
    ∀ i sign j a ha word hw direction q,
      let source := (B.sources i sign j a ha word hw direction).source q
      controls.cutoffFloor ≤ source.precision ∧ controls.cutoffFloor ≤ source.precision * source.costLower := by
  intro i sign j a ha word hw direction q
  let source := (B.sources i sign j a ha word hw direction).source q
  have precision : controls.sourcePrecision ≤ source.precision :=
    paid.trans (B.source_precision i sign j a ha word hw direction q)
  have cost : controls.sourcePrecision ≤ source.costLower :=
    paid.trans (B.source_cost_lower i sign j a ha word hw direction q)
  exact ⟨(min_le_left _ _).trans precision, (min_le_right _ _).trans
    (by rw [pow_two]; exact mul_le_mul precision cost controls.sourcePrecision_positive.le source.precision_positive.le)⟩

/-- Narrowing the angles of the selected response leaves its admitted
side power and the lower bounds of its recorded sources available. -/
theorem ScheduledReplyControls.response_floor (controls : ScheduledReplyControls V)
    {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation K (A.test i)}
    (O : FlagPacketResponse A seed)
    (carried : (V.atPower controls.power controls.power_gt_two controls.power_le).carrier.Carries A)
    (paid : controls.sourcePrecision ≤ O.bounds.sourcePrecision) :
    (∀ i, (O.family.test i).geometry.sidePower ≤ controls.power) ∧
      ∀ i sign j a ha word hw direction q,
        let source := (O.bounds.sources i sign j a ha word hw direction).source q
        match source.mechanism with
        | .cutoff .. => controls.cutoffFloor ≤ source.precision ∧
            controls.cutoffFloor ≤ source.precision * source.costLower
        | .join .. => True := by
  refine ⟨fun i => (O.side_power i).trans_le (carried.side_power i), ?_⟩
  intro i sign j a ha word hw direction q
  dsimp only
  split
  · exact controls.source_floor O.bounds.toUniformPacketBounds paid i sign j a ha word hw direction q
  · trivial

/-- The announced lower bound is paid on the same estimates as the
literal cuts and short windows of this answer for reference families
in the fixed quantitative class. Source: `04-calculus.tex:46–77,407–429`;
`08-mixed.tex:1428–1437`. -/
def PreparedListAnswerData.RepliesAtControls (S : PreparedListAnswerData V L G)
    (a : S.Answer) (part : Set (Fin v)) (family : ScheduledFamilyBounds m) (controls : ScheduledReplyControls V) : Prop :=
  ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index)), range index ⊆ part →
    ∀ (ι : Type) (reference : ControlledPacketTests F b
      (replyReferenceRequest (S.working a).controls (S.reserve a) (S.reserve_nonnegative a)) ι),
    family.Contains reference → reference.InAngularRooms →
    (V.atPower controls.power controls.power_gt_two controls.power_le).carrier.Carries reference →
    let A := reference.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ∃ J : OwnEstimates ((S.working a).select index) A (fun e => L (index e)),
        (∀ e, controls.sourcePrecision ≤ (J.bounds e).sourcePrecision) ∧
        ListReplyWithinAt ((S.working a).select index) A (fun e => L (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
          (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) J

/-- The selected reference pays the entire reserved distance and the
side weight of every actual test before the numerical reply is read. -/
theorem ScheduledFamilyBounds.Contains.admission {S : PreparedListAnswerData V L G}
    {a : S.Answer} {family : ScheduledFamilyBounds m} {ι : Type}
    {A : ControlledPacketTests F b
      (replyReferenceRequest (S.working a).controls (S.reserve a) (S.reserve_nonnegative a)) ι}
    (within : family.Contains A) :
    (S.working a).controls.backstep + S.reserve a ≤ family.backstep ∧
      (S.working a).controls.minimumSideWeight ≤ family.side ∧
      ∀ i, (A.test i).geometry.sideWeight ≤ family.side :=
  within.bounds

#print axioms ScheduledFamilyBounds.Contains.admission

/-- The fixed word class supports the announced controls. Its selected
answer and the exact reply bound are witnessed together after the angles. -/
def ScheduledInitialClass.SelectsAt {S : PreparedListAnswerData V L G} {R : PacketRequest m n k b}
    (cls : ScheduledInitialClass S R) (family : ScheduledFamilyBounds m) (controls : ScheduledReplyControls V) : Prop :=
  ∀ Q, R.SameExceptAngles Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) →
    ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ LaterRequestExtension Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
      W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
      cls.model.SameBeforeCeiling W ∧ S.reserve a ≤ cls.reserveBound ∧ S.RepliesAtControls a univ family controls

/-- If the class bounds hold on every answer, its original selector
also pays the announced controls. -/
theorem ScheduledInitialClass.selectsAt_of_answers {S : PreparedListAnswerData V L G} {R : PacketRequest m n k b}
    (cls : ScheduledInitialClass S R) (family : ScheduledFamilyBounds m) (controls : ScheduledReplyControls V)
    (reply : ∀ a, S.On a univ → S.RepliesAtControls a univ family controls) : cls.SelectsAt family controls := by
  intro Q same below
  obtain ⟨a, W, on, common, advance, joins, fits, jets, taylor, model, reserve⟩ := cls.select Q same.toSameBeforeCeiling below
  exact ⟨a, W, on, common, advance, joins, fits, jets, taylor, model, reserve, reply a on⟩

#print axioms ScheduledReplyControls.response_floor
#print axioms ScheduledInitialClass.selectsAt_of_answers

section Primitive

open Hilbert16.OneRateLayers Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData

variable {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

/-- The primitive list pays unit source precision and short columns on
every selected answer, with the original chart's side power. -/
theorem constantPreparedReplies_atControls (Z : ServedChart K) (v : ℕ) (family : ScheduledFamilyBounds m) :
    let S := (ListAnswers.withPreparedReply (constantAnswers Z v)).answerData
    ∀ a : S.Answer, S.RepliesAtControls a univ family ⟨1, one_pos, Z.power, Z.room, le_rfl⟩ := by
  intro S a u index on _ ι reference _ _ _
  intro A seed _ δ _
  exact constantAnswers_shortReply_withPrecision Z v a index on A seed δ _

/-- Each scheduled primitive word class can announce the unit source
precision and chart power before choosing its numerical angles. -/
theorem constantPreparedInitialClass_selectsAt (Z : ServedChart K) (v : ℕ) (R : PacketRequest m n k b)
    (cls : ScheduledInitialClass (ListAnswers.withPreparedReply (constantAnswers Z v)).answerData R) :
    ∀ family, cls.SelectsAt family ⟨1, one_pos, Z.power, Z.room, le_rfl⟩ :=
  fun family => cls.selectsAt_of_answers family _ (fun a _ => constantPreparedReplies_atControls Z v family a)

#print axioms constantPreparedInitialClass_selectsAt

end Primitive

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
