import Hilbert16.CleanRoom.Calculus.AngularInitialPrecision
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
/-! # Cutoff precision and side power in a scheduled reply -/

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

/-- The fixed word class supports the announced controls. Its selected
answer and the exact reply bound are witnessed together after the angles. -/
def ScheduledInitialClass.SelectsAt {S : PreparedListAnswerData V L G} {R : PacketRequest m n k b}
    (cls : ScheduledInitialClass S R) (family : ScheduledFamilyBounds m) (controls : ScheduledReplyControls V) : Prop :=
  ∀ Q, R.SameExceptAngles Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) →
    ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ LaterRequestExtension Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
      W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
      cls.model.SameBeforeCeiling W ∧ S.reserve a ≤ cls.reserveBound ∧ S.RepliesAtControls a univ family controls

section Primitive

open Hilbert16.OneRateLayers Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData

variable {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

end Primitive

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
