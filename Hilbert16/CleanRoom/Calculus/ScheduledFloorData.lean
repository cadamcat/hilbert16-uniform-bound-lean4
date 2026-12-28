import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The estimates used to construct a measured list

The construction keeps a common precision at the selected chart
power. The working answers also supply the finite order bounds
for derivative estimates on the already selected domains.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–231,407–429,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V Y G} {R : PacketRequest m n k b}

def ScheduledInitialClass.SelectsWhen (fixed : Prop) (cls : ScheduledInitialClass S R) (receipt : S.Answer → Prop) : Prop :=
  ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) →
    ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ LaterRequestExtension Q W ∧
      W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
      W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧
      cls.model.SameBeforeCeiling W ∧ S.reserve a ≤ cls.reserveBound ∧ ((fixed → R.SameExceptAngles Q) → receipt a)

/-- A precision measured on the short-window estimates, with no
further decrease of the current chart power. -/
def PreparedListAnswerData.FullFloor (S : PreparedListAnswerData V Y G) (a : S.Answer)
    (part : Set (Fin v)) (r : ℝ) (positive : 0 < r) : Prop :=
  ∀ family, S.RepliesAtControls a part family ⟨r, positive, V.power, V.room, le_rfl⟩

theorem PreparedListAnswerData.FullFloor.mono {a : S.Answer} {r : ℝ} {positive : 0 < r}
    {part smaller : Set (Fin v)} (h : S.FullFloor a part r positive) (sub : smaller ⊆ part) :
    S.FullFloor a smaller r positive := by
  intro family w index on active
  exact h family index on (active.trans sub)

/-- At the constructed occurrences the old answer preserves the
caller room on the ordinary item fit. The full background fit still
belongs to the answer, including every used terminal child. -/
def PreparedListAnswerData.FittedLater (S : PreparedListAnswerData V Y G)
    (a : S.Answer) (part : Set (Fin v)) (R : ListRequest m n k v b) (next : S.Answer) : Prop :=
  S.On next part ∧
    (∀ e ∈ part, PaysFiniteRequest (R.member e) ((S.working next).member e) ∧
      LaterRequestExtension ((S.working a).member e) ((S.working next).member e)) ∧
    (S.working next).controls.retainedJoins = R.controls.retainedJoins ∧
    ((∀ e ∈ part, OrdinaryRoomFits (Y e).core (((S.working a).member e).withRoom R.controls.ordinary)
      (R.member e)) →
      R.controls.ordinary.larger ⊆ (S.working next).controls.ordinary.larger ∧
      ∀ e ∈ part, OrdinaryRoomFits (Y e).core (((S.working a).member e).withRoom R.controls.ordinary)
        ((S.working next).member e))

theorem PreparedListAnswerData.FittedLater.scheduled {a part R next} (h : S.FittedLater a part R next) :
    LaterAnswerSelected S a part R next :=
  ⟨h.1, h.2.1, h.2.2.1, fun fits _ => h.2.2.2 fits⟩

/-- The chosen replies have measured precision before varying the
angle, the side weight, or the backstep. Internal estimates may ask for
more derivative words on the same items. The item and prefix conditions are
used for these estimates. The selected path also retains the words. -/
structure PreparedListAnswerData.UniformFloors (S : PreparedListAnswerData V Y G) : Prop where
  initial : ∀ R, ∃ (cls : ScheduledInitialClass S R) (r : ℝ) (positive : 0 < r),
    cls.SelectsWhen False (fun a => S.FullFloor a univ r positive)
  later : ∀ a (part : Set (Fin v)), part.Nonempty → S.On a part → ∀ (R₀ : ListRequest m n k v b) (T : ℕ),
    ∃ (bound : ℕ) (r : ℝ) (positive : 0 < r),
      ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension ((S.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldItemsCovered ((S.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldEntryPrefixes ((S.working a).member e) (R.member e)) →
        ∃ next, S.FittedLater a part R next ∧ S.FullFloor next part r positive ∧
          ((S.working next).controls.jetOrder ≤ bound ∧ (S.working next).controls.taylorOrder ≤ bound) ∧
          S.reserve next ≤ bound

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
