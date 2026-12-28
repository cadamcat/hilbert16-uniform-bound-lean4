import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedLater
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedSources
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The fitted continuation when the earlier words pay the request

At any nonempty set of retained joins the word clause gives precisely
the required inclusion. On an empty set of joins this estimate also
applies when no new words are requested.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (D : PreparedListAnswerData V L G)

def FixedWordsLater : Prop :=
  ∀ a (part : Set (Fin v)), part.Nonempty → D.On a part → ∀ (R₀ : ListRequest m n k v b) (T : ℕ),
    ∃ (B : ℕ) (r : ℝ) (pos : 0 < r),
      ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldItemsCovered ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldEntryPrefixes ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, (R.member e).derivatives ⊆ ((D.working a).member e).derivatives) →
        ∃ next, D.FittedLater a part R next ∧ D.FullFloor next part r pos ∧
          ((D.working next).controls.jetOrder ≤ B ∧ (D.working next).controls.taylorOrder ≤ B)

variable {D}

theorem FixedWordsLater.atHeld (fixed : D.FixedWordsLater) {a : D.Answer} {part : Set (Fin v)}
    (some : part.Nonempty) (on : D.On a part) (held : (D.working a).controls.retainedJoins.Nonempty)
    {R : ListRequest m n k v b}
    (advance : ∀ e ∈ part, LaterRequestExtension ((D.working a).member e) (R.member e))
    (kept : ∀ e ∈ part, HeldDemandsKept ((D.working a).member e) (R.member e))
    (entries : ∀ e ∈ part, HeldEntryPrefixes ((D.working a).member e) (R.member e)) :
    ∃ next, LaterAnswerSelected D a part R next := by
  obtain ⟨_, _, _, select⟩ := fixed a part some on R (max R.controls.jetOrder R.controls.taylorOrder)
  obtain ⟨next, fitted, _⟩ := select R rfl (fun _ _ => rfl) (le_max_left _ _) (le_max_right _ _)
    advance (fun e he => (kept e he).2) entries (fun e he => (kept e he).1 held)
  exact ⟨next, fitted.scheduled⟩

#print axioms FixedWordsLater.atHeld

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
