import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedLaterOnCoveredRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Announced controls for the finite derivative classes -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The finite items and the quantitative controls of the reference
families fix a source floor and side power before the angles. Each selector pays
these controls on the same estimates as the cuts of its selected answers.
A later cap covers the old ceiling on every retained join.
Source: `03-separation.tex:142–147,191–205`;
`04-calculus.tex:34–77,407–432,505–537`; `08-mixed.tex:1428–1437`. -/
structure ScheduledPreparedListAnswers.AnnouncesControls (S : ScheduledPreparedListAnswers V L G) : Prop where
  initial : ∀ R (family : ScheduledFamilyBounds m), ∃ (cls : ScheduledInitialClass S.toPreparedListAnswerData R)
    (controls : ScheduledReplyControls V), cls.SelectsAt family controls
  held : ∀ a part (R : ListRequest m n k v b), part.Nonempty → S.On a part →
    ∀ family : ScheduledFamilyBounds m, ∃ (controls : ScheduledReplyControls V) (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧
      (∀ j ∈ (S.working a).controls.retainedJoins, (S.working a).controls.maximumJoinEpsilon j ≤ cap j) ∧
      S.toPreparedListAnswerData.SelectsLaterWithReceipt a part R cap
        (fun next => S.toPreparedListAnswerData.RepliesAtControls next part family controls)
  joinless : ∀ a part, part.Nonempty → S.On a part → (S.working a).controls.retainedJoins = ∅ →
    ∀ (R₀ : ListRequest m n k v b) (T : ℕ) (family : ScheduledFamilyBounds m),
      ∃ (bound : ℕ) (controls : ScheduledReplyControls V),
      ∀ R : ListRequest m n k v b, R₀.controls.SameExceptAngles R.controls →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension ((S.working a).member e) (R.member e)) →
        ∃ next, LaterAnswerSelected S.toPreparedListAnswerData a part R next ∧
          (S.working next).controls.jetOrder ≤ bound ∧ (S.working next).controls.taylorOrder ≤ bound ∧
          S.toPreparedListAnswerData.RepliesAtControls next part family controls

/-- A list with one uniform pair of controls may announce it at every
finite class. The original selectors still supply the witnesses. -/
theorem ScheduledPreparedListAnswers.announcesControls_of_uniform
    (S : ScheduledPreparedListAnswers V L G) (controls : ScheduledReplyControls V)
    (reply : ∀ (family : ScheduledFamilyBounds m) a part, S.On a part → S.toPreparedListAnswerData.RepliesAtControls a part family controls) :
    S.AnnouncesControls where
  initial R family := by
    obtain ⟨cls⟩ := S.initial R
    exact ⟨cls, controls, cls.selectsAt_of_answers family controls (fun a on => reply family a univ on)⟩
  held a part _ nonempty on family := by
    refine ⟨controls, (S.working a).controls.maximumJoinEpsilon,
      (S.working a).controls.maximumJoinEpsilon_positive, fun _ _ => le_rfl, ?_⟩
    intro Q _ _ _ later words
    obtain ⟨next, selected⟩ := S.later a part Q nonempty on later words
    exact ⟨next, selected, reply family next part selected.1⟩
  joinless a part nonempty on free R₀ T family := by
    obtain ⟨bound, select⟩ := S.later_bounded a part nonempty on free R₀ T
    refine ⟨bound, controls, fun R same items jet taylor advance => ?_⟩
    obtain ⟨next, selected, nextJet, nextTaylor⟩ := select R same.retainedJoins items jet taylor advance
    exact ⟨next, selected, nextJet, nextTaylor, reply family next part selected.1⟩

#print axioms ScheduledPreparedListAnswers.announcesControls_of_uniform

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
