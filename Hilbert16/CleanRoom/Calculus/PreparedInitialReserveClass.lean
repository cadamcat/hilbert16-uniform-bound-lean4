import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # Choosing a reserve with the initial working class -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Choose data of the initial working class before its numerical angles, side weights and backsteps.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241`. -/
def PreparedListAnswers.InitialClassesWith (S : PreparedListAnswers V L G)
    {Key : Type} (holds : Key → S.Answer → Prop) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
      ∃ (room : Set (ComplexSpace n)) (bound : ℕ) (model : PacketRequest m n k b) (key : Key),
        IsOpen room ∧ Blueprint.complexify b ∈ room ∧
        ∀ R' : PacketRequest m n k b, Rw.SameBeforeCeiling R' →
          (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
          ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ LaterRequestExtension R' W ∧
            W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
            W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ model.SameBeforeCeiling W ∧ holds key a

/-- A bound chosen before the numerical controls serves all the selected replies of a working class. -/
abbrev PreparedListAnswers.InitialClassesWithReserveBound (S : PreparedListAnswers V L G) : Prop :=
  S.InitialClassesWith (fun (bound : ℝ) a => S.reserve a ≤ bound)

theorem PreparedListAnswers.initialClassesWith_of_fixed (S : PreparedListAnswers V L G)
    {Key : Type} {holds : Key → S.Answer → Prop} (key : Key) (all : ∀ a, holds key a) :
    S.InitialClassesWith holds := by
  intro R
  obtain ⟨ceiling, positive, initial⟩ := S.initial R
  refine ⟨ceiling, positive, fun Rw items => ?_⟩
  obtain ⟨room, opened, centre, bound, model, choose⟩ := initial Rw items
  refine ⟨room, bound, model, key, opened, centre, fun R' same below => ?_⟩
  obtain ⟨a, W, on, common, extension, joins, covers, jet, taylor, sameClass⟩ := choose R' same below
  exact ⟨a, W, on, common, extension, joins, covers, jet, taylor, sameClass, all a⟩

theorem ListAnswers.initialClassesWithReserveBound_withPreparedReply (S : ListAnswers V L G) :
    (ListAnswers.withPreparedReply S).InitialClassesWithReserveBound :=
  (ListAnswers.withPreparedReply S).initialClassesWith_of_fixed 0 (fun _ => le_rfl)

#print axioms ListAnswers.initialClassesWithReserveBound_withPreparedReply

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
