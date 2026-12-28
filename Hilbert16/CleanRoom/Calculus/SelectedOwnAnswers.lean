import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOwnAnswerReceipt
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.Calculus.SelectedScalarFromList
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # The rates of the answered scalar below its ceiling
Source: `03-separation.tex:91–112,1357–1392`; `04-calculus.tex:34–77,95–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {chart : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

/-- The selected later answers have common precision at their selected angles. -/
def ScalarAnswers.HasPreciseLater (A : ScalarAnswers chart Out growth) : Prop :=
  ∀ (a : A.Answer) (R : PacketRequest m n k b) (eps extra : Fin m → ℝ),
    (∀ j, 0 < eps j) → (∀ j, 0 < extra j) →
    LaterRequestExtension (A.working a) R → OrdinaryRoomFits Out ((A.working a).withRoom R.ordinary) R →
    A.PreciseLaterAt a R eps extra

theorem ScalarAnswers.HasPreciseLater.below {A : ScalarAnswers chart Out growth}
    (precise : A.HasPreciseLater) (ceiling : Fin m → ℝ) : (A.below ceiling).HasPreciseLater := by
  intro a R eps extra eps0 extra0 later fit
  obtain ⟨next, source, join, paid, extend, joins, room, fits, source0, join0, reply⟩ :=
    precise a.val R eps extra eps0 extra0 later fit
  obtain ⟨_, _, _, _, _, angles, _, _, _, _, _, _, _, _⟩ := extend.1
  exact ⟨⟨next, fun j => (angles j).trans (a.property j)⟩, source, join, paid, extend, joins, room, fits, source0, join0, reply⟩

/-- The frame's own scalar keeps the actual list answer's precision in the selected continuation. -/
theorem ListAnswers.preciseOwnAnswers_exist_one (S : ListAnswers V L G)
    (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (c₀ : Fin v)
    (precision : ∀ (a : S.Answer) (angles : Fin m → ℝ), (∀ j, 0 < angles j) →
      ∃ source join : Fin v → ℝ, (∀ e, 0 < source e ∧ 0 < join e) ∧ S.PreciseAt a angles source join)
    (core : (L c₀).core = C) {near : Set (ComplexSpace n)} (opened : IsOpen near) (contains : complexify b ∈ near)
    (ceiling : ℕ → Fin m → ℝ) (positive : ∀ T j, 0 < ceiling T j) (one : ∀ T, ceiling T = ceiling 0) :
    ∃ P : OwnAnswers V (G c₀), (∀ R, (P.answers.working (P.first R)).ordinary.larger ⊆ near) ∧
      (∀ a, BelowCeilings ceiling (P.answers.working a)) ∧
      (∀ R, 10 ≤ (P.answers.working (P.first R)).taylorOrder) ∧
      (∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
        (P.answers.working (P.first R')).jetOrder ≤ bound ∧ (P.answers.working (P.first R')).taylorOrder ≤ bound) ∧
      (∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
        W₀.SameBeforeCeiling (P.answers.working (P.first R'))) ∧
      P.ClassOrders ceiling ∧ P.answers.HasPreciseLater := by
  have precise : (S.scalar shapes rfl c₀).HasPreciseLater := by
    intro a R eps extra eps0 extra0 later fit
    exact S.preciseLaterAt_scalar shapes precision c₀ a R eps extra eps0 extra0 later fit
  exact S.ownAnswers_exist_oneWithReceipt shapes c₀ core opened contains ceiling positive one
    (fun _ answers => answers.HasPreciseLater) (precise.below (ceiling 0))

#print axioms ListAnswers.preciseOwnAnswers_exist_one

end Hilbert16.CleanRoom.JointGrowth
