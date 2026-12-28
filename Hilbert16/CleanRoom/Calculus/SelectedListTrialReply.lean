import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The actual selected list reply on its trial family. -/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}

/-- The selected old answer on a given family at its reading cut.
Source: `04-calculus.tex:42–77,223–241,795–855`. -/
def _root_.Hilbert16.CleanRoom.JointGrowth.ListAnswers.RepliesOnTrials {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (A₀ : ListAnswers V L G) (a : A₀.Answer)
    (family : ControlledPacketTests F b (A₀.working a).controls ι) : Prop :=
  ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : A₀.On a (range index))
    (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core
      ((family.withItems ((A₀.working a).items (index e))).test i)),
    (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
    ListReply ((A₀.working a).select index) family (fun e => L (index e))
      (fun e => A₀.cuts a (index e) (A₀.on_subset a _ _
        (singleton_subset_iff.mpr (mem_range_self e)) on))
      seed (fun e => G (index e)) (fun _ => (A₀.good a).sets δ)

/-- The selected list serves a literal working trial family supplied at its own marked request. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.ListAnswers.repliesOnTrials_of_carried
    {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (law : ListAnswers V L G) {a : law.Answer}
    {W : ControlledPacketTests F b (law.working a).controls ι} (angular : W.InAngularRooms)
    (carried : V.carrier.Carries W) :
    law.RepliesOnTrials a W := by
  intro w index on seed lifts δ positive
  exact law.reply a index on ι W angular carried seed lifts δ positive

#print axioms ListAnswers.repliesOnTrials_of_carried

end Hilbert16.CleanRoom.Series
