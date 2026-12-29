import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
/-! # The actual selected list reply on its trial family. -/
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

end Hilbert16.CleanRoom.Series
