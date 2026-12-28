import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.RequestRooms.AngularRooms
/-! # The source and join precision of a chosen answer

The angles and the two precisions are fixed before a family of the answer
is evaluated. The jet bounds, moduli and cut floors are still returned with
its particular reply.
Source: `03-separation.tex:91–112,1357–1374`; `04-calculus.tex:44–77,95–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

def ListAnswers.PreciseAt (P : ListAnswers V L G) (a : P.Answer)
    (angles : Fin m → ℝ) (source join : Fin v → ℝ) : Prop :=
  ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : P.On a (range index)) (ι : Type)
    (A : ControlledPacketTests F b (P.working a).controls ι), A.InAngularRooms → V.carrier.Carries A →
    (∀ i, (A.test i).geometry.epsilon = angles) →
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((P.working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReplyWithPrecision ((P.working a).select index) A (fun e => L (index e))
        (fun e => P.cuts a (index e) (P.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
        (fun e => G (index e)) (fun _ => (P.good a).sets δ) (fun e => source (index e)) (fun e => join (index e))

end Hilbert16.CleanRoom.JointGrowth
