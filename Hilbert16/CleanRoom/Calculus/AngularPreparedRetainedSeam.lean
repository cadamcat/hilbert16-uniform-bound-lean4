import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.AngularRetainedListReserve
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
/-! # The seam precision of prepared retained derivatives

Differentiating a selected member preserves the precision of its seam on
the actual prepared reply. The earlier occurrences keep their physical
source bounds. Source: 03-separation.tex:142–147,174–205;
04-calculus.tex:407–429,494–537.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols
  Hilbert16.PacketCalculus Hilbert16.RetestCompatibility.DerivativePassive
open ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

namespace SelectedPreparedMember

end SelectedPreparedMember

/-- The actual prepared list of each retained word on the original frame. -/
def retainedPreparedMember {Frame : PacketCore Tag F n b} {V : ServedChart Frame}
    (hm : 0 < m) (D : PacketData C) (root : SelectedPreparedMember V C) :
    ∀ word : List (ComplexDerivativeSlot (n + k)), SelectedPreparedMember V (retainedWordPacket hm C D word).1
  | [] => root
  | slot :: word =>
    (retainedPreparedMember hm D root word).appendRetained (retainedWordPacket hm C D word).2 hm slot

end Hilbert16.CleanRoom.JointGrowth
