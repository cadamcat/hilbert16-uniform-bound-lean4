import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordNativeLists
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeChain
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The members of the selected derivative lists -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {hm : 0 < m} {D : PacketData C}

/-- Append each derivative to the exact preceding list, using its chosen
data and keeping the member of the new list at the prescribed core.
Source: `04-calculus.tex:223–241,245–313,356–402`. -/
def SelectedDerivativePackets.nativeMember (P : SelectedDerivativePackets hm D) (root : SelectedNativeMember V C) :
    ∀ w, SelectedNativeMember V (P.packet w)
  | [] => by
    have core : C = P.packet [] := (congrArg Sigma.fst P.root).symm
    exact cast (congrArg (SelectedNativeMember V) core) root
  | slot :: w => P.kept w slot ▸ (P.nativeMember root w).appendRetained (P.data w) hm slot

#print axioms SelectedDerivativePackets.nativeMember

end Hilbert16.CleanRoom.JointGrowth
