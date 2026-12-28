import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundDemandShape
import Hilbert16.OwningSymbols.Pending.BackgroundDemandSpec
import Hilbert16.OwningSymbols.Pending.BackgroundEvalWeaken
import Hilbert16.OwningSymbols.Pending.BackgroundGrowth
import Hilbert16.OwningSymbols.Pending.BackgroundItemFits
import Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds
import Hilbert16.OwningSymbols.Pending.BackgroundTransitions
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.LeafRoomSpec
import Hilbert16.OwningSymbols.Pending.OpenBackgroundDemandFloor
import Hilbert16.OwningSymbols.Pending.RestrictedAtlasFormula
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
/-!
# The root label of a packet as a band-zero label

Source: 03-separation.tex:62–76.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The label of the packet's root as the band-`0` label with the empty prefix. -/
def rootLabel (hm : 0 < m) : PacketLabel m := ⟨(⟨0, hm⟩ : Fin m).castSucc, 0⟩

end Hilbert16.IndependentDerivatives
