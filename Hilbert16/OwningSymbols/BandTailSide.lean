import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
/-! # Band tails whose side needs read only data before the ceiling

The side need of a band tail is the largest of the side need of its root estimates and of the side needs of its child tails at
the child requests. Requests which agree before the ceiling have the same child keys and child requests which agree before the
ceiling, so the band tail has a side need before the ceiling when its root estimates and its child tails do.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:315–354,407–429,458–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

open private bandSide from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Band

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val}
  {root : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi π root}

/-- A band tail has a side need before the ceiling when its root estimates and its child tails do.
Source: `04-calculus.tex:315–354,407–429`. -/
theorem bandTailCoreOf_sideBeforeCeiling (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (hRE : NeedBeforeCeiling RE.sideNeed) (hchild : ∀ a, (BD.tail a).SideBeforeCeiling) :
    (bandTailCoreOf BA RE).SideBeforeCeiling := by
  intro R R' h K
  change bandSide BA RE R K = bandSide BA RE R' K
  unfold bandSide
  rw [bandChildKeys_congr i h.labels h.transitions h.domainUses, hRE R R' h K]
  congr 1
  exact List.map_congr_left fun a _ => hchild a _ _ (sameBeforeCeiling_childReq i π a h) K

end Band

#print axioms bandTailCoreOf_sideBeforeCeiling

end Hilbert16.OwningSymbols
