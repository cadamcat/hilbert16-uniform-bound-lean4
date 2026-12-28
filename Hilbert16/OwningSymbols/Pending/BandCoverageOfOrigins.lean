import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
/-! # Held coverage from the origins of a band's demands

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
  {hi : i.val + 1 < m} {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)}
  {BD : BandData C D i hi π g}

/-- A fresh child's labels start at its own band. Its terminal labels
and earlier uses have input origins, so it adds no demand to a held
region at the entering band. -/
theorem bandDemand_heldItemsCovered_of_origin_keys (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R)
    (keys : ∀ j ∈ L.retainedJoins, i ≤ j → ∀ a ∈ bandChildKeys i R, a ∈ bandChildKeys i L)
    (root : HeldItemsCovered (RE.demand L hL) (RE.demand R hR))
    (previous : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      HeldItemsCovered (childDemand BD a L) (childDemand BD a R))
    (origins : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      LabelsAtOrAfter ⟨i.val + 1, hi⟩ (childDemand BD a R) ∧
        TerminalLabelsFrom (childReq i π a R) (childDemand BD a R) ∧
        EarlierUsesFrom ⟨i.val + 1, hi⟩ (childReq i π a R) (childDemand BD a R)) :
    HeldItemsCovered (bandDemand BA RE L hL) (bandDemand BA RE R hR) := by
  refine bandDemand_heldItemsCovered_of_keys BA RE hL hR kept keys root previous ?_ ?_ ?_
  · intro a active fresh l mem _
    exact (origins a active fresh).1 l mem
  · intro a active fresh
    exact (origins a active fresh).2.1
  · intro a active fresh j joined
    rintro ⟨u, asked, touches⟩
    have earlierBand : j.val + 1 ≤ i.val :=
      lt_of_not_ge (fun atOrAfter => fresh (keys j joined atOrAfter a active))
    have earlier : u.owner < (⟨i.val + 1, hi⟩ : Fin m) := by
      change u.owner.val < i.val + 1
      rcases touches with before | ⟨same, _⟩
      · have owner := Fin.le_iff_val_le_val.mp before
        omega
      · omega
    obtain ⟨v, paid, owner, region⟩ := (origins a active fresh).2.2 u asked earlier
    exact ⟨v, paid, by simpa [owner, region] using touches⟩

/-- The local origin laws suffice when the input pays the selected
child prefixes. -/
theorem bandDemand_heldItemsCovered_of_origins (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (kept : HeldItemsCovered L R) (announced : HeldMainEntryPrefixes L R)
    (root : HeldItemsCovered (RE.demand L hL) (RE.demand R hR))
    (previous : ∀ a ∈ bandChildKeys i L, a ∈ bandChildKeys i R →
      HeldItemsCovered (childDemand BD a L) (childDemand BD a R))
    (origins : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
      LabelsAtOrAfter ⟨i.val + 1, hi⟩ (childDemand BD a R) ∧
        TerminalLabelsFrom (childReq i π a R) (childDemand BD a R) ∧
        EarlierUsesFrom ⟨i.val + 1, hi⟩ (childReq i π a R) (childDemand BD a R)) :
    HeldItemsCovered (bandDemand BA RE L hL) (bandDemand BA RE R hR) :=
  bandDemand_heldItemsCovered_of_origin_keys BA RE hL hR kept
    (fun _ held atOrAfter _ active => bandChildKeys_kept held atOrAfter kept announced active)
    root previous origins

#print axioms bandDemand_heldItemsCovered_of_origin_keys
#print axioms bandDemand_heldItemsCovered_of_origins

end Hilbert16.OwningSymbols
