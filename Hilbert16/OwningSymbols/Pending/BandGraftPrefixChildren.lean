import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
/-! # Children before the owning band of a graft

Source: 03-separation.tex:62–76 and 04-calculus.tex:245–268,356–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols
open private graftedChildren from Hilbert16.OwningSymbols.Pending.BandAtlas

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m}
  {hi : p.val + 1 < m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- Before the owning band a graft has only the child of its fixed prefix.
At a prefix off that path its child set is empty. -/
theorem graftBand_children_subset_prefix (BD : BandData C D p hi π g)
    (sign : Bool) (x : Space i.val) (earlier : i.val < p.val) :
    (graftBand BD).atlas.tree.children sign i x ⊆ {π ⟨i.val, earlier⟩} := by
  classical
  change graftedChildren BD sign i x ⊆ _
  unfold graftedChildren
  rw [dite_eq_left earlier]
  split_ifs
  · exact Set.Subset.rfl
  · exact Set.empty_subset _

#print axioms graftBand_children_subset_prefix

end Hilbert16.RetestCompatibility.DerivativePassive
