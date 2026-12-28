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
/-! # Prefix paths in the fixed grafted atlas -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols

open private graftedChildren from Hilbert16.OwningSymbols.Pending.BandAtlas

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
    {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}

/-- The fixed graft retains the entire path to its owning prefix. -/
theorem graftBand_path (BD : BandData C D i hi π root)
    (sign : Bool) (j : Fin m) (hj : j.val < i.val) :
    π ⟨j.val, hj⟩ ∈ (graftBand BD).atlas.tree.children sign j
      (fun l => π ⟨l.val, lt_trans l.isLt hj⟩) := by
  classical
  change π ⟨j.val, hj⟩ ∈ graftedChildren BD sign j (fun l => π ⟨l.val, lt_trans l.isLt hj⟩)
  simp only [graftedChildren, dif_pos hj, ↓reduceIte, Set.mem_singleton_iff]

end Hilbert16.RetestCompatibility.DerivativePassive
