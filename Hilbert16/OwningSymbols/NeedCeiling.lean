import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
/-! # Side needs fixed before the ceiling

A side need reads only the data of its request fixed before the ceiling of the angles when requests which agree before the ceiling
have the same need, at every growth constant. Then the side weight which pays it can be chosen before the angles.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,417–429,458–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- A side need which reads only the data of its request fixed before the ceiling. -/
def NeedBeforeCeiling (need : PacketRequest m n k b → ℝ → ℝ) : Prop :=
  ∀ R R' : PacketRequest m n k b, R.SameBeforeCeiling R' → ∀ K, need R K = need R' K

/-- Requests which agree before the ceiling have the same growth shape. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.SameBeforeCeiling.sameGrowthShape {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') : R.SameGrowthShape R' :=
  ⟨h.labels.symm, h.domainUses.symm, h.transitions.symm, h.derivatives.symm⟩

/-- A side need which reads only the growth shape of its request reads only the data before the ceiling. -/
theorem needBeforeCeiling_of_sameShape {need : PacketRequest m n k b → ℝ → ℝ}
    (h : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → ∀ K, need L K = need L' K) : NeedBeforeCeiling need :=
  fun R R' hR K => h R R' hR.sameGrowthShape K

end Hilbert16.OwningSymbols
