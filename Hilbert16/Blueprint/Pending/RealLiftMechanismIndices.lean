import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Cutoff and join indices under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Inspect the mechanism constructor. Reading its copied index back gives
exactly the original mechanism, and the selected join index is unchanged.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
theorem sourceMechanism_reselect_indices {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {j : Fin m} (s : SourceMechanism C j) :
    (s.reselectRealLift C L hL).toOriginalRealLift C L hL = s ∧
      (s.reselectRealLift C L hL).joinIndex = s.joinIndex := by
  cases s <;> exact ⟨rfl, rfl⟩

end Hilbert16.Blueprint
