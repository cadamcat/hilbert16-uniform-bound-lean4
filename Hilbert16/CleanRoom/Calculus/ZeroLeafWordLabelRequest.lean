import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveWordRepresentatives
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordEvaluation
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The finite label request of a derivative word -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The finite label request of a word packet at the given bound on derivative orders. -/
def wordLabelRequest {hm : 0 < m} (Dc : DerivativeChain C hm) (N : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) : PacketRequest m n k b :=
  labelsRequest (wordReadLabels_finite Dc N w).toFinset

/-- The label request contains every reachable label that the derivative induction can read. -/
theorem mem_wordLabelRequest {hm : 0 < m} (Dc : DerivativeChain C hm) {N d : ℕ} (hN : d ≤ N)
    (w : List (ComplexDerivativeSlot (n + k))) (sign : Bool) (j : Fin m) (α : Space j.val)
    (reach : reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) α)
    (read : Dc.ReadLabel d α) :
    (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ (wordLabelRequest Dc N w).labels := by
  show _ ∈ (wordReadLabels_finite Dc N w).toFinset
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_iUnion.mpr ⟨sign, Set.mem_iUnion.mpr
    ⟨j, Set.mem_iUnion₂.mpr ⟨d, hN, α, ⟨reach, read⟩, rfl⟩⟩⟩

end Hilbert16.CleanRoom.Cleanup
