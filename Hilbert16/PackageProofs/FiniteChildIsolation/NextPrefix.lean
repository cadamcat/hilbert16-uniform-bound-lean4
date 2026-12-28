import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.ActualRequest
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.SeamData
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Recoupling
import Hilbert16.PackageProofs.FiniteChildIsolation.RegularPieces
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
/-!
# The coupled prefix on the finite child continuation

The actual continuation supplies smooth band pieces and the selected collar.
The coupling at the next level uses those same rooms and retained old joins.
Source: 03-separation.tex:270–294,321–433,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Construct the native next prefix on exactly the requested continuation.
Source: 03-separation.tex:270–294,321–433,1065–1116. -/
theorem exists_child_next_prefix {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) (ε : ℝ) (hε : 0 < ε)
    (hchoice : ChildCollarChoice G a earlier
      (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))) :
    ∃ next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a),
      next.history =
        V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp) := by
  exact NextPrefix.exists_recoupling G a earlier hp ε hε hchoice

end Hilbert16.PackageProofs.FiniteChildIsolation
