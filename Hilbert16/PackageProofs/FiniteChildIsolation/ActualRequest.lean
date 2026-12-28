import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoiceNext
import Hilbert16.PackageProofs.FiniteChildIsolation.Epsilon
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
import Hilbert16.PackageProofs.FiniteChildIsolation.StateFacts
/-!
# The actual later request for a finite child transition

A positive ceiling chosen from the finite earlier upgrades produces a
continuation with its smaller collar, finite transition and child labels.
The original path, lift and old joins are retained on that same history.
Source: 03-separation.tex:91–112,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The finite earlier upgrades supply the ceiling before the actual later
state is chosen; that state retains every earlier selected join.
Source: 03-separation.tex:1080–1116. -/
theorem exists_child_collar_history {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      let R' := childRequest G a ε hε
      let hr := childRequest_extension G a ε hε
      let h := V.next G.history R' hr (childRequest_heldDemandsKept G a ε hε hp)
      ChildCollarChoice G a earlier h ∧
      SamePacketPath G.test ((V.state h).family.test ()) ∧
      G.test.workingAnchor ≤ ((V.state h).family.test ()).workingAnchor ∧
      ((V.state h).evaluation ()).lift = (G.evaluation ()).lift ∧
      ∀ sign j, j < p →
        ((V.state h).family.test ()).geometry.epsilon j = G.test.geometry.epsilon j ∧
        ∀ u, (((V.state h).family.test ()).geometry.room sign j).start < u →
          (G.test.geometry.room sign j).start < u →
          (((V.state h).family.test ()).geometry.room sign j).good u =
            (G.test.geometry.room sign j).good u := by
  obtain ⟨ε, hε, hsmall⟩ := exists_child_epsilon G a earlier
  refine ⟨ε, hε, childCollarChoice_next G a earlier ε hε hp hsmall, ?_, ?_, ?_, ?_⟩
  · exact V.same_path G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  · exact V.anchor G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  · exact V.lifts G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  · intro sign j hj
    exact V.joins G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
      sign j (G.control.retained_joins j hj)

end Hilbert16.PackageProofs.FiniteChildIsolation
