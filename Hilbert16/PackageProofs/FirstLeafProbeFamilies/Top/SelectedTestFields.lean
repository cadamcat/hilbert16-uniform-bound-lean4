import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
/-!
# Test fields on the actual selected histories

The selected family's heterogeneous test equation preserves the path, anchor,
rooms and collar parameters used by finite isolation.
Source: 03-separation.tex:1211–1287,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The concrete test fields agree across the selected request equation. -/
theorem probe_selected_test_fields {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (T' : PacketTest F n b R')
    (request : R = R') (test : HEq T T') :
    T.path = T'.path ∧ T.workingAnchor = T'.workingAnchor ∧
      (∀ sign j, T.geometry.room sign j = T'.geometry.room sign j) ∧
      T.geometry.epsilon = T'.geometry.epsilon := by
  subst R'
  cases eq_of_heq test
  exact ⟨rfl, rfl, fun _ _ => rfl, rfl⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
