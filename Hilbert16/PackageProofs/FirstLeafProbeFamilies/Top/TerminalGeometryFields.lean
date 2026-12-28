import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeTerminalRecordGeometry
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
/-!
# Quantitative fields of the exact terminal narrowing

The canonical last-collar narrowing retains the original numerical geometry,
the restricted band domains and their good contours. The selected test equation
carries these data to the original controlled family.
Source: 03-separation.tex:1065–1166,1335–1374; 02-flags.tex:581–634.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Exact member tests and the actual terminal narrowing preserve the
numerical geometry, ordinary values and good contours. -/
theorem probe_terminal_geometry_fields {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (T' : PacketTest F n b R')
    (request : R = R') (test : HEq T T')
    (p : Fin m) (last : p.val + 1 = m) (N : AngularNarrowing T.geometry p)
    {left : ℝ} (narrowing : HEq N (terminalCut T.geometry p last left)) :
    T.ordinary.value = T'.ordinary.value ∧
    T.geometry.commonStart = T'.geometry.commonStart ∧
    N.geometry.commonStart = max T'.geometry.commonStart left ∧
    N.geometry.constant = T'.geometry.constant ∧
    N.geometry.polylogPower = T'.geometry.polylogPower ∧
    N.geometry.bufferPower = T'.geometry.bufferPower ∧
    N.geometry.sideWeight = T'.geometry.sideWeight ∧
    N.geometry.epsilon = T'.geometry.epsilon ∧
    N.geometry.error = T'.geometry.error ∧
    (∀ sign j, (N.geometry.room sign j).domain ⊆ (T'.geometry.room sign j).domain) ∧
    (∀ sign j, (N.geometry.room sign j).good = (T'.geometry.room sign j).good) := by
  subst R'
  cases eq_of_heq test
  cases eq_of_heq narrowing
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact (terminalCut T.geometry p last left).domains
  · exact terminalNarrowRoom_good T.geometry p

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
