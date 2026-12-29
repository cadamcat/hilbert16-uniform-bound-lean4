import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
/-!
# Numerical comparison tails for all members

The ready filter of a family reads clock-free levels past each member's own start and past the family's own
clock positions (the same filter as `Hilbert16.Separation.readyFilter`): a common far threshold is a threshold in
the rate and gap inequalities, and the estimates hold on each full forward domain once those hold.
Source: 03-separation.tex:91–112,1335–1407; 04-calculus.tex:40–43,59–68.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A threshold uses only comparison expressions of the family's own threshold.
Source: 03-separation.tex:91–112; 04-calculus.tex:36–52. -/
def familyGate {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Prop :=
  ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
