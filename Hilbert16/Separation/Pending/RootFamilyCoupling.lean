import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootFamilyCoupling
import Hilbert16.RootTargets.RootControl
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# The first-band coupling with coefficients `ell` over a controlled family

The first-band coupled packet of every member with coefficients `ell` (the root raw atom times the
empty normalization), its family constants and its first-band quantitative control, over `ℕ`.
Source: 03-separation.tex:270–294,1211–1224,1335–1354.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The family-level first-band coupling with coefficients `ell` and its control.
Source: 03-separation.tex:270–294,1211–1224,1335–1354. -/
theorem exists_root_family_coupling {D : PacketData C} {R'' : PacketRequest m n k b}
    {ell : Space m} (S₁ : ControlledHistoryFamily D R'')
    (B' : DifferentiatedPacketBounds S₁.family S₁.evaluation)
    (U : Hilbert16.RootTargets.FirstBandUniformData S₁.family S₁.evaluation B')
    (hweight : 2 + ∑ j : Fin m, |ell j| ≤ R''.minimumSideWeight) :
    ∃ G : CoupledFamily S₁.family S₁.evaluation C.firstBand ell,
      G.bounds = B' ∧ Nonempty (CoupledQuantitativeControl G) := by
  exact Hilbert16.PackageProofs.FirstLeafTargetFamilies.root_family_coupling
    (D := D) (ell := ell) S₁ B' U hweight

end Hilbert16.Separation
