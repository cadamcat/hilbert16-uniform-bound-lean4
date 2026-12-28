import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedMembers
/-!
# Transporting the exponent representation of a selected coupling

Equality of exponent functions transports the coupling and its quantitative
control together. Numeric controls and the actual selected prefixes are
preserved, so a previously constructed child record retains its next node.
Source: 03-separation.tex:270–294,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Change only the equal exponent representation, keeping all coupled
quantities and selected histories through heterogeneous equality. -/
theorem leaf_coupling_exponent_transport_sources {R : PacketRequest m n k b} {p : Fin m}
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {ell₁ ell₂ : Space m} (h : ell₁ = ell₂)
    (G₁ : CoupledFamily S.family S.evaluation p ell₁)
    (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁)
    (band : Fin m) (source : ∀ q sign r, (G₁.packet q sign).sourceBand r = band) :
    ∃ (G₂ : CoupledFamily S.family S.evaluation p ell₂)
      (Q₂ : CoupledQuantitativeControl G₂) (P₂ : SelectedCoupledFamily D.pathSupply G₂),
      G₂.bounds.constant = G₁.bounds.constant ∧ G₂.bounds.threshold = G₁.bounds.threshold ∧
      Q₂.far.threshold = Q₁.far.threshold ∧ Q₂.cutoffLoss.value = Q₁.cutoffLoss.value ∧
      (∀ q sign r, (G₂.packet q sign).sourceBand r = band) ∧
      ∀ q, HEq (P₁.selected q) (P₂.selected q) ∧
        (P₂.selected q).history = (P₁.selected q).history ∧
        (P₂.selected q).control.far.threshold = (P₁.selected q).control.far.threshold ∧
        (P₂.selected q).coupled.bounds.threshold = (P₁.selected q).coupled.bounds.threshold := by
  cases h
  exact ⟨G₁, Q₁, P₁, rfl, rfl, rfl, rfl, source, fun _ => ⟨HEq.rfl, rfl, rfl, rfl⟩⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
