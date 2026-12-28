import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyWidths
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
/-!
# Original numerical data at a fixed far threshold

Common widths and the selected angular controls supply the existing
uniform-data record without choosing another family or changing bounds.
Source: 03-separation.tex:91–112,174–205,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- The actual fixed coupling inherits the numerical uniform controls
from its selected family and the finite request that produced it. -/
theorem leaf_family_uniform_controls
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {p : Fin m} {ell : Space m} (G : CoupledFamily S.family S.evaluation p ell)
    (far : CoupledFarThreshold G) (hfar : far.threshold = G.bounds.threshold)
    (hroot : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (hzero : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (hweight : Hilbert16.RootTargets.leadingSideWeight F ≤ R.minimumSideWeight)
    (horder : 2 ≤ R.taylorOrder) :
    Nonempty (Hilbert16.RootTargets.FirstBandUniformData S.family S.evaluation G.bounds) := by
  obtain ⟨W, hwidth, hmargin, _⟩ := leaf_family_widths S G far
  refine ⟨{
    raw_root := hroot
    zeroth := hzero
    first := hfirst
    polylogPower := S.controls.polylogPower
    polylog_bound := S.controls.polylog_bound
    bufferPower := S.controls.bufferPower
    buffer_bound := S.controls.buffer_bound
    sideWeight := S.controls.sideWeight
    side_weight_bound := S.controls.side_weight_bound
    leading_buffer := fun i r child hfree hlt hpos hzero =>
      Hilbert16.RootTargets.leading_buffer_of_sideWeight F
        (S.family.test i).geometry (hweight.trans (S.family.test i).side_weight_guard)
        r child hfree hlt hpos hzero
    epsilon := S.controls.epsilon
    epsilon_positive := S.controls.epsilon_positive
    epsilon_fixed := S.controls.epsilon_fixed
    second_order := fun i =>
      (horder.trans (Nat.le_add_left _ _)).trans (S.family.test i).geometry_order
    widthPower := W
    room_widths := by
      intro i sign j u hu hready
      rw [← hfar] at hready
      exact hwidth i sign j u hu hready
    marginConstant := S.family.commonBound
    marginConstant_positive := S.family.commonBound_positive
    side_margin := by
      intro i sign j u hu hready
      rw [← hfar] at hready
      exact hmargin i sign j u hu hready }⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
