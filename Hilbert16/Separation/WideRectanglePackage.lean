import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.DependentRectangleUpgrade
import Hilbert16.Separation.Pending.FreeRectangleUpgrade
/-!
The wide-rectangle upgrade, split by the type of the preceding node.
Source: 03-separation.tex:959–1058,1401–1407.
-/

open Set Filter Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Pull back a wide rectangle by the preceding logarithm: a free preceding node
uses its continuation rule, a dependent one the band estimates.
Source: 03-separation.tex:959–1058,1401–1407. -/
theorem separation_wide_rectangle_upgrade_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B)
    (bounded : BoundedSlopeSuppression G B) (central : LargeSlopeCentralSuppression G B)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hrule : A.PrecedingFreeRules p) :
    Nonempty (PrecedingTransitionUpgrade G B) := by
  by_cases hfree : ∃ hp : 0 < p.val, previousLevel p hp ∈ Set.range F.freeNode
  · exact free_preceding_transition_upgrade G Q B bounded central hstart hrule hfree
  · exact dependent_preceding_transition_upgrade G Q B bounded central hstart
      (fun hp h => hfree ⟨hp, h⟩)

end Hilbert16.Blueprint.Packages
