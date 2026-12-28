import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Shape invariance of factor demand -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The transport reads labels and words. The factor demand copies labels,
transitions and words, and appends uses computed from the listed labels and main uses. Rewrite
by the four equalities of `SameGrowthShape`, as for
`displayedMap_growthControlInvariant`.
Source: 03-separation.tex:93–103; 04-calculus.tex:299–306,315–354. -/
theorem displayedFactorDemand_growthControlInvariant
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (L L' : PacketRequest m n k b) (h : L.SameGrowthShape L') :
    (∀ K, displayedGrowthTransport F C γ scaleCoeff L K =
        displayedGrowthTransport F C γ scaleCoeff L' K) ∧
      (displayedFactorDemand C γ L).SameGrowthShape
        (displayedFactorDemand C γ L') := by
  unfold PacketRequest.SameGrowthShape at h
  obtain ⟨hl, hd, ht, hder⟩ := h
  refine ⟨fun K => ?_, ?_⟩
  · unfold displayedGrowthTransport
    rw [hl, hd, hder]
  · have huses : (displayedFactorDemand C γ L).domainUses =
        (displayedFactorDemand C γ L').domainUses := by
      unfold displayedFactorDemand
      rw [hl, hd]
    unfold PacketRequest.SameGrowthShape displayedFactorDemand
    exact ⟨hl, huses, ht, hder⟩

end Hilbert16.ExponentialMonomial
