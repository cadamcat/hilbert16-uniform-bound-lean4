import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
/-!
# The displayed monomial map reads only the shape of a request

Source: 03-separation.tex:93–103; 04-calculus.tex:101–109,288–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m n k : ℕ} {b : Space n}

/-- The growth constant and the preparation of the displayed monomial map read only the shape of a
request. Source: 04-calculus.tex:101–109,288–354. -/
theorem displayedMap_growthControlInvariant {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (L L' : PacketRequest m n k b) (h : L.SameGrowthShape L') :
    (∀ K, displayedGrowthTransport F C γ scaleCoeff L K =
        displayedGrowthTransport F C γ scaleCoeff L' K) ∧
      (displayedSourceRequest F C γ scaleCoeff scaleRep L).SameGrowthShape
        (displayedSourceRequest F C γ scaleCoeff scaleRep L') := by
  unfold PacketRequest.SameGrowthShape at h
  obtain ⟨hl, hd, ht, hder⟩ := h
  refine ⟨fun K => ?_, ?_⟩
  · unfold displayedGrowthTransport
    rw [hl, hd, hder]
  · have hts : displayedSourceTransitions C γ L = displayedSourceTransitions C γ L' := by
      unfold displayedSourceTransitions
      rw [ht]
    have hbase : displayedBaseUses F C γ scaleCoeff L = displayedBaseUses F C γ scaleCoeff L' := by
      unfold displayedBaseUses
      rw [hd, ht, hts]
    have hmain : displayedMainUses F C γ scaleCoeff L = displayedMainUses F C γ scaleCoeff L' := by
      unfold displayedMainUses PacketRequest.mainBandUses
      rw [hbase, hl]
    have hout : displayedOutputLabels F C γ scaleCoeff L =
        displayedOutputLabels F C γ scaleCoeff L' := by
      unfold displayedOutputLabels
      rw [hl, ht]
    have hlab : displayedSourceLabels F C γ scaleCoeff L =
        displayedSourceLabels F C γ scaleCoeff L' := by
      unfold displayedSourceLabels
      rw [hout]
    have huses : displayedSourceUses F C γ scaleCoeff L =
        displayedSourceUses F C γ scaleCoeff L' := by
      unfold displayedSourceUses taylorFactorSources
      rw [hmain, hout]
    unfold PacketRequest.SameGrowthShape
    refine ⟨hlab, huses, ?_, hder⟩
    change displayedSourceTransitions C γ L ++ L.transitions.flatMap (displayedFactorTransitions C γ) =
      displayedSourceTransitions C γ L' ++ L'.transitions.flatMap (displayedFactorTransitions C γ)
    rw [hts, ht]

#print axioms displayedMap_growthControlInvariant

end Hilbert16.ExponentialMonomial
