import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Factor demand below a merged request -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The factors of a label in the merged request are already uses of its
fixed source request (`taylorFactorUses_subset_of_label`). Compose with the
source refinement to `Q`; the other items and controls are copied from `L`,
whose growth extension below the merge already has the required controls.
Source: 04-calculus.tex:299–306,315–354. -/
theorem displayedFactorDemand_growthExtension_merge
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q L : PacketRequest m n k b}
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (hL : L.GrowthExtension
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)) :
    (displayedFactorDemand C γ L).GrowthExtension Q := by
  let S := displayedSourceRequest F C γ scaleCoeff scaleRep R
  let M := displayedMergeRequest F C γ scaleCoeff scaleRep R Q
  have hMQ : M.Refines Q := by
    have hRS : R.Refines S := displayedSourceRequest_refines F C γ scaleCoeff scaleRep R
    have ht := hRS.2.2.2.2.2.2.1
    rcases hRQ with ⟨hl', _, hd', hu', _, _, ht', _, _, _, _, _, _⟩
    exact ⟨(displayedOutputLabels_subset_sourceLabels F C γ scaleCoeff R).trans hl',
      subset_rfl, hd', hu', le_rfl, fun _ => le_rfl,
      fun t h => ht' t (ht t h), subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl,
      fun _ h => h⟩
  have hLQ : L.Refines Q := hL.refines.trans hMQ
  rcases hMQ with ⟨-, -, -, huM, -, -, -, -, -, -, -, -, -, -⟩
  rcases hLQ with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hr⟩
  refine ⟨⟨hl, hj, hd, ?_, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hr⟩,
    hL.retainedJoins, hd, hL.maximumJoinEpsilon, hL.normalizations, hL.jetOrder,
    hL.taylorOrder, hL.backstep, hL.angularBufferPowers, hL.safeIntervalLength,
    hL.collarWindowConstant⟩
  intro u huD
  rcases List.mem_append.mp huD with huL | huF
  · exact hu u huL
  · rcases List.mem_append.mp huF with label | occurrence
    · obtain ⟨p, hp, hfac⟩ := List.mem_flatMap.mp label
      have hpS : p ∈ displayedOutputLabels F C γ scaleCoeff R :=
        hL.refines.1 (Finset.mem_toList.mp hp)
      exact huM u (taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R hpS u hfac)
    · obtain ⟨v, hv, hfac⟩ := List.mem_flatMap.mp occurrence
      have main : v.backgroundNode = none := by
        by_contra hb
        simp [taylorFactorUsesAt, hb] at hfac
      exact huM u (taylorFactorUses_subset_of_use F C γ scaleCoeff scaleRep R
        (hL.refines.2.2.2.1 v hv) main u hfac)

#print axioms displayedFactorDemand_growthExtension_merge

end Hilbert16.ExponentialMonomial
