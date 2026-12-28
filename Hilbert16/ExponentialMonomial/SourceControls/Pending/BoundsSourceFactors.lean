import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Two separate factor comparisons for the displayed output bounds -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Split the requested atom. In the raw case use H.origin at the same
index and strengthen its readiness; lambda=(reserve+1)/2 is at least 1/2.
For backgrounds and background raws select the literal base index in
B.sources: displayedDecompositionOfBase preserves both factors and cost.
Use the corresponding readiness projection for active-domain inclusion.
Logarithm and cutoff requested cases are impossible.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
theorem displayedBounds_source_factors {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (N : ℕ) (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep h_src ι A E B) :
    ∀ so : PacketSourceIndex
      (displayedDifferentiatedBoundsOfBase F C gamma scaleCoeff scaleRep h_src ι A E B N
        H.toDisplayedBaseRawInput).toUniformPacketBounds,
    ∃ si : PacketSourceIndex B.toUniformPacketBounds,
      si.member = so.member ∧ si.sign = so.sign ∧ si.band = so.band ∧
      so.term.mechanism.joinIndex = si.term.mechanism.joinIndex ∧
      so.term.cost = si.term.cost ∧
      (1 / 2 : ℝ) * si.term.precision ≤ so.term.precision ∧
      (1 / 2 : ℝ) * si.term.costLower ≤ so.term.costLower ∧ so.active ⊆ si.active := by
  have hWQ := displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src
  intro so
  rcases so with ⟨i, sign, j, a, ha, word, hw, direction, q⟩
  cases a with
  | raw s α =>
    -- The stored raw term is the origin term, read at the merged threshold.
    obtain ⟨sb, hmem, hsign, hband, hjoin, hcost, hprec, hlower, hactive⟩ :=
      H.origin i sign j s α ha word hw direction q
    refine ⟨sb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hmem
    · exact hsign
    · exact hband
    · simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        strengthenDecomposition, strengthenSource] using hjoin
    · simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        strengthenDecomposition, strengthenSource] using hcost
    · have hhalf : (1 / 2 : ℝ) ≤ (B.joinReserve + 1) / 2 :=
        div_le_div_of_nonneg_right (by linarith [B.joinReserve_positive]) (by norm_num)
      refine (mul_le_mul_of_nonneg_right hhalf sb.term.precision_positive.le).trans ?_
      simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        strengthenDecomposition, strengthenSource] using hprec.ge
    · refine (mul_le_of_le_one_left sb.term.costLower_positive.le
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        strengthenDecomposition, strengthenSource] using hlower.ge
    · intro z hz
      exact hactive z ((A.test i).weaken_domain_subset hWQ hz.1.1.1.1)
        (displayedMergedThreshold_ready_raw B N H.rawThreshold hz.1.1.2.2) hz.2
  | background s j' l =>
    let si : PacketSourceIndex B.toUniformPacketBounds :=
      ⟨i, sign, j, .background s j' l,
        displayedRequested_background F C gamma scaleCoeff scaleRep ha, word,
        (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src).2.2.1 hw,
        direction, q⟩
    refine ⟨si, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [si]
      simp [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        displayedDecompositionOfBase, displayedSourceOfBase, displayedMechanism_joinIndex]
    · dsimp only [si]
      simp [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        displayedDecompositionOfBase, displayedSourceOfBase]
    · refine (mul_le_of_le_one_left si.term.precision_positive.le
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        displayedDecompositionOfBase, displayedSourceOfBase] using le_rfl
    · refine (mul_le_of_le_one_left si.term.costLower_positive.le
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        displayedDecompositionOfBase, displayedSourceOfBase] using le_rfl
    · intro z hz
      exact ⟨⟨⟨(A.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1, hz.1.1.2.1,
        displayedMergedThreshold_ready_base B N H.rawThreshold hz.1.1.2.2⟩, trivial⟩, hz.2⟩
  | backgroundRaw l s α =>
    let si : PacketSourceIndex B.toUniformPacketBounds :=
      ⟨i, sign, j, .backgroundRaw l s α,
        displayedRequested_backgroundRaw F C gamma scaleCoeff scaleRep h_src ha, word,
        (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src).2.2.1 hw,
        direction, q⟩
    refine ⟨si, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [si]
      simp [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        displayedDecompositionOfBase, displayedSourceOfBase, displayedMechanism_joinIndex]
    · dsimp only [si]
      simp [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        displayedDecompositionOfBase, displayedSourceOfBase]
    · refine (mul_le_of_le_one_left si.term.precision_positive.le
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        displayedDecompositionOfBase, displayedSourceOfBase] using le_rfl
    · refine (mul_le_of_le_one_left si.term.costLower_positive.le
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
        displayedDecompositionOfBase, displayedSourceOfBase] using le_rfl
    · intro z hz
      refine ⟨⟨⟨(A.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
        hz.1.1.2.1, displayedMergedThreshold_ready_base B N H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
      obtain ⟨v, hv, hs, hb, hl, ho, hvz⟩ := hz.1.2
      exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, hl, ho,
        (A.test i).ownerRegion_weaken_subset hWQ _ _ _ hvz⟩
  | logarithm _ _ _ =>
    exact (displayedRequested_not_logarithm F C gamma scaleCoeff scaleRep ha).elim
  | cutoff _ =>
    exact (displayedRequested_not_cutoff F C gamma scaleCoeff scaleRep ha).elim

end Hilbert16.ExponentialMonomial
