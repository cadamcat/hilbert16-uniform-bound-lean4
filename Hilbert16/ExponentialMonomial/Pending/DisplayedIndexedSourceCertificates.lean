import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedIndexedSources
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourceOccurrences
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedIndexedSourceLosses
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Uniform numeric bounds and base witnesses for indexed source products -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- S's precision, costLower and prefactor identities and the original B
bounds give the first three conclusions. Apply the raw and join loss bounds at
the exact original index, then use displayedIndexedSources_losses for the same retained
product and one common numerical certificate/cut. All coefficient and source
choices precede the levels. For each remaining witness choose EXACTLY D.baseIndex q. S.value
makes original nonvanishing follow from product nonvanishing; hready then gives
its original active set. The mechanism and cost identities give the cutoff
conclusion, and the exact retained precision and costLower give the join
reserve cancellation. No source is recovered from an estimate.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–452. -/
theorem displayedIndexedSources_certificates {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    {kappa kappa' : ℝ}
    (hL : DisplayedRawLoss F C gamma scaleCoeff scaleRep h_src A E B kappa kappa')
    (hLJ : DisplayedRawJoinLoss F C gamma scaleCoeff scaleRep h_src A E B kappa kappa')
    (i : ι) (sign : Bool) (band : Fin m) (alpha : Space band.val)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (D : FormulaBaseSourceData B.toUniformPacketBounds i sign band
      (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word) direction)
    (points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
      DisplayedSourcePointData (E i) gamma sign band alpha z)
    (H : RateThreshold m)
    (hready : ∀ u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u)
    (lambda : ℝ) (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (K : ℝ)
    (S : DisplayedIndexedSources C gamma scaleCoeff scaleRep h_src B.toUniformPacketBounds
      i sign band alpha word direction D points H lambda K) :
    (∀ q, lambda * B.sourcePrecision ≤ (S.source q).precision) ∧
    (∀ q, lambda * B.sourcePrecision ≤ (S.source q).costLower) ∧
    (∀ q, (S.source q).prefactor ≤ B.constant * Real.exp K) ∧
    (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ cut : RateThreshold m,
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c cut →
      ∀ q, DisplayedTermLosses F C gamma scaleCoeff scaleRep h_src A E i (.raw sign ⟨band.castSucc, alpha⟩) (S.source q)
        (kappa * eta) (kappa * c + kappa') B.joinWeight (B.joinReserve / lambda) cut) ∧
    (∀ q, (S.source q).mechanism.joinIndex = none →
      ∃ sb : PacketSourceIndex B.toUniformPacketBounds,
        sb.term.mechanism.joinIndex = none ∧ sb.member = i ∧ sb.sign = sign ∧ sb.band = band ∧
        ∀ z ∈ ((A.test i).geometry.room sign band).domain,
          H.Ready (A.test i).path z.re → (S.source q).value z ≠ 0 →
          z ∈ sb.active ∧ (S.source q).cost z = sb.term.cost z) ∧
    (∀ q (j : Fin m), (S.source q).mechanism.joinIndex = some j →
      ∃ sb : PacketSourceIndex B.toUniformPacketBounds,
        sb.term.mechanism.joinIndex = some j ∧ sb.member = i ∧ sb.sign = sign ∧ sb.band = band ∧
        B.joinReserve * (sb.term.precision * sb.term.costLower) ≤
          (B.joinReserve / lambda) * ((S.source q).precision * (S.source q).costLower) ∧
        ∀ z ∈ ((A.test i).geometry.room sign band).domain,
          H.Ready (A.test i).path z.re → (S.source q).value z ≠ 0 → z ∈ sb.active) := by
  have hlambda0 : 0 ≤ lambda := hlambda.le
  have hreserve : B.joinReserve ≤ B.joinReserve / lambda := by
    rw [le_div_iff₀ hlambda]
    nlinarith [B.joinReserve_positive, hlambda1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [S.precision q]
    exact mul_le_mul_of_nonneg_left
      (B.toUniformPacketBounds.source_precision
        (D.baseIndex q).member (D.baseIndex q).sign (D.baseIndex q).band
        (D.baseIndex q).atom (D.baseIndex q).requested (D.baseIndex q).word
        (D.baseIndex q).word_requested (D.baseIndex q).direction (D.baseIndex q).index)
      hlambda0
  · intro q
    rw [S.costLower q]
    calc
      lambda * B.sourcePrecision ≤ B.sourcePrecision := by
        nlinarith [B.sourcePrecision_positive, hlambda0, hlambda1]
      _ ≤ (D.baseIndex q).term.costLower :=
        B.toUniformPacketBounds.source_cost_lower
          (D.baseIndex q).member (D.baseIndex q).sign (D.baseIndex q).band
          (D.baseIndex q).atom (D.baseIndex q).requested (D.baseIndex q).word
          (D.baseIndex q).word_requested (D.baseIndex q).direction (D.baseIndex q).index
  · intro q
    rw [S.prefactor q]
    exact mul_le_mul_of_nonneg_right
      (B.toUniformPacketBounds.source_prefactor
        (D.baseIndex q).member (D.baseIndex q).sign (D.baseIndex q).band
        (D.baseIndex q).atom (D.baseIndex q).requested (D.baseIndex q).word
        (D.baseIndex q).word_requested (D.baseIndex q).direction (D.baseIndex q).index)
      (Real.exp_pos K).le
  · exact displayedIndexedSources_losses C gamma scaleCoeff scaleRep h_src A E B
      hL hLJ i sign band alpha word direction D points H hready lambda hlambda K S
  · intro q hcut
    let sb : PacketSourceIndex B.toUniformPacketBounds := D.baseIndex q
    have hbaseNone : sb.term.mechanism.joinIndex = none := by
      change (D.baseIndex q).term.mechanism.joinIndex = none
      have hdisp : (displayedMechanism F C gamma scaleCoeff scaleRep
          (D.baseIndex q).term.mechanism).joinIndex = none := by
        rw [S.mechanism q] at hcut
        exact hcut
      exact (displayedMechanism_joinIndex F C gamma scaleCoeff scaleRep
        (D.baseIndex q).term.mechanism).symm.trans hdisp
    refine ⟨sb, hbaseNone, rfl, rfl, rfl, ?_⟩
    intro z hz hr hv
    have hactive : z ∈ sb.active := by
      apply displayed_product_active h_src D points q
      rw [← S.value q]
      exact hv
    have hcost : (S.source q).cost z = sb.term.cost z := by
      rw [S.cost q]
    exact ⟨hactive, hcost⟩
  · intro q j hj
    let sb : PacketSourceIndex B.toUniformPacketBounds := D.baseIndex q
    have hbaseJoin : sb.term.mechanism.joinIndex = some j := by
      change (D.baseIndex q).term.mechanism.joinIndex = some j
      have hdisp : (displayedMechanism F C gamma scaleCoeff scaleRep
          (D.baseIndex q).term.mechanism).joinIndex = some j := by
        rw [S.mechanism q] at hj
        exact hj
      exact (displayedMechanism_joinIndex F C gamma scaleCoeff scaleRep
        (D.baseIndex q).term.mechanism).symm.trans hdisp
    refine ⟨sb, hbaseJoin, rfl, rfl, rfl, ?_, ?_⟩
    · rw [S.precision q, S.costLower q]
      have hcancel : (B.joinReserve / lambda) *
          ((lambda * (D.baseIndex q).term.precision) * (D.baseIndex q).term.costLower) =
            B.joinReserve * ((D.baseIndex q).term.precision * (D.baseIndex q).term.costLower) := by
        field_simp [ne_of_gt hlambda]
      simpa [sb] using (le_of_eq hcancel.symm)
    · intro z hz hr hv
      apply displayed_product_active h_src D points q
      rw [← S.value q]
      exact hv

end Hilbert16.ExponentialMonomial
