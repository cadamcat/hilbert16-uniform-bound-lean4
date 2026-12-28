import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedIndexedSources
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourceOccurrences
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedIndexedSources
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceCoefficientsLoss
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # A common threshold for all original indexed source products -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom

/-- Choose both coefficient constants before a preliminary numerical source
cut, then fix the common product prefactor before all source indices and
point realizations. On the admitted band, the formula uses the original source atom at
that point. The coefficient extension vanishes elsewhere. Compose
the two bounds and apply displayedIndexedSources_exists. Copy the original
threshold-expression and readiness certificates without adding a request.
Source: 03-separation.tex:197–205; 04-calculus.tex:407–452. -/
theorem displayedIndexedSources_uniformThreshold_with_numerical_tail {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (lambda : ℝ) (hlambda : 0 < lambda) (hlambda1 : lambda < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u) ∧
      (NumericalSourceLossesOn E B → PaidByNumericalTail A B.threshold H) ∧
      ∀ (i : ι) (sign : Bool) (band : Fin m) (alpha : Space band.val),
      (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).RequestedMainLabel
        sign ⟨band.castSucc, alpha⟩ →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).derivatives →
      ∀ (direction : DefectDirection (n + k))
        (D : FormulaBaseSourceData B.toUniformPacketBounds i sign band
          (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word) direction)
        (points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
          DisplayedSourcePointData (E i) gamma sign band alpha z),
        Nonempty (DisplayedIndexedSources C gamma scaleCoeff scaleRep h_src B.toUniformPacketBounds
          i sign band alpha word direction D points H lambda K) := by
  obtain ⟨K, hK, K', hK'0, hcoeff⟩ :=
    displayedSourceCoefficients_uniformLoss C gamma scaleCoeff scaleRep h_src A E B
  have h1ml : 0 < 1 - lambda := sub_pos.mpr hlambda1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let eta0 : ℝ := (1 - lambda) * B.sourcePrecision / K
  have heta0 : 0 < eta0 := div_pos (mul_pos h1ml B.sourcePrecision_positive) hKpos
  obtain ⟨c0, H, hc0, hcomparisons, hbase, hLoss, numerical⟩ :=
    sourceLossCut_with_numerical_tail B eta0 heta0
  let Kout : ℝ := max 1 (K * c0 + K')
  have hready : ∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u :=
    fun i u hr e he => hr e (hbase e he)
  have hKeta0 : K * eta0 = (1 - lambda) * B.sourcePrecision := by
    calc
      K * eta0 = eta0 * K := mul_comm _ _
      _ = (1 - lambda) * B.sourcePrecision := div_mul_cancel₀ _ hKpos.ne'
  refine ⟨Kout, le_max_left _ _, H, hcomparisons, hready, numerical, ?_⟩
  intro i sign band alpha hlabel word hword direction D points
  apply displayedIndexedSources_exists C gamma scaleCoeff scaleRep h_src
    (B := B.toUniformPacketBounds) i sign band alpha word direction D points H
    (fun u hu => hready i u hu)
    lambda hlambda (le_of_lt hlambda1) Kout
  intro q z hz hH hvalue
  have hBready : B.threshold.Ready (A.test i).path z.re := hready i z.re hH
  by_cases used : z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha
  case neg =>
    have cost := (D.baseIndex q).term.cost_positive z hz hBready hvalue
    have right : 0 ≤ (1 - lambda) * (D.baseIndex q).term.precision *
        (D.baseIndex q).term.cost z + Kout :=
      add_nonneg (mul_nonneg (mul_nonneg h1ml.le (D.baseIndex q).term.precision_positive.le)
        cost.le) (zero_le_one.trans (le_max_left _ _))
    simpa only [displayedSourceCoefficient, dif_neg used, logPlusNorm, norm_zero,
      max_eq_left zero_le_one, Real.log_one] using right
  have hactive : z ∈ (D.baseIndex q).active :=
    ⟨⟨used.1, displayed_expansion_demand h_src used.2 (word := word) q.1⟩, hvalue⟩
  calc
    logPlusNorm (displayedSourceCoefficient (E i) gamma sign band alpha points word q.1 z) ≤
        K * (eta0 * (D.baseIndex q).term.cost z + c0) + K' :=
      hcoeff eta0 c0 heta0.le hc0 H hLoss
        i sign band alpha hlabel word hword direction D points q z hactive hH
    _ = (1 - lambda) * B.sourcePrecision * (D.baseIndex q).term.cost z +
        (K * c0 + K') := by rw [mul_add, ← mul_assoc, hKeta0]; ring
    _ ≤ (1 - lambda) * (D.baseIndex q).term.precision * (D.baseIndex q).term.cost z +
        Kout := by
      have hprec : B.sourcePrecision ≤ (D.baseIndex q).term.precision :=
        B.source_precision (D.baseIndex q).member (D.baseIndex q).sign (D.baseIndex q).band
          (D.baseIndex q).atom (D.baseIndex q).requested (D.baseIndex q).word
          (D.baseIndex q).word_requested (D.baseIndex q).direction (D.baseIndex q).index
      have hcost : 0 ≤ (D.baseIndex q).term.cost z :=
        ((D.baseIndex q).term.cost_positive z hz hBready hvalue).le
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprec h1ml.le) hcost)
        (le_max_right _ _)

/-- The common indexed source estimates with their retained baseline. -/
theorem displayedIndexedSources_uniformThreshold {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (lambda : ℝ) (hlambda : 0 < lambda) (hlambda1 : lambda < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (band : Fin m) (alpha : Space band.val),
      (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).RequestedMainLabel
        sign ⟨band.castSucc, alpha⟩ →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).derivatives →
      ∀ (direction : DefectDirection (n + k))
        (D : FormulaBaseSourceData B.toUniformPacketBounds i sign band
          (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word) direction)
        (points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
          DisplayedSourcePointData (E i) gamma sign band alpha z),
        Nonempty (DisplayedIndexedSources C gamma scaleCoeff scaleRep h_src B.toUniformPacketBounds
          i sign band alpha word direction D points H lambda K) := by
  obtain ⟨K, hK, H, comparisons, ready, _, indexed⟩ :=
    displayedIndexedSources_uniformThreshold_with_numerical_tail C gamma scaleCoeff scaleRep
      h_src A E B lambda hlambda hlambda1
  exact ⟨K, hK, H, comparisons, ready, indexed⟩

#print axioms displayedIndexedSources_uniformThreshold_with_numerical_tail

end Hilbert16.ExponentialMonomial
