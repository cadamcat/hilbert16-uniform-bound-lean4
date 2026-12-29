import Hilbert16.ExponentialMonomial.SourceControls.Pending.IndexedSourceOrigins
import Hilbert16.ExponentialMonomial.Pending.DisplayedIndexedSourceThreshold
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourcePoint
import Hilbert16.ExponentialMonomial.Pending.DisplayedIndexedSourceCertificates
import Hilbert16.ExponentialMonomial.Pending.DisplayedPositiveSourceDecomposition
import Hilbert16.ExponentialMonomial.Pending.DisplayedRootSourceDecomposition
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceCount
import Hilbert16.ExponentialMonomial.Pending.FormulaBaseSourceAdmission
import Hilbert16.ExponentialMonomial.Pending.FormulaBaseSourceCount
/-! # One common family of certified root and positive raw decompositions -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom

/-- One common family of raw decompositions retains exact original sources
and both numerical factors before the decomposition is selected.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
theorem displayedCanonicalRawSourceData_with_numerical_tail {Tag : Type} {m n k : ℕ}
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
      ∀ direction : DefectDirection (n + k),
        Nonempty (DisplayedRawSourceDataWithOrigins C gamma scaleCoeff scaleRep h_src A E B hL
          i sign band sign ⟨band.castSucc, alpha⟩ word direction H lambda K) := by
  classical
  obtain ⟨K, hK, H, hcomparisons, hready, paid, hcanonical⟩ :=
    displayedIndexedSources_uniformThreshold_with_numerical_tail C gamma scaleCoeff scaleRep h_src A E B
      lambda hlambda hlambda1
  refine ⟨K, hK, H, hcomparisons, hready, paid, ?_⟩
  intro i sign band alpha hlabel word hword direction
  by_cases hzero : band.val = 0
  · obtain ⟨d, hdcount⟩ := displayedRootSourceDecomposition_exists
      C gamma scaleCoeff scaleRep h_src (E i) sign band hzero alpha hlabel word direction H
    refine ⟨{
      decomposition := d
      count_le := by rw [hdcount]; exact Nat.zero_le _
      precision_le := by
        intro q
        have hfalse : q.val < 0 := by simpa [hdcount] using q.isLt
        omega
      costLower_le := by
        intro q
        have hfalse : q.val < 0 := by simpa [hdcount] using q.isLt
        omega
      prefactor_le := by
        intro q
        have hfalse : q.val < 0 := by simpa [hdcount] using q.isLt
        omega
      losses := by
        intro eta c heta hc cut hB q
        have hfalse : q.val < 0 := by simpa [hdcount] using q.isLt
        omega
      base := by
        intro q
        have hfalse : q.val < 0 := by simpa [hdcount] using q.isLt
        omega
      join_base := by
        intro q
        have hfalse : q.val < 0 := by simpa [hdcount] using q.isLt
        omega
      origin := by
        intro q
        have hfalse : q.val < 0 := by simpa [hdcount] using q.isLt
        omega
    }⟩
  · have hwordQ : word ∈ Q.derivatives :=
      (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src).2.2.1 hword
    let f := sourceDisplayedFormula C gamma sign band alpha
    have hrequested : ∀ a ∈ f.atoms, RequestedSourceObject Q sign band a := by
      intro a ha
      exact sourceDisplayedFormula_requested_of_occurrence C gamma scaleCoeff scaleRep h_src
        sign band alpha hlabel a ha
    obtain ⟨D⟩ := formulaBaseSourceData_exists B.toUniformPacketBounds i sign band f
      word direction hrequested hwordQ
    let points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma)
        (σ := scaleCoeff) (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
        DisplayedSourcePointData (E i) gamma sign band alpha z := fun z hz =>
      Classical.choice (displayedSourcePointData_of_occurrence C gamma scaleCoeff scaleRep h_src
        (E i) sign band alpha hz.2 (B.coverage i z hz.1.2))
    obtain ⟨S⟩ := hcanonical i sign band alpha hlabel word hword direction D points
    obtain ⟨d, hdcount, e, hsource⟩ := displayedPositiveSourceDecomposition_exists
      C gamma scaleCoeff scaleRep h_src B.toUniformPacketBounds i sign band hzero alpha
      word direction D points H (fun u hu => hready i u hu) lambda K S
    have hcount : d.count ≤ displayedSourceExpansionCount C gamma
        (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q) * B.sourceCount := by
      rw [hdcount]
      calc
        Fintype.card D.Index ≤
            (formulaSourceExpansion f word).length * B.sourceCount := D.card_index_le
        _ ≤ displayedSourceExpansionCount C gamma
              (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q) * B.sourceCount :=
          Nat.mul_le_mul_right _ (displayedSourceExpansion_length_le C gamma
            (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q) sign band alpha hlabel
            word hword)
    have hcert := displayedIndexedSources_certificates C gamma scaleCoeff scaleRep h_src A E B
      hL hLJ i sign band alpha word direction D points H (fun u hu => hready i u hu)
      lambda hlambda (le_of_lt hlambda1) K S
    refine ⟨{
      decomposition := d
      count_le := hcount
      precision_le := by
        intro q
        rw [hsource q]
        exact hcert.1 (e q)
      costLower_le := by
        intro q
        rw [hsource q]
        exact hcert.2.1 (e q)
      prefactor_le := by
        intro q
        rw [hsource q]
        exact hcert.2.2.1 (e q)
      losses := by
        intro eta c heta hc cut hB q
        rw [hsource q]
        exact hcert.2.2.2.1 eta c heta hc cut hB (e q)
      base := by
        intro q
        rw [hsource q]
        exact hcert.2.2.2.2.1 (e q)
      join_base := by
        intro q
        rw [hsource q]
        exact hcert.2.2.2.2.2 (e q)
      origin := by
        intro q
        rw [hsource q]
        exact displayedIndexedSources_exact_origin C gamma scaleCoeff scaleRep h_src A E
          B.toUniformPacketBounds i sign band alpha word direction D points H
          (fun u hu => hready i u hu) lambda K S (e q)
    }⟩

end Hilbert16.ExponentialMonomial
