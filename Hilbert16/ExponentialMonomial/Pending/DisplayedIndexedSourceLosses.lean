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
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedRetainedTermLosses
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # All differentiated losses of the original indexed source products -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Apply the numerical base certificate to the SAME original index and cut,
then transport every loss and all-source cost bound using the exact indexed
cost, mechanism, precision and support identities. The sources and fixed
raw/join coefficient pair precede every numerical level. The current join
weight and retained reserve are unchanged.
Source: 03-separation.tex:187–205; 04-calculus.tex:407–452. -/
theorem displayedIndexedSources_losses {Tag : Type} {m n k : ℕ}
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
    (lambda : ℝ) (hlambda : 0 < lambda) (K : ℝ)
    (S : DisplayedIndexedSources C gamma scaleCoeff scaleRep h_src B.toUniformPacketBounds
      i sign band alpha word direction D points H lambda K) :
    ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ cut : RateThreshold m,
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c cut →
      ∀ q, DisplayedTermLosses F C gamma scaleCoeff scaleRep h_src A E i (.raw sign ⟨band.castSucc, alpha⟩) (S.source q)
        (kappa * eta) (kappa * c + kappa') B.joinWeight (B.joinReserve / lambda) cut := by
  intro eta c heta hc cut hsource q
  let sb := D.baseIndex q
  let loss := kappa * eta
  let cOut := kappa * c + kappa'
  have hloss_le : eta ≤ loss :=
    le_mul_of_one_le_left heta hL.factor_ge_one
  have hc_le : c ≤ cOut :=
    (le_mul_of_one_le_left hc hL.factor_ge_one).trans
      (le_add_of_nonneg_right hL.shift_nonneg)
  let s0 := displayedSourceOfBase F C gamma scaleCoeff scaleRep h_src (E sb.member) hready sb.term
  have hbase : DisplayedTermLosses F C gamma scaleCoeff scaleRep h_src A E sb.member (.raw sign ⟨band.castSucc, alpha⟩) s0
      loss cOut B.joinWeight B.joinReserve cut :=
    displayedTermLosses_ofBase F C gamma scaleCoeff scaleRep h_src A E B
      hsource hloss_le hc_le B.joinReserve le_rfl sb (.raw sign ⟨band.castSucc, alpha⟩)
      (by
        intro z hd
        have refines := displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src
        exact displayed_expansion_demand h_src
          (PacketTest.mainDemandAt_mono ((A.test i).ownerRegion_weaken_subset refines) hd)
          (word := word) q.1)
      (hL.at_source heta hc hsource sb)
      (fun j' hj z hz hcut =>
        hLJ.join_loss eta c heta hc sb.member j' z
          (hsource.join_factor_loss sb j' hj z hz hcut))
      hready
  have hmech : (S.source q).mechanism = s0.mechanism := by
    rw [S.mechanism q]; rfl
  have hcost : (S.source q).cost = s0.cost := by
    rw [S.cost q]; rfl
  have hlower : (S.source q).costLower = s0.costLower := by
    rw [S.costLower q]; rfl
  have hprec : (S.source q).precision = lambda * s0.precision := by
    rw [S.precision q]; rfl
  have hactive : ∀ z ∈ ((A.test i).geometry.room sign band).domain,
      H.Ready (A.test i).path z.re → (S.source q).value z ≠ 0 → s0.value z ≠ 0 := by
    intro z _ _ hv
    have hv' : (S.source q).value z =
        displayedSourceCoefficient (E i) gamma sign band alpha points word q.1 z *
          sb.term.value z := by
      simpa [FormulaBaseSourceData.value, sb] using congr_fun (S.value q) z
    rw [hv'] at hv
    change sb.term.value z ≠ 0
    exact right_ne_zero_of_mul hv
  exact displayedTermLosses_retained C gamma scaleCoeff scaleRep h_src A E i
    s0 (S.source q) hbase lambda hlambda hmech hcost hlower hprec hactive

end Hilbert16.ExponentialMonomial
