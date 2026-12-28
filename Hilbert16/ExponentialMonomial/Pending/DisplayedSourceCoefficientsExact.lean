import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourceOccurrences
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceFormulaExact
import Hilbert16.ExponentialMonomial.Pending.FormulaBaseSourceSubstitution
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The same global coefficients give the original exact source sum -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- At z unfold every coefficient using the same points z hz. Apply
displayedNonroot_sourceFormula_exact in that room, with its original lift,
input membership and atom-domain admission. Then use D.exact_sum with that
one valuation. Finite positions, repeated terms and original base indices
are unchanged. Only pointwise values, not global equality of germs, are used.
Source: 04-calculus.tex:95–109,315–367,407–452. -/
theorem displayedSourceCoefficients_exact {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (i : ι) (sign : Bool) (band : Fin m) (hpos : band.val ≠ 0) (alpha : Space band.val)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (D : FormulaBaseSourceData B i sign band
      (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word) direction)
    (points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
      DisplayedSourcePointData (E i) gamma sign band alpha z)
    {z : ℂ} (hz : z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha)
    (main : ((A.test i).weaken
      (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src)).MainDemandAt
        (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q) sign ⟨band.castSucc, alpha⟩ z) :
    liftedDefect ((displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i)).raw
      sign ⟨band.castSucc, alpha⟩) word direction z =
        ∑ q : D.Index, D.value
          (displayedSourceCoefficient (E i) gamma sign band alpha points word) q z := by
  let P := points z hz
  let terms := formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word
  have hrawdomain : z ∈ (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src
      (E i)).domain sign ⟨band.castSucc, alpha⟩ :=
    (displayedEvaluationOfBase_coverAt F C gamma scaleCoeff scaleRep h_src (E i)
      (B.coverage i z hz.1.2)).1 sign _ main
  have hdomains : ∀ a ∈ (sourceDisplayedFormula C gamma sign band alpha).atoms, z ∈ a.domain (E i) := by
    intro a ha
    rcases (sourceTaylorSeriesFormula_scope C sign band (displayedTerms C gamma sign band alpha)).2
      a ha with ⟨l, rfl⟩ | ⟨l, β, hb, rfl⟩
    · exact hz.1.1.1
    · exact displayed_factor_mem F C gamma scaleCoeff scaleRep h_src (E i)
        (sign := sign) (j := band) (α := alpha) hrawdomain (l, β) hb
  have hformula := displayedNonroot_sourceFormula_exact C gamma scaleCoeff scaleRep h_src
    (E i) sign band hpos alpha P.room P.realization P.same_lift hrawdomain hdomains hz.1.1.1
    P.input_mem word direction
  have hexpand :
      liftedDefect ((displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i)).raw
        sign ⟨band.castSucc, alpha⟩) word direction z =
        (terms.map fun q => q.factor.eval P.realization.valuation ((A.test i).input z) *
          liftedDefect (q.atom.evaluation (E i)) q.sourceWord direction z).sum := by
    simpa [terms] using hformula
  have hsum := D.exact_sum P.realization.valuation hz.1
    (fun p => displayed_expansion_demand h_src hz.2 (word := word) p)
  have hcoeff (p : Fin terms.length) :
      displayedSourceCoefficient (E i) gamma sign band alpha points word p z =
        terms[p].factor.eval P.realization.valuation ((A.test i).input z) := by
    simp [displayedSourceCoefficient, terms, P, hz]
  calc
    liftedDefect ((displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i)).raw
        sign ⟨band.castSucc, alpha⟩) word direction z
        = (terms.map fun q => q.factor.eval P.realization.valuation ((A.test i).input z) *
            liftedDefect (q.atom.evaluation (E i)) q.sourceWord direction z).sum := hexpand
    _ = ∑ q : D.Index, D.value
          (fun p w => terms[p].factor.eval P.realization.valuation ((A.test i).input w)) q z := hsum
    _ = ∑ q : D.Index, D.value
          (displayedSourceCoefficient (E i) gamma sign band alpha points word) q z := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      unfold FormulaBaseSourceData.value
      rw [hcoeff q.1]

end Hilbert16.ExponentialMonomial
