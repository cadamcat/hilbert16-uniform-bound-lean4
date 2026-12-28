import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedIndexedSources
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceCoefficientsExact
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Exact positive-band decompositions from the original indexed products -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Enumerate the exact finite D.Index by Fintype.equivFin and use S.source.
The atom-domain field is hrawdomain. At a ready point, hready and
displayedSourceCoefficients_exact give the original sum; S.value rewrites
each summand, and the equivalence only reindexes that sum. Root count is
vacuous by hpos. Return the equivalence to preserve every source identity
when the final count, precision, loss and base witnesses are assembled.
Source: 03-separation.tex:174–205; 04-calculus.tex:95–109,407–452. -/
theorem displayedPositiveSourceDecomposition_exists {Tag : Type} {m n k : ℕ}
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
    (H : RateThreshold m)
    (hready : ∀ u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u)
    (lambda K : ℝ)
    (S : DisplayedIndexedSources C gamma scaleCoeff scaleRep h_src B
      i sign band alpha word direction D points H lambda K) :
    ∃ d : SourceDecomposition
      (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i))
      sign band (PacketAtom.raw sign ⟨band.castSucc, alpha⟩) word direction H,
      d.count = Fintype.card D.Index ∧
        ∃ e : Fin d.count ≃ D.Index, ∀ q, d.source q = S.source (e q) := by
  let count := Fintype.card D.Index
  let e : Fin count ≃ D.Index := (Fintype.equivFin D.Index).symm
  let d : SourceDecomposition
      (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i))
      sign band (PacketAtom.raw sign ⟨band.castSucc, alpha⟩) word direction H := {
    count := count
    source := fun q => S.source (e q)
    atom_domain := fun z hz =>
      (displayedEvaluationOfBase_coverAt F C gamma scaleCoeff scaleRep h_src (E i)
        (B.coverage i z ⟨hz.1.2.1, hready _ hz.1.2.2⟩)).1 sign _ hz.2
    exact_sum := by
      intro z hz
      have paidPoint : z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha :=
        displayedSourcePaidRegion_of_source (h := h_src) hz (hready _ hz.1.2.2)
      have hexact := displayedSourceCoefficients_exact C gamma scaleCoeff scaleRep h_src
        B i sign band hpos alpha word direction D points paidPoint hz.2
      have hsum : (∑ q : D.Index, D.value
          (displayedSourceCoefficient (E i) gamma sign band alpha points word) q z) =
          ∑ q : D.Index, (S.source q).value z := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [← S.value q]
      calc
        liftedDefect ((PacketAtom.raw sign ⟨band.castSucc, alpha⟩).evaluation
            (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i))) word direction z
          = liftedDefect ((displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i)).raw
              sign ⟨band.castSucc, alpha⟩) word direction z := rfl
        _ = ∑ q : D.Index, D.value (displayedSourceCoefficient (E i) gamma sign band alpha points word) q z := hexact
        _ = ∑ q : D.Index, (S.source q).value z := hsum
        _ = ∑ q : Fin count, (S.source (e q)).value z := (Equiv.sum_comp e (fun q => (S.source q).value z)).symm
    root_count := by
      intro h0
      exact False.elim (hpos h0)
  }
  refine ⟨d, rfl, e, fun q => rfl⟩

end Hilbert16.ExponentialMonomial
