import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RetainedSourceProduct
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedIndexedSources
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Retained source products on the literal original index type -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- For each q apply displayedRetainedSourceProduct to D.baseIndex q and
the coefficient with literal position q.1. Its member, sign and band are
definitionally the original ones. Choose these product witnesses together
and copy their six exact identities into DisplayedIndexedSources. No source
is selected by an estimate or replaced by an equal-cost source.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–452. -/
theorem displayedIndexedSources_exists {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (i : ι) (sign : Bool) (band : Fin m) (alpha : Space band.val)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (D : FormulaBaseSourceData B i sign band
      (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word) direction)
    (points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
      DisplayedSourcePointData (E i) gamma sign band alpha z)
    (H : RateThreshold m)
    (hready : ∀ u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u)
    (lambda : ℝ) (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (K : ℝ)
    (hfactor : ∀ (q : D.Index) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign band).domain → H.Ready (A.test i).path z.re →
      (D.baseIndex q).term.value z ≠ 0 →
      logPlusNorm (displayedSourceCoefficient (E i) gamma sign band alpha points word q.1 z) ≤
        (1 - lambda) * (D.baseIndex q).term.precision * (D.baseIndex q).term.cost z + K) :
    Nonempty (DisplayedIndexedSources C gamma scaleCoeff scaleRep h_src B
      i sign band alpha word direction D points H lambda K) := by
  classical
  have hprod (q : D.Index) :
      ∃ t : PacketSource
          (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i)) sign band H,
        t.mechanism =
            displayedMechanism F C gamma scaleCoeff scaleRep (D.baseIndex q).term.mechanism ∧
        t.value = (fun z => displayedSourceCoefficient (E i) gamma sign band alpha points word q.1 z *
          (D.baseIndex q).term.value z) ∧
        t.cost = (D.baseIndex q).term.cost ∧
        t.costLower = (D.baseIndex q).term.costLower ∧
        t.precision = lambda * (D.baseIndex q).term.precision ∧
        t.prefactor = (D.baseIndex q).term.prefactor * Real.exp K := by
    let sH := displayedSourceOfBase F C gamma scaleCoeff scaleRep h_src (E i) hready
      (D.baseIndex q).term
    exact PacketSource.retainedProduct sH
      (fun z => displayedSourceCoefficient (E i) gamma sign band alpha points word q.1 z)
      lambda hlambda hlambda1 K (by
        intro z hz hReady hne
        exact hfactor q z ((A.test i).weaken_domain_subset
          (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src) hz) hReady hne)
  choose source mechanism value cost costLower precision prefactor using hprod
  refine ⟨{
    source := source
    mechanism := ?_
    value := ?_
    cost := ?_
    costLower := ?_
    precision := ?_
    prefactor := ?_ }⟩
  · intro q
    exact mechanism q
  · intro q
    change (source q).value =
      (fun z => displayedSourceCoefficient (E i) gamma sign band alpha points word q.1 z *
        (D.baseIndex q).term.value z)
    exact value q
  · intro q
    exact cost q
  · intro q
    exact costLower q
  · intro q
    exact precision q
  · intro q
    exact prefactor q

end Hilbert16.ExponentialMonomial
