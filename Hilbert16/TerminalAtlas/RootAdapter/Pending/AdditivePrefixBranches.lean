import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The branches of the additive prefix value

Read the prefix value on each band as a sum of shifts, ordinary prefactors
and extractions of one named kernel. A bin that meets the point puts the
evaluation point of the band into the analytic room of its kernel.
Source: `06-additive.tex:1211–1434`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m)
  (α : Space j) (x : ComplexSpace (n + k))

section Ordinary

variable {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)

include hc

theorem additivePrefixValue_ordinary_early
    (band : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) j
                (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.2.1 δ) x *
              boundedPrefactorOrd hmodel X G (additiveCharge hmodel G α) π.2.1 δ (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_boundedFringeKernel hmodel X G word sign (additiveCharge hmodel G α) π
                  (logChoiceUnitCount δ) p) (fun _ => 0) j hj
                (α - restrictSpacePrefix j hj
                  (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.2.1 δ)) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [ite_eq_left band]
  rfl

theorem additivePrefixValue_ordinary_late
    (band : ¬ j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ π ∈ X.boundedPrefactors word sign (additiveCharge hmodel G α),
        ∑ δ : Fin π.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.1 δ) x *
            boundedPrefactorOrd hmodel X G (additiveCharge hmodel G α) π.1 δ (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveBoundedInner hmodel X G word sign (additiveCharge hmodel G α) π (logChoiceUnitCount δ)
                (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                  (α - restrictSpacePrefix j hj
                    (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.1 δ)) j + 1))
              (fun _ => 0) j hj
              (α - restrictSpacePrefix j hj
                (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.1 δ)) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [ite_eq_right band]
  rfl

end Ordinary

section Primary

variable {r : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r)

/-- The large terms of a prefix value with a given extraction. -/
def largeTerms (extraction : ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → Space m → ℂ) : ℂ :=
  ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
    ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
      flagShiftFrom (additiveChartExtension G) j
          (largePrefactorShift hmodel X G r (additiveCharge hmodel G α) π γ δ) x *
        largePrefactorOrd hmodel X G r (additiveCharge hmodel G α) π γ δ (complexOrdinaryPart x) *
        extraction π (logChoiceUnitCount γ) (logChoiceUnitCount δ)
          (largePrefactorShift hmodel X G r (additiveCharge hmodel G α) π γ δ)

/-- The truncation order of the finite formal terms at a shift. -/
def largeOrder (ν : Space m) : ℕ :=
  matchesBoundAux (additiveGeomPresentation hmodel X G) j hj (α - restrictSpacePrefix j hj ν) j + 1

include hc

theorem additivePrefixValue_primary_first
    (band : j ≤ min (primaryLead (G.primary r)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r))))) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        largeTerms hmodel X G word sign j α x (r := r) fun π e f ν =>
          paramExtract (additiveGeomPresentation hmodel X G)
            (additivePrefix_largeFringeKernel hmodel X G word sign (additiveCharge hmodel G α) π r e f p)
            (chartClock0Val G) j hj (α - restrictSpacePrefix j hj ν) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [ite_eq_left band]
  rfl

theorem additivePrefixValue_primary_double
    (first : ¬ j ≤ min (primaryLead (G.primary r)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r)))))
    (band : (primaryLead (G.primary r)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r x).re - p') : ℂ) *
          largeTerms hmodel X G word sign j α x (r := r) fun π e f ν =>
            paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_doubleFormalKernel hmodel X G word sign (additiveCharge hmodel G α) π r
                e f p p') (fun _ => 0) j hj (α - restrictSpacePrefix j hj ν) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [ite_eq_right first, ite_eq_left band]
  rfl

theorem additivePrefixValue_primary_infinite
    (first : ¬ j ≤ min (primaryLead (G.primary r)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r)))))
    (double : ¬ ((primaryLead (G.primary r)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))))
    (band : j ≤ (primaryLead (G.primary r)).val) :
    additivePrefixValue hmodel X G word sign j hj α x =
      largeTerms hmodel X G word sign j α x (r := r) fun π e f ν =>
        paramExtract (additiveGeomPresentation hmodel X G)
          (additiveInfiniteInner hmodel X G r word sign (additiveCharge hmodel G α) π e f
            (largeOrder hmodel X G j hj α ν))
          (chartClock0Val G) j hj (α - restrictSpacePrefix j hj ν) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [ite_eq_right first, ite_eq_right double, ite_eq_left band]
  rfl

theorem additivePrefixValue_primary_inner
    (first : ¬ j ≤ min (primaryLead (G.primary r)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r)))))
    (double : ¬ ((primaryLead (G.primary r)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))))
    (infinite : ¬ j ≤ (primaryLead (G.primary r)).val)
    (band : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r)))) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r x).re - p) : ℂ) *
        largeTerms hmodel X G word sign j α x (r := r) fun π e f ν =>
          paramExtract (additiveGeomPresentation hmodel X G)
            (additivePrefix_innerFormalKernel hmodel X G word sign (additiveCharge hmodel G α) π r e f
              (largeOrder hmodel X G j hj α ν) p)
            (fun _ => 0) j hj (α - restrictSpacePrefix j hj ν) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [ite_eq_right first, ite_eq_right double, ite_eq_right infinite, ite_eq_left band]
  rfl

theorem additivePrefixValue_primary_last
    (first : ¬ j ≤ min (primaryLead (G.primary r)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r)))))
    (double : ¬ ((primaryLead (G.primary r)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))))
    (infinite : ¬ j ≤ (primaryLead (G.primary r)).val)
    (band : ¬ j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r)))) :
    additivePrefixValue hmodel X G word sign j hj α x =
      largeTerms hmodel X G word sign j α x (r := r) fun π e f ν =>
        paramExtract (additiveGeomPresentation hmodel X G)
          (additiveFormalInner hmodel X G r word sign (additiveCharge hmodel G α) π e f
            (largeOrder hmodel X G j hj α ν))
          (fun _ => 0) j hj (α - restrictSpacePrefix j hj ν) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [ite_eq_right first, ite_eq_right double, ite_eq_right infinite, ite_eq_right band]
  rfl

end Primary

#print axioms additivePrefixValue_ordinary_early
#print axioms additivePrefixValue_primary_last
end Hilbert16.AdditiveA
