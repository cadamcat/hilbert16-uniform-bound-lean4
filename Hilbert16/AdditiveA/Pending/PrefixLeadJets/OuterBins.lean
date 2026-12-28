import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# Outer anchor bins of the prefix values on the first weighted bands

On the bands `j ≤ σ(i)` of an ordinary inner clock, and `j ≤ min (l, r)` of a primary inner clock
(`i` the outer leading node, `l` the inner leading node, `r = σ(f_i − f_l)`), the prefix value
`additivePrefixValue` is a bin series in the outer anchor: `∑ᶠ p, ψ(16 Re log (A₀ Z_i) − p) · c_p`.
`additiveOuterBinTerm` is the coefficient `c_p` of one bin.
Source: `06-additive.tex:1279–1312`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The coefficient of the outer anchor bin `p` of the prefix value at band `j` and prefix `α`
on the first weighted bands: the frozen-anchor fringe polynomial of the charge of `α`, with its
prefactor shifts and the parameterized extraction at band `j`.
Source: `06-additive.tex:1279–1312`. -/
def additiveOuterBinTerm (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ) : ComplexSpace (n + k) → ℂ := by
  classical
  let E := additiveChartExtension G
  let P := additiveGeomPresentation hmodel X G
  let n' := additiveCharge hmodel G α
  exact match G.clockExpression 0 with
  | .ordinary _ => fun x =>
      ∑ π ∈ X.prefactors word sign n',
        ∑ δ : Fin π.2.2.2 → Option (Fin m),
          let νp := boundedPrefactorShift hmodel X G n' π.2.1 δ
          let α' := α - restrictSpacePrefix j hj νp
          flagShiftFrom E j νp x *
            boundedPrefactorOrd hmodel X G n' π.2.1 δ (complexOrdinaryPart x) *
            paramExtract P
              (fun y => boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ)
                  (y.1, y.2.2) *
                ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                  X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G y.2.2)
                    (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                    invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
              (fun _ => 0) j hj α' x
  | .primary r0 => fun x =>
      ∑ π ∈ X.prefactors word sign n',
        ∑ γ : Fin π.2.2.1 → Option (Fin m),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            let νp := largePrefactorShift hmodel X G r0 n' π γ δ
            let α' := α - restrictSpacePrefix j hj νp
            flagShiftFrom E j νp x *
              largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
              paramExtract P
                (fun y => largePrefactorUnit hmodel X G r0 π
                    (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                  ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                    X.fringe word sign n' π jQ (binAnchor p) y.2.1
                      (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                      invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
                (chartClock0Val G) j hj α' x

/-- On the first weighted bands the prefix value is the bin series of the outer anchor.
Source: `06-additive.tex:1279–1312`. -/
theorem additivePrefixValue_eq_outerBins (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hpr : ∀ r0, G.clockExpression 0 = .primary r0 →
      j ≤ min (primaryLead (G.primary r0)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))))) (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        additiveOuterBinTerm hmodel X G word sign j hj α p x := by
  unfold additivePrefixValue additiveOuterBinTerm
  cases hc : G.clockExpression 0 with
  | ordinary v => simp only [hs, ite_true]
  | primary r0 => simp only [hpr r0 hc, ite_true]

/-- The band right after the outer leading node lies in the first weighted bands.
Source: `06-additive.tex:1279–1312` (retirement order). -/
theorem lead_succ_le_outerBins (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D) :
    (additiveOuterLeadNode hmodel G).val + 1 ≤
        flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ∧
      ∀ r0, G.clockExpression 0 = .primary r0 →
        (additiveOuterLeadNode hmodel G).val + 1 ≤ min (primaryLead (G.primary r0)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0)))) := by
  have hs := (outerLead_coeff_pos_local hmodel G).2
  refine ⟨hs, fun r0 hc => ?_⟩
  obtain ⟨hil, -, -, hsr, -⟩ := inner_retirement_order_local hmodel G hc
  have hil' : (additiveOuterLeadNode hmodel G).val < (primaryLead (G.primary r0)).val := hil
  exact le_min hil' (by omega)

/-- The point of the geometric presentation at a complex independent input: all small arguments at
their actual values, and the ordinary part. Source: `06-additive.tex:1211–1252`. -/
def additiveGeomPoint (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    (Fin (5 + 6 * m) → ℂ) × ComplexSpace n :=
  (fun t => (additiveGeomPresentation hmodel X G).argument t x, complexOrdinaryPart x)

end Hilbert16.AdditiveA
