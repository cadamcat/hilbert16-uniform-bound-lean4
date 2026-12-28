import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The small arguments at the geometric point in lifted logarithms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Auxiliary identities for the lifted small arguments -/

/-- At a dependent node the flag scale is the exponential of its node logarithm. -/
private theorem liftedArgs_flagScales_dep (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    {u : Fin m} (hu : u ∉ Set.range F.freeNode) :
    flagScales E x u = Complex.exp (nodeScaleLog E u x) := by
  have hfix := congrFun (flagScaleVector_fixed_local (F := F)
    (E.background (complexOrdinaryPart x)) (complexFreePart x)) u
  have hdep := flagScaleStep_dependent_local (F := F) (E.background (complexOrdinaryPart x))
    (complexFreePart x) (flagScaleVector F (E.background (complexOrdinaryPart x))
      (complexFreePart x)) hu
  unfold nodeScaleLog flagScales
  exact hfix.symm.trans hdep

/-- Every node in the support of the leading row of a primary combination is a dependent node. -/
private theorem liftedArgs_primary_dep (P : PrimaryCombination D) {u : Fin m}
    (hu : F.coefficient (primaryLead P) u ≠ 0) : u ∉ Set.range F.freeNode :=
  P.polynomial_logs _ (Classical.choose_spec P.positive_leading).1.ne' u hu

/-- A block sum of exponentials of node logarithms is a common factor times flag scales. -/
private theorem liftedArgs_block_sum (c : Fin m → ℝ) (z : Fin m → ℂ) (P : ℂ)
    (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (hdep : ∀ u, c u ≠ 0 → u ∉ Set.range F.freeNode)
    (hz : ∀ u, c u ≠ 0 → z u = Complex.exp (P + nodeScaleLog E u x)) :
    (∑ u : Fin m, if c u ≠ 0 then ((c u : ℝ) : ℂ) * z u else 0) =
      Complex.exp P * ∑ u : Fin m, ((c u : ℝ) : ℂ) * flagScales E x u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : c u = 0
  · simp [hu]
  · rw [if_pos hu, hz u hu, liftedArgs_flagScales_dep E x (hdep u hu), Complex.exp_add]
    ring

/-- The difference of two block sums of exponentials of node logarithms. -/
private theorem liftedArgs_diff_sum (c₁ c₂ : Fin m → ℝ) (z : Fin m → ℂ) (P : ℂ)
    (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (hdep₁ : ∀ u, c₁ u ≠ 0 → u ∉ Set.range F.freeNode)
    (hdep₂ : ∀ u, c₂ u ≠ 0 → u ∉ Set.range F.freeNode)
    (hz : ∀ u, c₁ u - c₂ u ≠ 0 → z u = Complex.exp (P + nodeScaleLog E u x)) :
    (∑ u : Fin m, if c₁ u - c₂ u ≠ 0 then ((c₁ u - c₂ u : ℝ) : ℂ) * z u else 0) =
      Complex.exp P * (∑ u : Fin m, ((c₁ u : ℝ) : ℂ) * flagScales E x u) -
        Complex.exp P * (∑ u : Fin m, ((c₂ u : ℝ) : ℂ) * flagScales E x u) := by
  have key : ∀ u : Fin m, (if c₁ u - c₂ u ≠ 0 then ((c₁ u - c₂ u : ℝ) : ℂ) * z u else 0) =
      Complex.exp P * (((c₁ u : ℝ) : ℂ) * flagScales E x u) -
        Complex.exp P * (((c₂ u : ℝ) : ℂ) * flagScales E x u) := by
    intro u
    by_cases hu : c₁ u - c₂ u = 0
    · have hil : c₁ u = c₂ u := sub_eq_zero.mp hu
      rw [if_neg (fun h => h hu), hil]
      ring
    · have hdep : u ∉ Set.range F.freeNode := by
        by_cases h1 : c₁ u = 0
        · exact hdep₂ u (fun h2 => hu (by simp [h1, h2]))
        · exact hdep₁ u h1
      rw [if_pos hu, hz u hu, liftedArgs_flagScales_dep E x hdep, Complex.exp_add]
      push_cast
      ring
  simp only [key]
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]

/-- The outer unit power at the inverse degree combines with the prefactor of the outer clock. -/
private theorem liftedArgs_unit_neg (N : ℕ) (L θ : ℂ) :
    Complex.exp (-(1 / (N : ℂ)) * L) * unitPower (-1 / (N : ℝ)) θ =
      Complex.exp (-(L + Complex.log (1 + θ)) / (N : ℂ)) := by
  unfold unitPower
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Two unit powers and the exponential of a difference of node logarithms form one exponential. -/
private theorem liftedArgs_unit_pos (N : ℕ) (L₀ L₁ θQ θq : ℂ) :
    Complex.exp (1 / (N : ℂ) * (L₁ - L₀)) * unitPower (1 / (N : ℝ)) θq *
        unitPower (-1 / (N : ℝ)) θQ =
      Complex.exp ((L₁ + Complex.log (1 + θq) - (L₀ + Complex.log (1 + θQ))) / (N : ℂ)) := by
  unfold unitPower
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For a primary inner clock, at the geometric point of every input the five analytic small arguments are the lifted
charge arguments of the lifted logarithms of the two clocks (no condition on their imaginary parts).

Proof sketch: the proof of `additiveSmallArgs_geomPoint` (`Pending/PrefixLeadJets/SmallArgsPoint.lean`) without its last
step: `funext`, `fin_cases`, `rw [hc]` in `additiveSmallArgs` (`PrefixShiftsBase.lean:1520`); rewrite the slots by
`additiveGeom_argument_formulas` (`GeomArguments.lean`); the block sums become `exp (−(1/d) L) · Σ_u c_u Z_u`
(`flagScales_eq_exp_nodeScaleLog`, the rows reach only dependent nodes, `polynomial_logs`), and
`log A + B + Σ_u c_u Z_u` is `outerLeadLog` resp. `innerLeadLog` (`nodeScaleLog`). The units are
`unitPower α θ = exp (α log (1 + θ))` (`unitPower`), so `exp (±(1/d) L) · unitPower (±1/d) Θ = exp (±(1/d)(L + log (1 + Θ)))`
(`Complex.exp_add`), and every component is the corresponding one of `liftedChargeArguments` (`LiftedArgs.lean`) at
`innerLiftedLog`, `outerLiftedLog` (`ring` after `push_cast`). Source: `06-additive.tex:1211–1252,1316–1320`. -/
theorem additiveSmallArgs_geomPoint_lifted (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x) =
      liftedChargeArguments X.denominator (innerLiftedLog hmodel X G r0 x) (outerLiftedLog hmodel X G x) := by
  obtain ⟨hHQ, -, -, hb1, hprim⟩ := additiveGeom_argument_formulas hmodel X G x
  obtain ⟨hHq, -, hRho, -, hb3, hb4, hb5⟩ := hprim r0 hc
  have hy1 : ∀ t : Fin (5 + 6 * m), (additiveGeomPoint hmodel X G x).1 t =
      (additiveGeomPresentation hmodel X G).argument t x := fun t => rfl
  have hy2 : (additiveGeomPoint hmodel X G x).2 = complexOrdinaryPart x := rfl
  have s1 := liftedArgs_block_sum (F.coefficient (additiveOuterLeadNode hmodel G))
    (fun u => (additiveGeomPresentation hmodel X G).argument (slotBlock 1 u) x)
    (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) (additiveChartExtension G) x
    (fun _ hu => liftedArgs_primary_dep (G.primary (additiveOuterPrimaryIndex hmodel G)) hu) hb1
  have s3 := liftedArgs_block_sum (F.coefficient (primaryLead (G.primary r0)))
    (fun u => (additiveGeomPresentation hmodel X G).argument (slotBlock 3 u) x)
    (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) (additiveChartExtension G) x
    (fun _ hu => liftedArgs_primary_dep (G.primary r0) hu) hb3
  have s4 := liftedArgs_block_sum (F.coefficient (primaryLead (G.primary r0)))
    (fun u => (additiveGeomPresentation hmodel X G).argument (slotBlock 4 u) x)
    (-(1 / (X.denominator : ℂ)) * innerLeadLog G r0 x) (additiveChartExtension G) x
    (fun _ hu => liftedArgs_primary_dep (G.primary r0) hu) hb4
  have s5 := liftedArgs_diff_sum (F.coefficient (additiveOuterLeadNode hmodel G))
    (F.coefficient (primaryLead (G.primary r0)))
    (fun u => (additiveGeomPresentation hmodel X G).argument (slotBlock 5 u) x)
    (1 / (X.denominator : ℂ) * (innerLeadLog G r0 x - outerLeadLog hmodel G x))
    (additiveChartExtension G) x
    (fun _ hu => liftedArgs_primary_dep (G.primary (additiveOuterPrimaryIndex hmodel G)) hu)
    (fun _ hu => liftedArgs_primary_dep (G.primary r0) hu) hb5
  beta_reduce at s1 s3 s4 s5
  have hA := liftedArgs_unit_neg X.denominator (outerLeadLog hmodel G x)
    (additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))
  have hB := liftedArgs_unit_neg X.denominator (innerLeadLog G r0 x)
    (additiveThetaInner G (additiveGeomPoint hmodel X G x))
  have hC := liftedArgs_unit_pos X.denominator (outerLeadLog hmodel G x) (innerLeadLog G r0 x)
    (additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))
    (additiveThetaInner G (additiveGeomPoint hmodel X G x))
  unfold additiveSmallArgs
  simp only [hc]
  unfold liftedChargeArguments innerLiftedLog outerLiftedLog
  simp only [hy1, hy2]
  rw [hHQ, hRho, hHq, s1, s3, s4, s5]
  push_cast
  set Lo := outerLeadLog hmodel G x with hLo
  set Li := innerLeadLog G r0 x with hLi
  set θQ := additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) with hθQ
  set θq := additiveThetaInner G (additiveGeomPoint hmodel X G x) with hθq
  set Bi := (additiveChartExtension G).background (complexOrdinaryPart x)
    (additiveOuterLeadNode hmodel G) with hBi
  set Bl := (additiveChartExtension G).background (complexOrdinaryPart x)
    (primaryLead (G.primary r0)) with hBl
  set A0c := (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) with hA0c
  set A1c := (Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) with hA1c
  set Si := ∑ u : Fin m, ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) *
    flagScales (additiveChartExtension G) x u with hSi
  set Sl := ∑ u : Fin m, ((F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
    flagScales (additiveChartExtension G) x u with hSl
  set h := Complex.exp (-(1 / (X.denominator : ℂ)) * Lo) with hh
  set hq := Complex.exp (-(1 / (X.denominator : ℂ)) * Li) with hhq
  set ρ := Complex.exp (1 / (X.denominator : ℂ) * (Li - Lo)) with hρ
  set uQm := unitPower (-1 / (X.denominator : ℝ)) θQ with huQm
  set uqp := unitPower (1 / (X.denominator : ℝ)) θq with huqp
  set uqm := unitPower (-1 / (X.denominator : ℝ)) θq with huqm
  set lθQ := Complex.log (1 + θQ) with hlθQ
  set lθq := Complex.log (1 + θq) with hlθq
  have hOL : Lo = A0c + (Si + Bi) := rfl
  have hOLi : Li = A1c + (Sl + Bl) := rfl
  ext idx
  fin_cases idx
  · show ρ * uqp * uQm = Complex.exp ((Li + lθq - (Lo + lθQ)) / (X.denominator : ℂ))
    exact hC
  · show uqp * uQm * (ρ * (A0c - A1c + Bi - Bl + lθQ - lθq) + (ρ * Si - ρ * Sl)) =
      Complex.exp ((Li + lθq - (Lo + lθQ)) / (X.denominator : ℂ)) * (Lo + lθQ - (Li + lθq))
    linear_combination (Lo + lθQ - (Li + lθq)) * hC - (ρ * uqp * uQm) * hOL +
      (ρ * uqp * uQm) * hOLi
  · show uQm * (h * (A0c + Bi + lθQ) + h * Si) =
      Complex.exp (-(Lo + lθQ) / (X.denominator : ℂ)) * (Lo + lθQ)
    linear_combination (Lo + lθQ) * hA - (uQm * h) * hOL
  · show uQm * (h * (A1c + Bl + lθq) + h * Sl) =
      Complex.exp (-(Lo + lθQ) / (X.denominator : ℂ)) * (Li + lθq)
    linear_combination (Li + lθq) * hA - (uQm * h) * hOLi
  · show uqm * (hq * (A1c + Bl + lθq) + hq * Sl) =
      Complex.exp (-(Li + lθq) / (X.denominator : ℂ)) * (Li + lθq)
    linear_combination (Li + lθq) * hB - (uqm * hq) * hOLi

end Hilbert16.AdditiveA
