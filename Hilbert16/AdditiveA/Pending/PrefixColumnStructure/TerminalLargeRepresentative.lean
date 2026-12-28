import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OrdinaryRepresentatives
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
/-! # Common-room representatives of large terminal coefficient germs -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- On the real ball of the additive chart, the bounded ordinary chart agrees
with the complexification of the flag map's bounded arguments. -/
private theorem chartBoundedOrd_agrees (G : PrimitiveFlagMap model D)
    {t : Space n} (ht : t ∈ Metric.ball b (additiveChartExtension G).radius) :
    chartBoundedOrd G (complexify t) = complexify (G.boundedArguments t) := by
  funext j
  simp only [chartBoundedOrd, AdditiveChartData.boundedOrd, complexify]
  exact ((additiveChartData G).bounded j).real_agreement t ht

/-- A formal coefficient, read on `chartBoundedOrd`, is holomorphic on the
geometric ordinary domain: that domain sits in the ordinary target, hence in
the box where `chartBoundedOrd` lands in `X.room` and is holomorphic. -/
private theorem formal_chartBoundedOrd_analytic (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    (n' jQ jq : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (κ : Fin 5 → ℕ) :
    AnalyticOnNhd ℂ
      (fun w => X.formal word sign n' π jQ jq κ (chartBoundedOrd G w))
      (additiveGeomOrdDomain X G) := by
  intro w hw
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  rw [additiveOrdTarget] at htarget
  dsimp only at htarget
  rw [Set.mem_sep_iff] at htarget
  have hbox := htarget.1
  rw [additiveBoxRoom, Set.mem_sep_iff] at hbox
  have hroom : chartBoundedOrd G w ∈ X.room := by
    simpa [chartBoundedOrd] using hbox.2
  have hdom : ∀ idx : Fin a, w ∈ ((additiveChartData G).bounded idx).domain := by
    intro idx
    have hord := hbox.1
    rw [AdditiveChartData.ordinaryDomain, Set.mem_inter_iff] at hord
    exact Set.mem_iInter.mp hord.2 idx
  exact (X.formal_analytic word sign n' π jQ jq κ _ hroom).comp
    (analyticAt_chartBoundedOrd G hdom)

/-- When the prefactor and divisibility guards hold, the large terminal
coefficient is the corresponding formal coefficient of the complexified argument. -/
private theorem terminal_large_of_guard (X : AdditiveChargeData K model)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (κ : Fin 7 → ℕ) (y : Space a)
    (hcond : π ∈ X.prefactors word sign n' ∧ X.denominator ∣ κ 1 ∧
      X.denominator ∣ κ 2) :
    X.terminal.large word sign n' π κ y =
      X.formal word sign n' π (κ 1 / X.denominator) (κ 2 / X.denominator)
        ![κ 0, κ 3, κ 4, κ 5, κ 6] (complexify y) := by
  unfold AdditiveChargeData.terminal
  dsimp only
  simp only [ite_eq_left hcond]

/-- When a prefactor or divisibility guard fails, the large terminal coefficient is zero. -/
private theorem terminal_large_of_not_guard (X : AdditiveChargeData K model)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (κ : Fin 7 → ℕ) (y : Space a)
    (hcond : ¬ (π ∈ X.prefactors word sign n' ∧ X.denominator ∣ κ 1 ∧
      X.denominator ∣ κ 2)) :
    X.terminal.large word sign n' π κ y = 0 := by
  unfold AdditiveChargeData.terminal
  dsimp only
  simp only [ite_eq_right hcond]

/-- Expand `largeGerm` and `AdditiveChargeData.terminal`. If the prefactor
or divisibility guards fail, use the zero function. Otherwise compose the
specified `X.formal` coefficient with `chartBoundedOrd G`. Ordinary target
inclusion puts this composition in `X.room`, so `formal_analytic` and
`analyticAt_chartBoundedOrd` prove analyticity. The real agreement of each
bounded ordinary extension gives the germ equality on the real ball of
radius `(additiveChartExtension G).radius`. Unfold `ordinaryGermAt` using
`additiveCharge_large_analytic` at `D.ordinary_contains`.
Source: `06-additive.tex:1173–1252,1713–1748`. -/
theorem terminalLargeGerm_representedOn (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    (p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ)) :
    OrdinaryRepresentedOn (additiveGeomOrdDomain X G)
      (X.terminal.largeGerm G word sign p) := by
  classical
  let g : Space n → ℂ := fun t =>
    X.terminal.large word sign p.1 p.2.1 p.2.2 (G.boundedArguments t)
  have hg : AnalyticAt ℝ g b :=
    additiveCharge_large_analytic X G word sign p.1 p.2.1 p.2.2 D.ordinary_contains
  have hlg : X.terminal.largeGerm G word sign p = ComplexOrdinaryGerm.ofFun g hg := by
    unfold AdditiveATerminalData.largeGerm
    change ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g hg
    rw [ordinaryGermAt]
    exact dite_eq_left hg
  by_cases hcond : p.2.1 ∈ X.prefactors word sign p.1 ∧
      X.denominator ∣ p.2.2 1 ∧ X.denominator ∣ p.2.2 2
  · let coeff := X.formal word sign p.1 p.2.1
        (p.2.2 1 / X.denominator) (p.2.2 2 / X.denominator)
        ![p.2.2 0, p.2.2 3, p.2.2 4, p.2.2 5, p.2.2 6]
    refine ⟨fun w => coeff (chartBoundedOrd G w), ?_, ?_⟩
    · simpa [coeff] using formal_chartBoundedOrd_analytic X G word sign p.1
        (p.2.2 1 / X.denominator) (p.2.2 2 / X.denominator) p.2.1
        ![p.2.2 0, p.2.2 3, p.2.2 4, p.2.2 5, p.2.2 6]
    · rw [hlg]
      change ((fun t : Space n => coeff (chartBoundedOrd G (complexify t))) :
          Germ (𝓝 b) ℂ) = (g : Germ (𝓝 b) ℂ)
      refine Germ.coe_eq.mpr ?_
      refine Filter.eventuallyEq_of_mem
        (Metric.ball_mem_nhds b (additiveChartExtension G).radius_positive) ?_
      intro t ht
      change coeff (chartBoundedOrd G (complexify t)) = g t
      rw [chartBoundedOrd_agrees G ht]
      simpa [g, coeff] using
        (terminal_large_of_guard X word sign p.1 p.2.1 p.2.2
          (G.boundedArguments t) hcond).symm
  · refine ⟨fun _ => 0, analyticOnNhd_const, ?_⟩
    rw [hlg]
    change ((fun _ : Space n => (0 : ℂ)) : Germ (𝓝 b) ℂ) = (g : Germ (𝓝 b) ℂ)
    refine Germ.coe_eq.mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro t
    change (0 : ℂ) = g t
    simpa [g] using
      (terminal_large_of_not_guard X word sign p.1 p.2.1 p.2.2
        (G.boundedArguments t) hcond).symm

end Hilbert16.AdditiveA
