import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FrozenInnerDifference
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.ParamExtractLinear
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.ParamExtractSub
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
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
/-! # Differences of neighbouring inner formal extractions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Neighbouring frozen inner formal extractions (after the outer clock retires) differ on the moving
analytic balls by an amount exponentially small in the inner clock (`frozenInnerFormalSum_sub_le`,
`paramExtract_sub`, `paramExtract_localBall_bound_linear`). Source: `06-additive.tex:1436–1460`. -/
theorem additivePrefix_innerFormalExtract_sub_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hret : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (uExp vExp B : ℕ) :
    ∃ ρ c K C cd : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 0 ≤ K ∧ 0 ≤ C ∧ 0 < cd ∧
      ∀ x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        1 ≤ (innerLeadLog G r₀ x₀).re →
        ∀ p ∈ Finset.Icc (⌊16 * (innerLeadLog G r₀ x₀).re⌋ - 1)
            (⌊16 * (innerLeadLog G r₀ x₀).re⌋ + 2),
          ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
                (fun _ => 0) j hj α x -
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B
                  ⌊16 * (innerLeadLog G r₀ x₀).re⌋) (fun _ => 0) j hj α x‖ ≤
              K * Real.exp (C * t) * Real.exp (-(cd * Real.exp (innerLeadLog G r₀ x₀).re)) := by
  classical
  let P := additiveGeomPresentation hmodel X G
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Kd, cd₀, hKd, hcd₀, hFD⟩ := frozenInnerFormalSum_sub_le X word sign n' π hπ
  let Gf := (X.formal_bound word sign n' π).choose
  have hGf : 0 < Gf := (X.formal_bound word sign n' π).choose_spec.1
  let Fsum : ℝ := ∑ r ∈ Finset.range B, Gf ^ (r + 1) * (r.factorial : ℝ) * (8 / 7 : ℝ) ^ r
  have hFsum : 0 ≤ Fsum := Finset.sum_nonneg fun r _ => by positivity
  have hwide : ∀ y ∈ additiveGeomMidRoom hmodel X G,
      y ∈ additiveGeomWideRoom hmodel X G := by
    intro y hy
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy.1,
      lt_of_le_of_lt hy.2.1 (by norm_num), lt_of_le_of_lt hy.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hy.2.2.2 (by nlinarith [X.radius_positive])
  have hkernel_an (p : ℤ)
      (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
      (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
      AnalyticAt ℂ
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) y := by
    unfold additivePrefix_innerFormalKernel
    refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
      (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
    exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
      ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
      ((analyticAt_invClockInner hmodel X G hy).pow q))
  obtain ⟨ρ, ε, Y, c, hρ, hε, hY, hc', hanchor⟩ :=
    additiveGeom_innerAnchorPolydisc hmodel X G r₀ hc j hret hjs
  obtain ⟨Kl, Cl, hKl, hCl, hlin⟩ :=
    paramExtract_localBall_bound_linear P j hj α ρ ε Y c hρ hε hY hc'
  refine ⟨ρ, c, Kl * (M * (Kd * Fsum)), Cl, cd₀ * Real.exp (-(1 / 8)), hρ, hc',
    mul_nonneg hKl (mul_nonneg hM (mul_nonneg hKd hFsum)), hCl, mul_pos hcd₀ (Real.exp_pos _), ?_⟩
  intro x₀ hx₀ hord t ht hscales hre hL1 p hp x hx
  have hlocal := hanchor t ht x₀ hx₀ hord hscales hre
  set p₀ : ℤ := ⌊16 * (innerLeadLog G r₀ x₀).re⌋ with hp₀def
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by simp only [Finset.mem_Icc]; omega
  have hpI := Finset.mem_Icc.mp hp
  have hp₀low : 16 * (innerLeadLog G r₀ x₀).re - 1 < (p₀ : ℝ) := by
    have := Int.lt_floor_add_one (16 * (innerLeadLog G r₀ x₀).re)
    rw [← hp₀def] at this
    linarith
  have hanchor_low : ∀ p' : ℤ, p₀ - 1 ≤ p' →
      Real.exp ((innerLeadLog G r₀ x₀).re - 1 / 8) ≤ binAnchor p' := by
    intro p' hp'
    have hp'r : ((p₀ : ℝ) - 1) ≤ (p' : ℝ) := by exact_mod_cast hp'
    unfold binAnchor
    apply Real.exp_le_exp.mpr
    linarith
  set Mf : ℝ := M * (Kd * Fsum) * Real.exp (-(cd₀ * Real.exp ((innerLeadLog G r₀ x₀).re - 1 / 8)))
    with hMf
  have hMf0 : 0 ≤ Mf := mul_nonneg (mul_nonneg hM (mul_nonneg hKd hFsum)) (Real.exp_pos _).le
  have hdiff : ∀ x' ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
      ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early j u → v u = 0) →
        ‖v‖ ≤ ε * Real.exp (-(c * t)) →
        AnalyticAt ℂ (fun y =>
            additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p y -
            additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p₀ y)
          ((P.pointAt j x').1 + v, ((fun _ => (0 : ℂ)) x', complexOrdinaryPart x')) ∧
        ‖additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p
              ((P.pointAt j x').1 + v, ((fun _ => (0 : ℂ)) x', complexOrdinaryPart x')) -
            additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p₀
              ((P.pointAt j x').1 + v, ((fun _ => (0 : ℂ)) x', complexOrdinaryPart x'))‖ ≤
          Mf * Real.exp (c * t) := by
    intro x' hx' v hearly hv
    obtain ⟨hmid, hQ, hq⟩ := (hlocal x' hx').2.2.2.2 p hp v hv hearly
    obtain ⟨_, _, hq₀⟩ := (hlocal x' hx').2.2.2.2 p₀ hp₀ v hv hearly
    let y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) :=
      ((P.pointAt j x').1 + v, (0, complexOrdinaryPart x'))
    have hy := hwide _ hmid
    refine ⟨(hkernel_an p y hy).sub (hkernel_an p₀ y hy), ?_⟩
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hζ : ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ ≤ X.radius :=
      (show ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ < X.radius by
        simpa only [Metric.mem_ball, dist_zero_right] using hy.2.2.2).le
    set ζ := additiveSmallArgs hmodel X G (y.1, y.2.2)
    set w := chartBoundedOrd G y.2.2
    set zQ := invClockQ hmodel X G (y.1, y.2.2)
    set zq := invClockInner X G (y.1, y.2.2)
    have hsub : additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p y -
        additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p₀ y =
        largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2) *
          ((∑ r ∈ Finset.range B, ∑ s ∈ Finset.range (binOrderInner X word sign n' p),
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s) -
            ∑ r ∈ Finset.range B, ∑ s ∈ Finset.range (binOrderInner X word sign n' p₀),
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s) := by
      simp only [additivePrefix_innerFormalKernel]
      ring
    have hGsum : (∑ r ∈ Finset.range B, Gf ^ (r + 1) * (r.factorial : ℝ) * ‖zQ‖ ^ r) ≤ Fsum :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQ r)
        (by positivity)
    have hFDy : ‖(∑ r ∈ Finset.range B, ∑ s ∈ Finset.range (binOrderInner X word sign n' p),
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s) -
            ∑ r ∈ Finset.range B, ∑ s ∈ Finset.range (binOrderInner X word sign n' p₀),
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s‖ ≤
          Kd * Fsum * Real.exp (-(cd₀ * Real.exp ((innerLeadLog G r₀ x₀).re - 1 / 8))) := by
      rcases le_total p p₀ with hle | hle
      · refine (hFD B p p₀ hle ζ w zQ zq hζ htarget.1.2 hq₀).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hGsum hKd)
          (Real.exp_le_exp.mpr (by nlinarith [hanchor_low p hpI.1])) (Real.exp_pos _).le
          (mul_nonneg hKd hFsum)
      · rw [norm_sub_rev]
        refine (hFD B p₀ p hle ζ w zQ zq hζ htarget.1.2 hq).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hGsum hKd)
          (Real.exp_le_exp.mpr (by nlinarith [hanchor_low p₀ (by omega)])) (Real.exp_pos _).le
          (mul_nonneg hKd hFsum)
    change ‖additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p y -
        additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p₀ y‖ ≤ _
    rw [hsub, norm_mul]
    calc _ ≤ M * (Kd * Fsum * Real.exp (-(cd₀ * Real.exp ((innerLeadLog G r₀ x₀).re - 1 / 8)))) :=
          mul_le_mul (hU _ hmid) hFDy (norm_nonneg _) hM
      _ = Mf := by rw [hMf]; ring
      _ ≤ Mf * Real.exp (c * t) := le_mul_of_one_le_right hMf0 (Real.one_le_exp (mul_nonneg hc' ht))
  have han_at : ∀ p' ∈ Finset.Icc (p₀ - 1) (p₀ + 2), ∀ x' ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
      AnalyticAt ℂ (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p')
        ((P.pointAt j x').1, ((fun _ => (0 : ℂ)) x', complexOrdinaryPart x')) := by
    intro p' hp' x' hx'
    obtain ⟨hmid, _, _⟩ := (hlocal x' hx').2.2.2.2 p' hp' 0 (by rw [norm_zero]; positivity)
      (fun _ _ => rfl)
    simpa using hkernel_an p' ((P.pointAt j x').1 + 0, (0, complexOrdinaryPart x')) (hwide _ hmid)
  rw [paramExtract_sub P _ _ (fun _ => 0) j hj α x (han_at p hp x hx) (han_at p₀ hp₀ x hx)]
  have hbound := hlin Mf hMf0 (fun y =>
      additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p y -
      additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p₀ y)
    (fun _ => 0) t x₀ ht
    (fun x' hx' => by
      have hordx : complexOrdinaryPart x' ∈ additiveGeomOrdDomain X G :=
        Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x' hx').1
      exact ⟨hordx, analyticAt_const⟩)
    hdiff (fun x' hx' u => (hlocal x' hx').2.1 u) x hx
  refine hbound.trans (le_of_eq ?_)
  rw [hMf]
  have : cd₀ * Real.exp ((innerLeadLog G r₀ x₀).re - 1 / 8) =
      cd₀ * Real.exp (-(1 / 8)) * Real.exp (innerLeadLog G r₀ x₀).re := by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [this]
  ring

end Hilbert16.AdditiveA
