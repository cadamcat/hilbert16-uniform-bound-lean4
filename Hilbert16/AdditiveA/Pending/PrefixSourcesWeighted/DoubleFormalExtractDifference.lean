import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FrozenDoubleOuterDifference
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
/-! # Differences of neighbouring double formal extractions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Neighbouring frozen double formal extractions differ on the moving analytic balls by amounts
exponentially small in the outer clock (outer bins) and in the inner clock (inner bins)
(`frozenDoubleFormalSum_sub_outer_le`, `frozenInnerFormalSum_sub_le`, `paramExtract_sub`,
`paramExtract_localBall_bound_linear`). Source: `06-additive.tex:1436–1460`. -/
theorem additivePrefix_doubleFormalExtract_sub_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjsQ : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hjsq : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (hcap : (X.formal_bound word sign n' π).choose * propOuter X G word sign n' ≤ 1 / 8)
    (uExp vExp : ℕ) :
    ∃ ρ c K C cd : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 0 ≤ K ∧ 0 ≤ C ∧ 0 < cd ∧
      ∀ x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        1 ≤ (outerLeadLog hmodel G x₀).re → 1 ≤ (innerLeadLog G r₀ x₀).re →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
          ∀ p' ∈ Finset.Icc (⌊16 * (innerLeadLog G r₀ x₀).re⌋ - 1)
              (⌊16 * (innerLeadLog G r₀ x₀).re⌋ + 2),
            ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
              ‖paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p')
                (fun _ => 0) j hj α x -
                paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp ⌊16 * (outerLeadLog hmodel G x₀).re⌋ p')
                (fun _ => 0) j hj α x‖ ≤
                K * Real.exp (C * t) * Real.exp (-(cd * Real.exp (outerLeadLog hmodel G x₀).re)) ∧
              ‖paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p')
                (fun _ => 0) j hj α x -
                paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p ⌊16 * (innerLeadLog G r₀ x₀).re⌋)
                (fun _ => 0) j hj α x‖ ≤
                K * Real.exp (C * t) * Real.exp (-(cd * Real.exp (innerLeadLog G r₀ x₀).re)) := by
  classical
  let P := additiveGeomPresentation hmodel X G
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Kd₁, cd₁, hKd₁, hcd₁, hFD₁⟩ := frozenDoubleFormalSum_sub_outer_le X G word sign n' π hπ hcap
  obtain ⟨Kd₂, cd₂, hKd₂, hcd₂, hFD₂⟩ := frozenInnerFormalSum_sub_le X word sign n' π hπ
  set Gf := (X.formal_bound word sign n' π).choose with hGfdef
  have hGf : 0 < Gf := (X.formal_bound word sign n' π).choose_spec.1
  have hwide : ∀ y ∈ additiveGeomMidRoom hmodel X G,
      y ∈ additiveGeomWideRoom hmodel X G := by
    intro y hy
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy.1,
      lt_of_le_of_lt hy.2.1 (by norm_num), lt_of_le_of_lt hy.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hy.2.2.2 (by nlinarith [X.radius_positive])
  have hkernel_an (p p' : ℤ)
      (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
      (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
      AnalyticAt ℂ
        (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p') y := by
    unfold additivePrefix_doubleFormalKernel
    refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
      (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
    exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
      ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
      ((analyticAt_invClockInner hmodel X G hy).pow q))
  -- the outer Gevrey factor of an optimal outer order
  have hGsum : ∀ (p : ℤ) (zQ : ℂ), ‖zQ‖ ≤ 4 / binAnchor p →
      (∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
        Gf ^ (r + 1) * (r.factorial : ℝ) * ‖zQ‖ ^ r) ≤ 2 * Gf := by
    intro p zQ hzQ
    have hA : 0 < binAnchor p := binAnchor_pos p
    have hJ_le : (binOrderOuter X G word sign n' p : ℝ) ≤
        (3 / 4) * propOuter X G word sign n' * binAnchor p := by
      unfold binOrderOuter
      exact Nat.floor_le
        (mul_nonneg (mul_nonneg (by norm_num) (propOuter_pos X G word sign n').le) hA.le)
    have hAz : binAnchor p * ‖zQ‖ ≤ 4 := by
      calc binAnchor p * ‖zQ‖ ≤ binAnchor p * (4 / binAnchor p) :=
            mul_le_mul_of_nonneg_left hzQ hA.le
        _ = 4 := by field_simp [hA.ne']
    have hsmall : Gf * (binOrderOuter X G word sign n' p : ℝ) * ‖((‖zQ‖ : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      calc Gf * (binOrderOuter X G word sign n' p : ℝ) * ‖zQ‖
          ≤ Gf * ((3 / 4) * propOuter X G word sign n' * binAnchor p) * ‖zQ‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le hGf.le) (norm_nonneg zQ)
        _ = (3 / 4) * (Gf * propOuter X G word sign n') * (binAnchor p * ‖zQ‖) := by ring
        _ ≤ (3 / 4) * (1 / 8) * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcap (by norm_num)) hAz
              (mul_nonneg hA.le (norm_nonneg _)) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    have h := norm_optimalGevreySum_le hGf.le ((‖zQ‖ : ℝ) : ℂ) hsmall
      (fun r => ((Gf ^ (r + 1) * (r.factorial : ℝ) : ℝ) : ℂ))
      (fun r _ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    have heq : (∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
        ((Gf ^ (r + 1) * (r.factorial : ℝ) : ℝ) : ℂ) * ((‖zQ‖ : ℝ) : ℂ) ^ r) =
        (((∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
          Gf ^ (r + 1) * (r.factorial : ℝ) * ‖zQ‖ ^ r : ℝ)) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun r _ => by positivity)] at h
    exact h
  obtain ⟨ρ, ε, Y, c, hρ, hε, hY, hc', hanchor⟩ :=
    additiveGeom_doubleAnchorPolydisc hmodel X G r₀ hc j hjsQ hjsq
  obtain ⟨Kl, Cl, hKl, hCl, hlin⟩ :=
    paramExtract_localBall_bound_linear P j hj α ρ ε Y c hρ hε hY hc'
  set Kc : ℝ := max Kd₁ (Kd₂ * (2 * Gf)) with hKc
  have hKc0 : 0 ≤ Kc := le_trans hKd₁ (le_max_left _ _)
  set cd₀ : ℝ := min cd₁ cd₂ with hcd₀
  have hcd₀pos : 0 < cd₀ := lt_min hcd₁ hcd₂
  refine ⟨ρ, c, Kl * (M * Kc), Cl, cd₀ * Real.exp (-(1 / 8)), hρ, hc',
    mul_nonneg hKl (mul_nonneg hM hKc0), hCl, mul_pos hcd₀pos (Real.exp_pos _), ?_⟩
  intro x₀ hx₀ hord t ht hscales hre hLQ1 hLq1 p hp p' hp' x hx
  have hlocal := hanchor t ht x₀ hx₀ hord hscales hre
  set pQ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋ with hpQdef
  set pq : ℤ := ⌊16 * (innerLeadLog G r₀ x₀).re⌋ with hpqdef
  have hpQ : pQ ∈ Finset.Icc (pQ - 1) (pQ + 2) := by simp only [Finset.mem_Icc]; omega
  have hpq : pq ∈ Finset.Icc (pq - 1) (pq + 2) := by simp only [Finset.mem_Icc]; omega
  have hpI := Finset.mem_Icc.mp hp
  have hp'I := Finset.mem_Icc.mp hp'
  have hlow : ∀ (L : ℝ) (p₀ p'' : ℤ), p₀ = ⌊16 * L⌋ → p₀ - 1 ≤ p'' →
      Real.exp (L - 1 / 8) ≤ binAnchor p'' := by
    intro L p₀ p'' hp₀ hp''
    have h1 := Int.lt_floor_add_one (16 * L)
    rw [← hp₀] at h1
    have hp''r : ((p₀ : ℝ) - 1) ≤ (p'' : ℝ) := by exact_mod_cast hp''
    unfold binAnchor
    apply Real.exp_le_exp.mpr
    linarith
  -- bounds of the two kinds of differences of the kernels on the polydiscs
  set MfQ : ℝ := M * Kc * Real.exp (-(cd₀ * Real.exp ((outerLeadLog hmodel G x₀).re - 1 / 8)))
  set Mfq : ℝ := M * Kc * Real.exp (-(cd₀ * Real.exp ((innerLeadLog G r₀ x₀).re - 1 / 8)))
  have hMfQ : 0 ≤ MfQ := mul_nonneg (mul_nonneg hM hKc0) (Real.exp_pos _).le
  have hMfq : 0 ≤ Mfq := mul_nonneg (mul_nonneg hM hKc0) (Real.exp_pos _).le
  have hexp_mono : ∀ (L : ℝ) (a' : ℝ), Real.exp (L - 1 / 8) ≤ a' →
      Real.exp (-(min cd₁ cd₂ * Real.exp (L - 1 / 8))) ≥ 0 := fun _ _ _ => (Real.exp_pos _).le
  have hgen : ∀ (q₁ q₁' q₂ q₂' : ℤ) (q₁I : q₁ ∈ Finset.Icc (pQ - 1) (pQ + 2))
      (q₁'I : q₁' ∈ Finset.Icc (pQ - 1) (pQ + 2)) (q₂I : q₂ ∈ Finset.Icc (pq - 1) (pq + 2))
      (q₂'I : q₂' ∈ Finset.Icc (pq - 1) (pq + 2)) (Mf : ℝ), 0 ≤ Mf →
      (∀ x' ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
        ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early j u → v u = 0) →
          ‖v‖ ≤ ε * Real.exp (-(c * t)) →
          ‖additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp q₁ q₂
                ((P.pointAt j x').1 + v, ((fun _ => (0 : ℂ)) x', complexOrdinaryPart x')) -
              additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp q₁' q₂'
                ((P.pointAt j x').1 + v, ((fun _ => (0 : ℂ)) x', complexOrdinaryPart x'))‖ ≤ Mf) →
      ‖paramExtract P (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp q₁ q₂)
            (fun _ => 0) j hj α x -
          paramExtract P (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp
            q₁' q₂') (fun _ => 0) j hj α x‖ ≤ Kl * Mf * Real.exp (Cl * t) := by
    intro q₁ q₁' q₂ q₂' q₁I q₁'I q₂I q₂'I Mf hMf hbd
    have han_at : ∀ (a₁ a₂ : ℤ), a₁ ∈ Finset.Icc (pQ - 1) (pQ + 2) →
        a₂ ∈ Finset.Icc (pq - 1) (pq + 2) → ∀ x' ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
        ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early j u → v u = 0) → ‖v‖ ≤ ε * Real.exp (-(c * t)) →
        AnalyticAt ℂ (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp a₁ a₂)
          ((P.pointAt j x').1 + v, ((fun _ => (0 : ℂ)) x', complexOrdinaryPart x')) := by
      intro a₁ a₂ ha₁ ha₂ x' hx' v hearly hv
      obtain ⟨hmid, _, _⟩ := (hlocal x' hx').2.2.2.2 a₁ ha₁ a₂ ha₂ v hv hearly
      exact hkernel_an a₁ a₂ _ (hwide _ hmid)
    have h0 : ∀ x' ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
        (∀ u, ¬ P.Early j u → (0 : Fin P.count → ℂ) u = 0) ∧
          ‖(0 : Fin P.count → ℂ)‖ ≤ ε * Real.exp (-(c * t)) :=
      fun _ _ => ⟨fun _ _ => rfl, by rw [norm_zero]; positivity⟩
    have ha1 := han_at q₁ q₂ q₁I q₂I x hx 0 (h0 x hx).1 (h0 x hx).2
    have ha2 := han_at q₁' q₂' q₁'I q₂'I x hx 0 (h0 x hx).1 (h0 x hx).2
    simp only [add_zero] at ha1 ha2
    rw [paramExtract_sub P _ _ (fun _ => 0) j hj α x ha1 ha2]
    refine hlin Mf hMf _ (fun _ => 0) t x₀ ht
      (fun x' hx' => by
        have hordx : complexOrdinaryPart x' ∈ additiveGeomOrdDomain X G :=
          Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x' hx').1
        exact ⟨hordx, analyticAt_const⟩)
      (fun x' hx' v hearly hv => ⟨(han_at q₁ q₂ q₁I q₂I x' hx' v hearly hv).sub
          (han_at q₁' q₂' q₁'I q₂'I x' hx' v hearly hv),
        (hbd x' hx' v hearly hv).trans (le_mul_of_one_le_right hMf
          (Real.one_le_exp (mul_nonneg hc' ht)))⟩)
      (fun x' hx' u => (hlocal x' hx').2.1 u) x hx
  have hconv : ∀ (L : ℝ), Kl * (M * Kc * Real.exp (-(cd₀ * Real.exp (L - 1 / 8)))) *
      Real.exp (Cl * t) = Kl * (M * Kc) * Real.exp (Cl * t) *
        Real.exp (-(cd₀ * Real.exp (-(1 / 8)) * Real.exp L)) := by
    intro L
    have : cd₀ * Real.exp (L - 1 / 8) = cd₀ * Real.exp (-(1 / 8)) * Real.exp L := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [this]; ring
  constructor
  · -- the outer difference
    refine (hgen p pQ p' p' hp hpQ hp' hp' MfQ hMfQ ?_).trans (le_of_eq (hconv _))
    intro x' hx' v hearly hv
    obtain ⟨hmid, hQ, hq⟩ := (hlocal x' hx').2.2.2.2 p hp p' hp' v hv hearly
    obtain ⟨_, hQ₀, _⟩ := (hlocal x' hx').2.2.2.2 pQ hpQ p' hp' v hv hearly
    let y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) :=
      ((P.pointAt j x').1 + v, (0, complexOrdinaryPart x'))
    have hy := hwide _ hmid
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hζ : ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ ≤ X.radius :=
      (show ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ < X.radius by
        simpa only [Metric.mem_ball, dist_zero_right] using hy.2.2.2).le
    change ‖additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p' y -
        additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp pQ p' y‖ ≤ _
    simp only [additivePrefix_doubleFormalKernel]
    rw [← mul_sub, norm_mul]
    have hFD : ‖(∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
          ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
            chargeSeries (fun κ => X.formal word sign n' π r s κ (chartBoundedOrd G y.2.2))
              (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
              invClockQ hmodel X G (y.1, y.2.2) ^ r * invClockInner X G (y.1, y.2.2) ^ s) -
        ∑ r ∈ Finset.range (binOrderOuter X G word sign n' pQ),
          ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
            chargeSeries (fun κ => X.formal word sign n' π r s κ (chartBoundedOrd G y.2.2))
              (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
              invClockQ hmodel X G (y.1, y.2.2) ^ r * invClockInner X G (y.1, y.2.2) ^ s‖ ≤
        Kc * Real.exp (-(cd₀ * Real.exp ((outerLeadLog hmodel G x₀).re - 1 / 8))) := by
      rcases le_total p pQ with hle | hle
      · refine (hFD₁ p pQ p' hle _ _ _ _ hζ htarget.1.2 hQ₀ hq).trans ?_
        exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by
          have := hlow _ pQ p hpQdef hpI.1
          nlinarith [min_le_left cd₁ cd₂, Real.exp_pos ((outerLeadLog hmodel G x₀).re - 1 / 8)]))
          (Real.exp_pos _).le hKc0
      · rw [norm_sub_rev]
        refine (hFD₁ pQ p p' hle _ _ _ _ hζ htarget.1.2 hQ hq).trans ?_
        exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by
          have := hlow _ pQ pQ hpQdef (by omega)
          nlinarith [min_le_left cd₁ cd₂, Real.exp_pos ((outerLeadLog hmodel G x₀).re - 1 / 8)]))
          (Real.exp_pos _).le hKc0
    calc _ ≤ M * (Kc * Real.exp (-(cd₀ * Real.exp ((outerLeadLog hmodel G x₀).re - 1 / 8)))) :=
          mul_le_mul (hU _ hmid) hFD (norm_nonneg _) hM
      _ = MfQ := by ring
  · -- the inner difference
    refine (hgen p p p' pq hp hp hp' hpq Mfq hMfq ?_).trans (le_of_eq (hconv _))
    intro x' hx' v hearly hv
    obtain ⟨hmid, hQ, hq⟩ := (hlocal x' hx').2.2.2.2 p hp p' hp' v hv hearly
    obtain ⟨_, _, hq₀⟩ := (hlocal x' hx').2.2.2.2 p hp pq hpq v hv hearly
    let y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) :=
      ((P.pointAt j x').1 + v, (0, complexOrdinaryPart x'))
    have hy := hwide _ hmid
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hζ : ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ ≤ X.radius :=
      (show ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ < X.radius by
        simpa only [Metric.mem_ball, dist_zero_right] using hy.2.2.2).le
    change ‖additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p' y -
        additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p pq y‖ ≤ _
    simp only [additivePrefix_doubleFormalKernel]
    rw [← mul_sub, norm_mul]
    have hG2 := hGsum p (invClockQ hmodel X G (y.1, y.2.2)) hQ
    have hFD : ‖(∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
          ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
            chargeSeries (fun κ => X.formal word sign n' π r s κ (chartBoundedOrd G y.2.2))
              (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
              invClockQ hmodel X G (y.1, y.2.2) ^ r * invClockInner X G (y.1, y.2.2) ^ s) -
        ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
          ∑ s ∈ Finset.range (binOrderInner X word sign n' pq),
            chargeSeries (fun κ => X.formal word sign n' π r s κ (chartBoundedOrd G y.2.2))
              (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
              invClockQ hmodel X G (y.1, y.2.2) ^ r * invClockInner X G (y.1, y.2.2) ^ s‖ ≤
        Kc * Real.exp (-(cd₀ * Real.exp ((innerLeadLog G r₀ x₀).re - 1 / 8))) := by
      have hKc2 : Kd₂ * (2 * Gf) ≤ Kc := le_max_right _ _
      rcases le_total p' pq with hle | hle
      · refine (hFD₂ _ p' pq hle _ _ _ _ hζ htarget.1.2 hq₀).trans ?_
        calc _ ≤ Kd₂ * (2 * Gf) * Real.exp (-(cd₂ * binAnchor p')) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG2 hKd₂) (Real.exp_pos _).le
          _ ≤ _ := mul_le_mul hKc2 (Real.exp_le_exp.mpr (by
              have := hlow _ pq p' hpqdef hp'I.1
              nlinarith [min_le_right cd₁ cd₂, Real.exp_pos ((innerLeadLog G r₀ x₀).re - 1 / 8)]))
              (Real.exp_pos _).le hKc0
      · rw [norm_sub_rev]
        refine (hFD₂ _ pq p' hle _ _ _ _ hζ htarget.1.2 hq).trans ?_
        calc _ ≤ Kd₂ * (2 * Gf) * Real.exp (-(cd₂ * binAnchor pq)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG2 hKd₂) (Real.exp_pos _).le
          _ ≤ _ := mul_le_mul hKc2 (Real.exp_le_exp.mpr (by
              have := hlow _ pq pq hpqdef (by omega)
              nlinarith [min_le_right cd₁ cd₂, Real.exp_pos ((innerLeadLog G r₀ x₀).re - 1 / 8)]))
              (Real.exp_pos _).le hKc0
    calc _ ≤ M * (Kc * Real.exp (-(cd₀ * Real.exp ((innerLeadLog G r₀ x₀).re - 1 / 8)))) :=
          mul_le_mul (hU _ hmid) hFD (norm_nonneg _) hM
      _ = Mfq := by ring

end Hilbert16.AdditiveA
