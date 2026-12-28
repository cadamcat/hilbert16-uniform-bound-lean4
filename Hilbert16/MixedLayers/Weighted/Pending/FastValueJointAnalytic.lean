import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem analyticAt_mixedComplexLayout_joint (y : ComplexSpace a) :
    AnalyticAt ℂ (mixedComplexLayout C) y := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] (ℂ × ℂ) × MixedCoefficientPoint S :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun z => ∑ j, (term j) z) y :=
    Finset.analyticAt_fun_sum _ fun j _ => (term j).analyticAt y
  have heq : (fun z => ∑ j, (term j) z) = mixedComplexLayout C := by
    funext z
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

private theorem analyticAt_fastCoefficientPoint_joint {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) (w : ComplexSpace n)
    (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z : ComplexSpace n => fastCoefficientPoint Y z) w := by
  rcases hw with ⟨⟨⟨_, _⟩, _⟩, hbounded⟩
  have hvalues : AnalyticAt ℂ (fun z => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    exact (Y.bounded j).analytic w (Set.mem_iInter.mp hbounded j)
  have hlayout : AnalyticAt ℂ (fun z => mixedComplexLayout C
      (fun j => (Y.bounded j).value z)) w :=
    (analyticAt_mixedComplexLayout_joint _).comp hvalues
  have hcoeff : AnalyticAt ℂ (fun z =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  simpa [fastCoefficientPoint] using hcoeff

private theorem analyticAt_fastSlotShift_joint {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) (ω ν : ℝ)
    (x : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S)) :
    AnalyticAt ℂ (fun q => fastSlotShift g ω ν q.2.1 q.1.1) x := by
  let Q := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
    ((ℂ × ℂ) × MixedCoefficientPoint S)
  have hz : AnalyticAt ℂ (fun q => q.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hclocks : AnalyticAt ℂ (fun q => q.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hclock (c : Fin 2) : AnalyticAt ℂ (fun q => fastClockShift q.2.1 c) x := by
    by_cases hc : c = 0
    · simp [fastClockShift, hc]
      exact analyticAt_fst.comp hclocks
    · simp [fastClockShift, hc]
      exact analyticAt_snd.comp hclocks
  have harg (α : ℂ) (c : Fin 2) :
      AnalyticAt ℂ (fun q : Q => α * fastClockShift q.2.1 c) x := by
    have hconst : AnalyticAt ℂ (fun _ : Q => α) x := analyticAt_const
    exact hconst.mul (hclock c)
  have hexp (α : ℂ) (c : Fin 2) :
      AnalyticAt ℂ (fun q : Q => Complex.exp (α * fastClockShift q.2.1 c)) x :=
    (harg α c).cexp'
  have hslot (s : FastSlot m) (hs : s.Valid g) :
      AnalyticAt ℂ (fun q => fastSlotAt g q.1.1 s hs) x := by
    exact (analyticAt_pi_iff.mp hz) (fastSlotEquiv g ⟨s, hs⟩)
  apply analyticAt_pi_iff.mpr
  intro t
  have hzt : AnalyticAt ℂ (fun q => q.1.1 t) x := (analyticAt_pi_iff.mp hz) t
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ ((fun q => q.1.1 t) *
        (fun q => Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift q.2.1 d))) x
      exact hzt.mul (hexp (-(fastChargeWeight ν : ℂ)) d)
  | shift =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ ((fun q => q.1.1 t) *
        (fun q => Complex.exp (-(ω : ℂ) * fastClockShift q.2.1 (otherMixedClock d)))) x
      exact hzt.mul (hexp (-(ω : ℂ)) (otherMixedClock d))
  | shiftNode l =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ ((fun q => q.1.1 t) *
        (fun q => Complex.exp (-(ω : ℂ) * fastClockShift q.2.1 (otherMixedClock d)))) x
      exact hzt.mul (hexp (-(ω : ℂ)) (otherMixedClock d))
  | shiftOrdinary =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ
        (((fun q => q.1.1 t) +
            (fun q => fastClockShift q.2.1 (otherMixedClock d) *
              fastSlotAt g q.1.1 .shift trivial)) *
          (fun q => Complex.exp (-(ω : ℂ) * fastClockShift q.2.1 (otherMixedClock d)))) x
      exact ((hzt.add ((hclock (otherMixedClock d)).mul (hslot .shift trivial))).mul
        (hexp (-(ω : ℂ)) (otherMixedClock d)))
  | inverse =>
      simp only [fastSlotShift, hs]
      exact hzt
  | thetaNode c l =>
      simp only [fastSlotShift, hs]
      exact hzt
  | thetaOrdinary c =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ ((fun q => q.1.1 t) +
        (fun q => fastClockShift q.2.1 c *
          fastSlotAt g q.1.1 (.leadInverse c) trivial)) x
      exact hzt.add ((hclock c).mul (hslot (.leadInverse c) trivial))
  | leadInverse c =>
      simp only [fastSlotShift, hs]
      exact hzt

/-- The shifted presentation values are holomorphic jointly in the point and the shift wherever the shifted point lies
in an open set on which the value at a free coefficient point is holomorphic. Source: `08-mixed.tex:1130–1135`. -/
theorem analyticOnNhd_fastValueShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (Φ : MixedFastChartLibrary S) (ε ε' ν : ℝ) (stage : Bool)
    (p : ℤ) {U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S)}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ (fun q => fastBaseValueAt g E Φ ε ε' ν stage p q.1 q.2) U) :
    IsOpen {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) |
        q.1.2 ∈ Y.ordinaryDomain ∧
          ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2), fastCoefficientPoint Y q.1.2 + q.2.2) ∈ U} ∧
      AnalyticOnNhd ℂ (fun q => fastValueShift g Y Φ ε ε' ν stage p q.1 q.2)
        {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) |
          q.1.2 ∈ Y.ordinaryDomain ∧
            ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2), fastCoefficientPoint Y q.1.2 + q.2.2) ∈ U} := by
  let Q := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
    ((ℂ × ℂ) × MixedCoefficientPoint S)
  let Ψ : Q → ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S := fun q =>
    ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
      fastCoefficientPoint Y q.1.2 + q.2.2)
  let O : Set Q := {q | q.1.2 ∈ Y.ordinaryDomain}
  let V : Set Q := {q | q.1.2 ∈ Y.ordinaryDomain ∧ Ψ q ∈ U}
  have hOrdOpen : IsOpen Y.ordinaryDomain := by
    change IsOpen (E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩
      ⋂ j, (Y.bounded j).domain)
    exact (((E.domain_open.inter (Y.clock 0).domain_open).inter
      (Y.clock 1).domain_open).inter
        (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open))
  have hO : IsOpen O := by
    dsimp [O]
    exact hOrdOpen.preimage (by fun_prop)
  have hΨ : ∀ q ∈ O, AnalyticAt ℂ Ψ q := by
    intro q hq
    change q.1.2 ∈ Y.ordinaryDomain at hq
    have hslot := analyticAt_fastSlotShift_joint g (fastOmega S : ℝ) ν q
    have hpoint : AnalyticAt ℂ (fun r : Q => r.1.2) q := analyticAt_snd.comp analyticAt_fst
    have hcoeffOnPoint : AnalyticAt ℂ
        (fun r : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          fastCoefficientPoint Y r.2) q.1 :=
      (analyticAt_fastCoefficientPoint_joint Y q.1.2 hq).comp analyticAt_snd
    have hcoeff : AnalyticAt ℂ (fun r : Q => fastCoefficientPoint Y r.1.2) q :=
      hcoeffOnPoint.comp analyticAt_fst
    have hcoeffShift : AnalyticAt ℂ
        (fun r : Q => fastCoefficientPoint Y r.1.2 + r.2.2) q :=
      hcoeff.add (analyticAt_snd.comp analyticAt_snd)
    have hfirst : AnalyticAt ℂ
        (fun r : Q => (fastSlotShift g (fastOmega S : ℝ) ν r.2.1 r.1.1, r.1.2)) q :=
      hslot.prod hpoint
    simpa [Ψ] using hfirst.prod hcoeffShift
  have hΨcont : ContinuousOn Ψ O := by
    intro q hq
    exact (hΨ q hq).differentiableAt.continuousAt.continuousWithinAt
  have hVeq : V = O ∩ Ψ ⁻¹' U := by
    ext q
    simp [V, O]
  have hVopen : IsOpen V := by
    rw [hVeq]
    exact hΨcont.isOpen_inter_preimage hO hU
  refine ⟨?_, ?_⟩
  · exact hVopen
  · intro q hq
    change q.1.2 ∈ Y.ordinaryDomain ∧ Ψ q ∈ U at hq
    have hcomp : AnalyticAt ℂ
        (fun r : Q => fastBaseValueAt g E Φ ε ε' ν stage p (Ψ r).1 (Ψ r).2) q :=
      (hF (Ψ q) hq.2).comp (hΨ q hq.1)
    simpa [fastValueShift, Ψ] using hcomp

end Hilbert16.MixedLayers
