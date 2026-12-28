import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
/-!
# The fast shift action is holomorphic
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The slot shift is holomorphic jointly in the clock shift `v` and in the small arguments, at every point. -/
private theorem analyticAt_fastSlotShift_action {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ω ν : ℝ)
    (x : ((ℂ × ℂ) × MixedCoefficientPoint S) ×
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S)) :
    AnalyticAt ℂ (fun q => fastSlotShift g ω ν q.1.1 q.2.1.1) x := by
  let Q := ((ℂ × ℂ) × MixedCoefficientPoint S) ×
    (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S)
  have hclocks : AnalyticAt ℂ (fun q : Q => q.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hz : AnalyticAt ℂ (fun q : Q => q.2.1.1) x :=
    analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)
  have hclock (c : Fin 2) : AnalyticAt ℂ (fun q : Q => fastClockShift q.1.1 c) x := by
    by_cases hc : c = 0
    · simp [fastClockShift, hc]
      exact analyticAt_fst.comp hclocks
    · simp [fastClockShift, hc]
      exact analyticAt_snd.comp hclocks
  have harg (α : ℂ) (c : Fin 2) : AnalyticAt ℂ (fun q : Q => α * fastClockShift q.1.1 c) x := by
    have hconst : AnalyticAt ℂ (fun _ : Q => α) x := analyticAt_const
    exact hconst.mul (hclock c)
  have hexp (α : ℂ) (c : Fin 2) :
      AnalyticAt ℂ (fun q : Q => Complex.exp (α * fastClockShift q.1.1 c)) x :=
    (harg α c).cexp'
  have hslot (s : FastSlot m) (hs : s.Valid g) :
      AnalyticAt ℂ (fun q : Q => fastSlotAt g q.2.1.1 s hs) x :=
    (analyticAt_pi_iff.mp hz) (fastSlotEquiv g ⟨s, hs⟩)
  apply analyticAt_pi_iff.mpr
  intro t
  have hzt : AnalyticAt ℂ (fun q : Q => q.2.1.1 t) x := (analyticAt_pi_iff.mp hz) t
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ ((fun q : Q => q.2.1.1 t) *
        (fun q : Q => Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift q.1.1 d))) x
      exact hzt.mul (hexp (-(fastChargeWeight ν : ℂ)) d)
  | shift =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ ((fun q : Q => q.2.1.1 t) *
        (fun q : Q => Complex.exp (-(ω : ℂ) * fastClockShift q.1.1 (otherMixedClock d)))) x
      exact hzt.mul (hexp (-(ω : ℂ)) (otherMixedClock d))
  | shiftNode l =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ ((fun q : Q => q.2.1.1 t) *
        (fun q : Q => Complex.exp (-(ω : ℂ) * fastClockShift q.1.1 (otherMixedClock d)))) x
      exact hzt.mul (hexp (-(ω : ℂ)) (otherMixedClock d))
  | shiftOrdinary =>
      simp only [fastSlotShift, hs]
      change AnalyticAt ℂ
        (((fun q : Q => q.2.1.1 t) +
            (fun q : Q => fastClockShift q.1.1 (otherMixedClock d) *
              fastSlotAt g q.2.1.1 .shift trivial)) *
          (fun q : Q => Complex.exp (-(ω : ℂ) * fastClockShift q.1.1 (otherMixedClock d)))) x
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
      change AnalyticAt ℂ ((fun q : Q => q.2.1.1 t) +
        (fun q : Q => fastClockShift q.1.1 c *
          fastSlotAt g q.2.1.1 (.leadInverse c) trivial)) x
      exact hzt.add ((hclock c).mul (hslot (.leadInverse c) trivial))
  | leadInverse c =>
      simp only [fastSlotShift, hs]
      exact hzt

/-- The fast shift action is jointly holomorphic in the shift and the point. Source: `08-mixed.tex:1130–1135`. -/
theorem analyticOnNhd_fastShiftAction {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (ω ν : ℝ) :
    AnalyticOnNhd ℂ (fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × FastActionPoint g =>
      fastShiftAction g ω ν q.1 q.2) Set.univ := by
  intro q _
  have hslot := analyticAt_fastSlotShift_action g ω ν q
  have hpt : AnalyticAt ℂ
      (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) × FastActionPoint g => p.2.1.2) q :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)
  have hmcp : AnalyticAt ℂ
      (fun p : ((ℂ × ℂ) × MixedCoefficientPoint S) × FastActionPoint g => p.2.2 + p.1.2) q :=
    (analyticAt_snd.comp analyticAt_snd).add (analyticAt_snd.comp analyticAt_fst)
  exact (hslot.prod hpt).prod hmcp

end Hilbert16.MixedLayers
