import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioInitial
import Hilbert16.MixedLayers.Weighted.Pending.SmallOmegaPos
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Before extraction the retained formula of the small-damping presentations is the physical clock ratio.
Source: `08-mixed.tex:120–126,536–553`. -/
theorem smallPoleRatio_value_initial {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain)
    (hR : flagComplexClock E (A.clockExpression (otherMixedClock d)) (Y.clock (otherMixedClock d)) x ≠ 0) :
    (fastPoleRatio g E).value ((smallBasePres g Y ν hν).pointAt 0 x) =
      flagComplexClock E (A.clockExpression d) (Y.clock d) x /
        flagComplexClock E (A.clockExpression (otherMixedClock d)) (Y.clock (otherMixedClock d)) x := by
  let ω : ℝ := smallOmega S
  have hq : 0 < mixedRateDenominator S := by
    unfold mixedRateDenominator
    exact Nat.mul_pos
      (Finset.prod_pos fun j _ =>
        Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
      (Finset.prod_pos fun j _ =>
        Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)
  have hqQ : (0 : ℚ) < (mixedRateDenominator S : ℚ) := by
    exact_mod_cast hq
  have hωQ : (0 : ℚ) < 1 / (mixedRateDenominator S : ℚ) := one_div_pos.mpr hqQ
  have hω : 0 < ω := by
    dsimp [ω, smallOmega]
    exact_mod_cast hωQ
  let P := smallBasePres g Y ν hν
  let Q := fastBasePres g Y hω ν hν
  let z := P.pointAt 0 x
  let z' := Q.pointAt 0 x
  have hslot (s : FastSlotIndex g) (hs : s.1 ≠ FastSlot.charge) :
      z.1 (fastSlotEquiv g s) = z'.1 (fastSlotEquiv g s) := by
    rcases s with ⟨s, hsvalid⟩
    have heq :
        (fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hsvalid⟩) = ⟨s, hsvalid⟩ :=
      (fastSlotEquiv g).symm_apply_apply ⟨s, hsvalid⟩
    cases s with
    | charge => exact (hs rfl).elim
    | shift =>
        simp [z, z', P, Q, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, smallBasePres, fastBasePres, smallSlotExponent, smallSlotFactor,
          heq, ω]
    | shiftNode l =>
        simp [z, z', P, Q, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, smallBasePres, fastBasePres, smallSlotExponent, smallSlotFactor,
          heq, ω]
    | shiftOrdinary =>
        simp [z, z', P, Q, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, smallBasePres, fastBasePres, smallSlotExponent, smallSlotFactor,
          heq, ω]
    | inverse =>
        simp [z, z', P, Q, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, smallBasePres, fastBasePres, smallSlotExponent, smallSlotFactor,
          heq, ω]
    | thetaNode c l =>
        simp [z, z', P, Q, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, smallBasePres, fastBasePres, smallSlotExponent, smallSlotFactor,
          heq, ω]
    | thetaOrdinary c =>
        simp [z, z', P, Q, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, smallBasePres, fastBasePres, smallSlotExponent, smallSlotFactor,
          heq, ω]
    | leadInverse c =>
        simp [z, z', P, Q, FlagPresentation.pointAt, FlagPresentation.Early,
          FlagPresentation.argument, smallBasePres, fastBasePres, smallSlotExponent, smallSlotFactor,
          heq, ω]
  have hsum (c : Fin 2) :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z.1 t) =
      ∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z'.1 t := by
    classical
    let e := fastSlotEquiv g
    let f : FastSlotIndex g → ℂ := fun s => fastThetaCoeff g c s.1 * z.1 (e s)
    let f' : FastSlotIndex g → ℂ := fun s => fastThetaCoeff g c s.1 * z'.1 (e s)
    have hleft :
        (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * z.1 t) = ∑ s, f s := by
      simpa [f, e] using (e.symm.sum_comp f)
    have hright :
        (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * z'.1 t) = ∑ s, f' s := by
      simpa [f', e] using (e.symm.sum_comp f')
    rw [hleft, hright]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases hcharge : s.1 = FastSlot.charge
    · simp [f, f', hcharge, fastThetaCoeff]
    · simp only [f, f']
      rw [hslot s hcharge]
  have hinv :
      z.1 (fastPoleRatio g E).inverseSlot = z'.1 (fastPoleRatio g E).inverseSlot := by
    apply hslot
    simp
  have hfast := fastPoleRatio_value_initial g Y hω ν hν x hx hR
  change g.ratioUnit E z.2 *
      (1 + ∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g d ((fastSlotEquiv g).symm t).1 * z.1 t) /
      (z.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g (otherMixedClock d) ((fastSlotEquiv g).symm t).1 * z.1 t)) =
    flagComplexClock E (A.clockExpression d) (Y.clock d) x /
      flagComplexClock E (A.clockExpression (otherMixedClock d))
        (Y.clock (otherMixedClock d)) x
  change g.ratioUnit E z'.2 *
      (1 + ∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g d ((fastSlotEquiv g).symm t).1 * z'.1 t) /
      (z'.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g (otherMixedClock d) ((fastSlotEquiv g).symm t).1 * z'.1 t)) = _
    at hfast
  rw [hsum d, hsum (otherMixedClock d), hinv]
  exact hfast

end Hilbert16.MixedLayers
