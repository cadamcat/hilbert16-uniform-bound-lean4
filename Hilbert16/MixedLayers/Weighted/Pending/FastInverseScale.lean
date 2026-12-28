import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  unfold flagScaleVector
  funext i
  let T := flagScaleStep F B X
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (T^[d] 0) ⟨v, hv⟩ = (T^[d + 1] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply' T d' 0,
          Function.iterate_succ_apply' T (d' + 1) 0]
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · simp [T, flagScaleStep, hfree]
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d' + 1] 0) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hmeasure' : m - j.val < μ := by omega
              have hstep : m - j.val ≤ d' := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          simpa [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

/-- The inverse-slot argument times the ratio node's scale is one, at every complex independent point.
Source: `08-mixed.tex:1170–1175`. -/
theorem fastPoleInverse_mul_scale {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x *
      flagScales (fastExtension D) x g.ratioNode = 1 := by
  classical
  let E : FlagChartExtension D := fastExtension D
  let i : Fin m := g.ratioNode
  let Z : Fin m → ℂ := flagScales E x
  have hfixed : flagScaleStep F (E.background (complexOrdinaryPart x))
      (complexFreePart x) Z = Z := by
    simpa [Z, flagScales] using
      flagScaleVector_fixed F (E.background (complexOrdinaryPart x)) (complexFreePart x)
  have hi := congrFun hfixed i
  have hdep : i ∉ Set.range F.freeNode := g.ratio_dependent
  have hi' : Z i = Complex.exp
      (∑ l, (F.coefficient i l : ℂ) * Z l + E.background (complexOrdinaryPart x) i) := by
    simpa [flagScaleStep, hdep, Z] using hi.symm
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    change (fastSlotEquiv g).symm
      ((fastSlotEquiv g) (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g)) = _
    exact Equiv.symm_apply_apply (fastSlotEquiv g) _
  have harg :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g E).inverseSlot x =
        Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
          Complex.exp (-E.background (complexOrdinaryPart x) i) := by
    change flagShiftFrom E 0
        (fastSlotExponent g (fastOmega S) ν
          ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1) x *
      fastSlotFactor g (fastChartData A) (fastOmega S) ν
        ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1
        (complexOrdinaryPart x) = _
    rw [hinv]
    simp [flagShiftFrom, fastSlotExponent, fastSlotFactor, E, i, Z]
  rw [harg]
  change Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) * Z i = 1
  rw [hi']
  let T : ℂ := ∑ l, (F.coefficient i l : ℂ) * Z l
  let B : ℂ := E.background (complexOrdinaryPart x) i
  have hcancel : Complex.exp (-T) * Complex.exp (-B) * Complex.exp (T + B) = 1 := by
    calc
      Complex.exp (-T) * Complex.exp (-B) * Complex.exp (T + B) =
          Complex.exp ((-T) + (-B)) * Complex.exp (T + B) := by
            rw [← Complex.exp_add]
      _ = Complex.exp (-(T + B)) * Complex.exp (T + B) := by
            rw [show (-T) + (-B) = -(T + B) by ring]
      _ = Complex.exp (-(T + B) + (T + B)) := by
            rw [← Complex.exp_add]
      _ = 1 := by simp
  simpa [T, B, mul_assoc] using hcancel

end Hilbert16.MixedLayers
