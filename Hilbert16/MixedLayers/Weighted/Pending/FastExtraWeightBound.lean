import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Every slot of the fast presentation needs at most the fast extra weight beyond `2` in the side weight.
Source: `08-mixed.tex:438–517,1138–1183`. -/
private lemma fastSlotExponent_div_charge_one {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (s : FastSlotIndex g)
    (i j : Fin m) :
    fastSlotExponent g (fastOmega S : ℝ) ν s.1 i /
        fastSlotExponent g (fastOmega S : ℝ) ν s.1 j =
      fastSlotExponent g (fastOmega S : ℝ) 1 s.1 i /
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 j := by
  rcases s with ⟨s, hs⟩
  cases s with
  | charge =>
      have hc : fastChargeWeight ν ≠ 0 := by
        by_cases hν0 : ν = 0
        · simp [fastChargeWeight, hν0]
        · simpa [fastChargeWeight, hν0] using hν0
      change (fastChargeWeight ν * g.clockRow 1 i) /
          (fastChargeWeight ν * g.clockRow 1 j) =
        (fastChargeWeight 1 * g.clockRow 1 i) /
          (fastChargeWeight 1 * g.clockRow 1 j)
      rw [show fastChargeWeight 1 = 1 by simp [fastChargeWeight]]
      simpa only [one_mul] using mul_div_mul_left _ _ hc
  | shift => rfl
  | shiftNode _ => rfl
  | shiftOrdinary => rfl
  | inverse => rfl
  | thetaNode _ _ => rfl
  | thetaOrdinary _ => rfl
  | leadInverse _ => rfl

theorem fastExtraWeight_bound {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (hν : 0 ≤ ν) (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (h : flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t) < m) :
    4 * ∑ l, |if l = ⟨flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t), h⟩ then 0
      else (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t l /
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t
          ⟨flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t), h⟩| ≤
      fastExtraWeight g := by
  let s : FastSlotIndex g := (fastSlotEquiv g).symm t
  have h' : flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) ν s.1) < m := by
    change flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t) < m
    exact h
  let f : Fin m := ⟨flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) ν s.1), h'⟩
  let e₁ : Space m := fastSlotExponent g (fastOmega S : ℝ) 1 s.1
  change 4 * ∑ l, |if l = f then 0 else
    fastSlotExponent g (fastOmega S : ℝ) ν s.1 l /
      fastSlotExponent g (fastOmega S : ℝ) ν s.1 f| ≤ fastExtraWeight g
  have hratio (l : Fin m) :
      fastSlotExponent g (fastOmega S : ℝ) ν s.1 l /
        fastSlotExponent g (fastOmega S : ℝ) ν s.1 f = e₁ l / e₁ f := by
    simpa [e₁] using fastSlotExponent_div_charge_one g ν s l f
  have hterm (l : Fin m) :
      |if l = f then 0 else fastSlotExponent g (fastOmega S : ℝ) ν s.1 l /
        fastSlotExponent g (fastOmega S : ℝ) ν s.1 f| ≤
        ∑ l' : Fin m, |e₁ l| / |e₁ l'| := by
    have hle : |if l = f then 0 else fastSlotExponent g (fastOmega S : ℝ) ν s.1 l /
        fastSlotExponent g (fastOmega S : ℝ) ν s.1 f| ≤
        |e₁ l| / |e₁ f| := by
      by_cases hl : l = f
      · simp [hl]
        positivity
      · rw [if_neg hl, hratio l, abs_div]
    exact hle.trans (Finset.single_le_sum
      (f := fun l' : Fin m => |e₁ l| / |e₁ l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ f))
  have hsum_l :
      (∑ l : Fin m, |if l = f then 0 else
        fastSlotExponent g (fastOmega S : ℝ) ν s.1 l /
          fastSlotExponent g (fastOmega S : ℝ) ν s.1 f|) ≤
        ∑ l : Fin m, ∑ l' : Fin m, |e₁ l| / |e₁ l'| :=
    Finset.sum_le_sum (fun l _ => hterm l)
  have hsum_s :
      (∑ l : Fin m, ∑ l' : Fin m, |e₁ l| / |e₁ l'|) ≤
        ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'| := by
    have hs := Finset.single_le_sum
      (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'|)
      (fun s' _ => Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ s)
    simpa [e₁] using hs
  unfold fastExtraWeight
  exact mul_le_mul_of_nonneg_left (hsum_l.trans hsum_s) (by norm_num)

end Hilbert16.MixedLayers
