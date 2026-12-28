import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLipschitz
import Hilbert16.TerminalAnnuli.MixedSchwarz
import Hilbert16.TerminalAnnuli.MixedVariation
import Hilbert16.TerminalAnnuli.ScalarExistence
/-!
# Existence of undamped mixed passages in a fixed state tube

For admitted arguments the field is bounded by the length times the fast
layers, so every solution moves by a fixed small amount, uniformly in the
length. A clamped Lipschitz extension therefore has a Picard solution on the
normalized interval that never meets the clamps, hence solves the actual
mixed equation.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set
open scoped NNReal

/-- Argument points of the undamped mixed kernel. -/
abbrev MixedPoint (S : MixedSpec) :=
  Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))

section Solution

variable (S : MixedSpec) (amp inRad pSlack maxSlope : ℝ)

/-- The admitted conditions in rate form. -/
theorem undampedMixedDomain_facts (x : MixedPoint S)
    (hx : x ∈ undampedMixedDomain S amp inRad pSlack maxSlope) :
    0 < mixedLength S.left.count S.right.count S.ordinaryDimension x ∧
    (∀ j, 0 < S.left.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
      mixedLength S.left.count S.right.count S.ordinaryDimension x) j) ∧
    (∀ j, 0 < S.right.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
      mixedLength S.left.count S.right.count S.ordinaryDimension x) j) ∧
    (∀ j ∈ S.left.fast, S.fastLower / 2 <
      S.left.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
        mixedLength S.left.count S.right.count S.ordinaryDimension x) j) ∧
    (∀ j ∈ S.right.fast, S.fastLower / 2 <
      S.right.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
        mixedLength S.left.count S.right.count S.ordinaryDimension x) j) ∧
    ‖mixedLeft S.left.count S.right.count S.ordinaryDimension x‖ < amp ∧
    ‖mixedRight S.left.count S.right.count S.ordinaryDimension x‖ < amp ∧
    |mixedInput S.left.count S.right.count S.ordinaryDimension x - S.stateCenter| < inRad ∧
    ‖mixedParam S.left.count S.right.count S.ordinaryDimension x - S.parameterCenter‖ <
      pSlack := by
  obtain ⟨hL, _, _, hleft, hright, hfastL, hfastR, hE, hD, hz, hη⟩ := hx
  have hL' : 0 < mixedLength S.left.count S.right.count S.ordinaryDimension x := hL
  refine ⟨hL', fun j => ?_, fun j => ?_, fun j hj => ?_, fun j hj => ?_, hE, hD, hz, hη⟩
  · exact (mixed_rate_pos_iff S.left _ _ hL' j).mpr ((Set.mem_iInter.mp hleft) j)
  · exact (mixed_rate_pos_iff S.right _ _ hL' j).mpr ((Set.mem_iInter.mp hright) j)
  · exact (mixed_rate_lower_iff S.left _ _ _ hL' j).mpr ((Set.mem_iInter₂.mp hfastL) j hj)
  · exact (mixed_rate_lower_iff S.right _ _ _ hL' j).mpr ((Set.mem_iInter₂.mp hfastR) j hj)

/-- Admitted arguments over the normalized interval lie in the complex room. -/
theorem mixedArgs_mem_domain (hampS : amp < S.profileRadius)
    (hpS : pSlack < S.parameterRadius) (x : MixedPoint S)
    (hx : x ∈ undampedMixedDomain S amp inRad pSlack maxSlope)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : ℝ) (hw : |w - S.stateCenter| < S.stateRadius) :
    complexify (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension x)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension x) s
        (mixedLeft S.left.count S.right.count S.ordinaryDimension x))
      (mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension x)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension x) (1 - s)
        (mixedRight S.left.count S.right.count S.ordinaryDimension x)))
      (fun _ : Fin 1 => w)) (mixedParam S.left.count S.right.count S.ordinaryDimension x))
      ∈ S.field.domain := by
  obtain ⟨hP1, hP2⟩ := mixedProfiles_mem S amp inRad pSlack maxSlope hampS x hx s hs
  have hη := (undampedMixedDomain_facts S amp inRad pSlack maxSlope x hx).2.2.2.2.2.2.2.2
  rw [complexify_mixedArgs]
  apply S.larger_room
  · rw [norm_complexify]; exact hP1
  · rw [norm_complexify]; exact hP2
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hw
  · have heq : complexify (mixedParam S.left.count S.right.count S.ordinaryDimension x) -
        complexify S.parameterCenter = complexify
          (mixedParam S.left.count S.right.count S.ordinaryDimension x - S.parameterCenter) := by
      funext j
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [heq, norm_complexify]
    exact hη.trans hpS

/-- The field is bounded by the length times the field bound. -/
theorem mixedField_abs_le_bound (hampS : amp < S.profileRadius)
    (hpS : pSlack < S.parameterRadius) (x : MixedPoint S)
    (hx : x ∈ undampedMixedDomain S amp inRad pSlack maxSlope)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : ℝ) (hw : |w - S.stateCenter| < S.stateRadius) :
    |mixedField S x s w| ≤
      mixedLength S.left.count S.right.count S.ordinaryDimension x * S.field.bound := by
  have hL := (undampedMixedDomain_facts S amp inRad pSlack maxSlope x hx).1
  have hmem := mixedArgs_mem_domain S amp inRad pSlack maxSlope hampS hpS x hx s hs w hw
  unfold mixedField
  rw [abs_mul, abs_of_pos hL]
  apply mul_le_mul_of_nonneg_left _ hL.le
  exact (Complex.abs_re_le_norm _).trans (S.field.bounded _ hmem)

/-- Pointwise Schwarz bound in terms of the fast sums. -/
theorem mixedField_abs_le_fast (hamp : 0 < amp) (hamp2 : amp < S.profileRadius / 2)
    (hpS : pSlack < S.parameterRadius) (x : MixedPoint S)
    (hx : x ∈ undampedMixedDomain S amp inRad pSlack maxSlope)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : ℝ) (hw : |w - S.stateCenter| < S.stateRadius) :
    |mixedField S x s w| ≤ (2 * S.field.bound / S.profileRadius) *
      (mixedLength S.left.count S.right.count S.ordinaryDimension x *
        (fastSum S.left (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
            mixedLength S.left.count S.right.count S.ordinaryDimension x)
          (mixedLength S.left.count S.right.count S.ordinaryDimension x)
          (mixedLeft S.left.count S.right.count S.ordinaryDimension x) s +
        fastSum S.right (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
            mixedLength S.left.count S.right.count S.ordinaryDimension x)
          (mixedLength S.left.count S.right.count S.ordinaryDimension x)
          (mixedRight S.left.count S.right.count S.ordinaryDimension x) (1 - s))) := by
  obtain ⟨hL, hrL, hrR, _, _, hE, hD, _, hη⟩ :=
    undampedMixedDomain_facts S amp inRad pSlack maxSlope x hx
  have hnE := mixedProfiles_norm_le S.left _ _
    (mixedLeft S.left.count S.right.count S.ordinaryDimension x) s hs.1 hL hrL
  have hnD := mixedProfiles_norm_le S.right _ _
    (mixedRight S.left.count S.right.count S.ordinaryDimension x) (1 - s)
    (sub_nonneg.mpr hs.2) hL hrR
  have hsch := mixedSchwarz_bound S _ _ w _ amp hamp hamp2 (hnE.trans hE.le)
    (hnD.trans hD.le) hw (hη.trans hpS)
  have hmL := fastMask_profiles_le S.left
    (mixedLength S.left.count S.right.count S.ordinaryDimension x)
    (mixedSlope S.left.count S.right.count S.ordinaryDimension x) s
    (mixedLeft S.left.count S.right.count S.ordinaryDimension x)
  have hmR := fastMask_profiles_le S.right
    (mixedLength S.left.count S.right.count S.ordinaryDimension x)
    (mixedSlope S.left.count S.right.count S.ordinaryDimension x) (1 - s)
    (mixedRight S.left.count S.right.count S.ordinaryDimension x)
  have hmax := max_le_add_of_nonneg (norm_nonneg (fastMask S.left (mixedProfiles S.left
    (mixedLength S.left.count S.right.count S.ordinaryDimension x)
    (mixedSlope S.left.count S.right.count S.ordinaryDimension x) s
    (mixedLeft S.left.count S.right.count S.ordinaryDimension x))))
    (norm_nonneg (fastMask S.right (mixedProfiles S.right
    (mixedLength S.left.count S.right.count S.ordinaryDimension x)
    (mixedSlope S.left.count S.right.count S.ordinaryDimension x) (1 - s)
    (mixedRight S.left.count S.right.count S.ordinaryDimension x))))
  have hK : 0 ≤ 2 * S.field.bound / S.profileRadius :=
    div_nonneg (by linarith [S.field.bound_positive]) S.profileRadius_positive.le
  unfold mixedField
  rw [abs_mul, abs_of_pos hL]
  have h1 := hsch.trans (mul_le_mul_of_nonneg_left (hmax.trans (add_le_add hmL hmR)) hK)
  calc mixedLength S.left.count S.right.count S.ordinaryDimension x * |_|
      ≤ mixedLength S.left.count S.right.count S.ordinaryDimension x * _ :=
        mul_le_mul_of_nonneg_left h1 hL.le
    _ = _ := by ring

/-- Every state whose velocity is dominated by the field at some state of
the disk moves by at most the variation bound. -/
theorem mixed_solution_variation (hamp : 0 < amp) (hamp2 : amp < S.profileRadius / 2)
    (hpS : pSlack < S.parameterRadius) (x : MixedPoint S)
    (hx : x ∈ undampedMixedDomain S amp inRad pSlack maxSlope)
    (b : ℝ) (hb1 : b ≤ 1) (y y' : ℝ → ℝ) (hy : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc (0 : ℝ) b, ∃ w, |w - S.stateCenter| < S.stateRadius ∧
      |y' t| ≤ |mixedField S x t w|) :
    ∀ t ∈ Icc (0 : ℝ) b, |y t - y 0| ≤ (2 * S.field.bound / S.profileRadius) *
      ((S.left.fast.card + S.right.fast.card) * (2 * amp / S.fastLower)) := by
  obtain ⟨hL, _, _, hfL, hfR, hE, hD, _, _⟩ :=
    undampedMixedDomain_facts S amp inRad pSlack maxSlope x hx
  have hK : 0 ≤ 2 * S.field.bound / S.profileRadius :=
    div_nonneg (by linarith [S.field.bound_positive]) S.profileRadius_positive.le
  exact mixed_tube_variation S _ _ amp _ b hb1 _ _ hL hK hfL hfR hE hD y y' hy
    (fun t ht => by
      obtain ⟨w, hw, hle⟩ := hy' t ht
      exact hle.trans
        (mixedField_abs_le_fast S amp inRad pSlack maxSlope hamp hamp2 hpS x hx t ⟨ht.1, ht.2.trans hb1⟩ w hw))

end Solution

#print axioms undampedMixedDomain_facts
#print axioms mixedArgs_mem_domain
#print axioms mixedField_abs_le_bound
#print axioms mixedField_abs_le_fast
#print axioms mixed_solution_variation

end Hilbert16.TerminalAnnuli
