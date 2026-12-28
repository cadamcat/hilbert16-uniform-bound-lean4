import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Base-flow points lie in the domain of the original layer field
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem norm_complexify_realFieldDomain {n : ℕ} (x : Space n) :
    ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem norm_complexify_sub_realFieldDomain {n : ℕ} (x y : Space n) :
    ‖complexify x - complexify y‖ = ‖x - y‖ := by
  have heq : complexify x - complexify y = complexify (x - y) := by
    ext j
    simp only [complexify, Pi.sub_apply, Complex.ofReal_sub]
  rw [heq, norm_complexify_realFieldDomain]

private theorem layerProfiles_norm_le_realFieldDomain (E : ChargeList) (q t : ℝ)
    (e : Space E.count) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ‖layerProfiles E q t e‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  have hw : (0 : ℝ) ≤ (E.weight j : ℝ) := Nat.cast_nonneg _
  have hexp : Real.exp (-(E.weight j : ℝ) * q * t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hprod : 0 ≤ (E.weight j : ℝ) * q * t :=
      mul_nonneg (mul_nonneg hw hq) ht
    linarith [show -(E.weight j : ℝ) * q * t = -((E.weight j : ℝ) * q * t) by ring]
  calc
    ‖layerProfiles E q t e j‖ = ‖e j‖ * Real.exp (-(E.weight j : ℝ) * q * t) := by
      simp only [layerProfiles, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ‖e j‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = ‖e j‖ := mul_one _
    _ ≤ ‖e‖ := norm_le_pi_norm _ _

/- Proof sketch. `(η, s, y) ∈ S.base.largerDomain` by `S.base.room`, so `|flow - c| + slack < stateBound` (`S.base.trajectory_room`). Then `S.base.field_room` (time `s` itself, state, parameter) gives the base point, and `S.larger_room` the layer point: the profiles satisfy `‖layerProfiles S.left q s e‖ ≤ ‖e‖` since `exp (-(a j) * q * s) ≤ 1` for `0 ≤ q`, `0 ≤ s`, and the right ones likewise with `1 - s ≥ 0`; `complexify` preserves norms. -/
/-- Points of the base flow from the input disk lie in the domain of the original layer field, for amplitudes in the profile room. -/
theorem baseFlow_mem_layerRealFieldDomain (S : LayerSpec) {q : ℝ} (hq : 0 ≤ q)
    {e : Space S.left.count} {d : Space S.right.count} {η : Space S.ordinaryDimension}
    (he : ‖e‖ < S.profileRadius) (hd : ‖d‖ < S.profileRadius)
    (hη : ‖η - S.base.parameterCenter‖ < S.base.parameterRadius) {s y : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hy : |y - S.base.stateCenter| < S.base.stateRadius) :
    (s, S.base.flow (η, s, y)) ∈ layerRealFieldDomain S q e d η := by
  let f := S.base.flow (η, s, y)
  have hroom : (η, s, y) ∈ S.base.largerDomain := S.base.room η y s hη hy hs
  have htraj := S.base.trajectory_room η y s hroom
  have hflow_abs : |f - S.base.stateCenter| < S.base.stateBound := by
    dsimp [f] at htraj ⊢
    linarith [S.base.stateSlack_positive]
  have hflow : ‖(f : ℂ) - (S.base.stateCenter : ℂ)‖ < S.base.stateBound := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hflow_abs
  have hparam : ‖complexify η - complexify S.base.parameterCenter‖ <
      S.base.parameterRadius := by
    rw [norm_complexify_sub_realFieldDomain]
    exact hη
  have htime : ∃ r ∈ Icc (0 : ℝ) 1, ‖(s : ℂ) - (r : ℂ)‖ < S.base.stateSlack :=
    ⟨s, hs, by simpa using S.base.stateSlack_positive⟩
  have hbase : basePoint (s : ℂ) (f : ℂ) (complexify η) ∈ S.base.field.domain := by
    exact S.base.field_room (s : ℂ) (f : ℂ) (complexify η) htime hflow hparam
  have hleft : ‖complexify (layerProfiles S.left q s e)‖ < S.profileRadius := by
    rw [norm_complexify_realFieldDomain]
    exact (layerProfiles_norm_le_realFieldDomain S.left q s e hq hs.1).trans_lt he
  have hright : ‖complexify (layerProfiles S.right q (1 - s) d)‖ < S.profileRadius := by
    rw [norm_complexify_realFieldDomain]
    have ht : 0 ≤ 1 - s := by linarith [hs.2]
    exact (layerProfiles_norm_le_realFieldDomain S.right q (1 - s) d hq ht).trans_lt hd
  have hlayer : layerPoint S (s : ℂ) (complexify (layerProfiles S.left q s e))
      (complexify (layerProfiles S.right q (1 - s) d)) (f : ℂ) (complexify η) ∈
      S.field.domain := by
    change Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => (s : ℂ)) (complexify (layerProfiles S.left q s e)))
      (complexify (layerProfiles S.right q (1 - s) d))) (fun _ : Fin 1 => (f : ℂ)))
      (complexify η) ∈ S.field.domain
    exact S.larger_room (s : ℂ) (f : ℂ)
      (complexify (layerProfiles S.left q s e))
      (complexify (layerProfiles S.right q (1 - s) d)) (complexify η)
      htime hleft hright hflow hparam
  change basePoint (s : ℂ) (f : ℂ) (complexify η) ∈ S.base.field.domain ∧
    layerPoint S (s : ℂ) (complexify (layerProfiles S.left q s e))
      (complexify (layerProfiles S.right q (1 - s) d)) (f : ℂ) (complexify η) ∈
      S.field.domain
  exact ⟨hbase, hlayer⟩

end Hilbert16.OneRateLayers
