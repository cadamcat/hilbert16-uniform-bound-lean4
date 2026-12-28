import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.EventCoeffVanish
import Hilbert16.MixedLayers.Pending.PolydiscTaylor
/-!
# The field expansion on explicit rooms
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private def mixedFieldArgMap (S : MixedSpec) (state : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (Y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append
    (fun i => Y (Fin.castAdd 1 (Fin.castAdd S.right.count i)))
    (fun i => Y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
    (fun _ : Fin 1 => state + Y (Fin.last (S.left.count + S.right.count)))) η

private theorem mixedFieldArgMap_analytic (S : MixedSpec) (state : ℂ)
    (η : ComplexSpace S.ordinaryDimension) :
    AnalyticOnNhd ℂ (mixedFieldArgMap S state η) Set.univ := by
  intro Y _
  unfold mixedFieldArgMap
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · simp only [Fin.append_left]
        exact (ContinuousLinearMap.proj (Fin.castAdd 1 (Fin.castAdd S.right.count a)) :
          ComplexSpace (S.left.count + S.right.count + 1) →L[ℂ] ℂ).analyticAt Y
      · simp only [Fin.append_left, Fin.append_right]
        exact (ContinuousLinearMap.proj (Fin.castAdd 1 (Fin.natAdd S.left.count b)) :
          ComplexSpace (S.left.count + S.right.count + 1) →L[ℂ] ℂ).analyticAt Y
    · have hj : k = 0 := Fin.eq_zero k
      subst hj
      simp only [Fin.append_left, Fin.append_right]
      exact analyticAt_const.add ((ContinuousLinearMap.proj (Fin.last (S.left.count + S.right.count)) :
        ComplexSpace (S.left.count + S.right.count + 1) →L[ℂ] ℂ).analyticAt Y)
  · simp only [Fin.append_right]
    exact analyticAt_const

private theorem mixedFieldArgMap_continuous (S : MixedSpec) (state : ℂ)
    (η : ComplexSpace S.ordinaryDimension) :
    Continuous (mixedFieldArgMap S state η) :=
  continuous_iff_continuousAt.mpr fun Y =>
    (mixedFieldArgMap_analytic S state η Y (Set.mem_univ Y)).continuousAt

private theorem mixed_append_zero_right (n : ℕ) (y : ComplexSpace n) :
    Fin.append y (0 : ComplexSpace 0) = y := by
  have h0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, Fin.append_elim0]
  funext i
  simp

private theorem mixed_profileTaylorCoefficient_zero {n : ℕ} (μ : Fin n → ℕ)
    (f : ComplexSpace n → ℂ) :
    profileTaylorCoefficient (p := 0) μ f 0 =
      complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (μ i) i) f 0 /
        ∏ i : Fin n, ((μ i).factorial : ℂ) := by
  unfold profileTaylorCoefficient
  have hslice : (fun X : ComplexSpace n => f (Fin.append X (0 : ComplexSpace 0))) = f := by
    funext X
    rw [mixed_append_zero_right]
  rw [hslice]

private def fastIndexEquiv (S : MixedSpec) :
    (Fin (S.left.count + S.right.count + 1) → ℕ) ≃ MixedFastIndex S × ℕ where
  toFun α := (fun i => α (Fin.castAdd 1 i), α (Fin.last (S.left.count + S.right.count)))
  invFun p := Fin.append p.1 (fun _ => p.2)
  left_inv α := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · have hj : j = 0 := Fin.eq_zero j
      subst hj
      have hlast : Fin.last (S.left.count + S.right.count) =
          Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) := by
        ext; simp [Fin.last]
      rw [hlast]
      simp [Fin.append_right]
  right_inv p := by
    ext
    · simp [Fin.append_left]
    · have hlast : Fin.last (S.left.count + S.right.count) =
          Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) := by
        ext; simp [Fin.last]
      rw [hlast]
      simp [Fin.append_right]

private theorem prod_pow_eq_fastMonomial_mul_pow
    (S : MixedSpec) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) (w : ℂ)
    (μ : MixedFastIndex S) (j : ℕ) :
    (∏ i : Fin (S.left.count + S.right.count + 1),
      (Fin.append (Fin.append E H) (fun _ => w) i) ^ (Fin.append μ (fun _ => j) i)) =
      fastMonomial (Fin.append E H) μ * w ^ j := by
  have hsplit := Fin.prod_univ_add
    (fun i : Fin (S.left.count + S.right.count + 1) =>
      (Fin.append (Fin.append E H) (fun _ => w) i) ^ (Fin.append μ (fun _ => j) i))
  rw [hsplit]
  have hleft : (∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (Fin.append E H) (fun _ => w) (Fin.castAdd 1 i)) ^
        (Fin.append μ (fun _ => j) (Fin.castAdd 1 i))) =
      fastMonomial (Fin.append E H) μ := by
    unfold fastMonomial
    apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.append_left]
  have hright : (∏ i : Fin 1,
      (Fin.append (Fin.append E H) (fun _ => w) (Fin.natAdd (S.left.count + S.right.count) i)) ^
        (Fin.append μ (fun _ => j) (Fin.natAdd (S.left.count + S.right.count) i))) = w ^ j := by
    rw [Fin.prod_univ_one]
    simp only [Fin.append_right]
  rw [hleft, hright]

private def mixedEventLabelEquiv (S : MixedSpec) :
    {p : MixedFastIndex S × ℕ // IsMixedFast S p.1} ≃ MixedEventLabel S where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv p := by
    rcases p with ⟨⟨μ, j⟩, hμ⟩
    rfl
  right_inv q := by
    rcases q with ⟨⟨μ, hμ⟩, j⟩
    rfl

private theorem mixedFieldArgMap_point_eq (S : MixedSpec) (state : ℂ)
    (η : ComplexSpace S.ordinaryDimension)
    (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) (w : ℂ) :
    mixedFieldArgMap S state η (Fin.append (Fin.append E H) (fun _ => w)) =
      Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => state + w)) η := by
  unfold mixedFieldArgMap
  congr 1
  congr 1
  · congr 1
    · ext i
      simp only [Fin.append_left]
    · ext i
      simp only [Fin.append_left, Fin.append_right]
  · ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hlast : Fin.last (S.left.count + S.right.count) =
        Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) := by
      ext; simp [Fin.last]
    rw [hlast]
    simp only [Fin.append_right]

/-- The field Taylor expansion converges on fast and state radii that are explicit positive
functions of the room data. Source: `08-mixed.tex:306–325`. -/
theorem exists_mixedField_expansion_uniform : ∃ A₁ ρ₁ : MixedRoomData → ℝ,
    (∀ D, 0 < A₁ D ∧ 0 < ρ₁ D) ∧ ∀ S : MixedSpec,
    ∀ x ∈ mixedCoefficientBox S S.profileRadius (S.stateRadius / 4) (S.parameterRadius / 4),
    ∀ (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) (w : ℂ),
      ‖E‖ < A₁ (mixedRoomData S) → ‖H‖ < A₁ (mixedRoomData S) → ‖w‖ < ρ₁ (mixedRoomData S) →
      HasSum (fun p : MixedEventLabel S =>
          mixedEventCoefficient S p.1.1 p.2 x * fastMonomial (Fin.append E H) p.1.1 * w ^ p.2)
        (S.field.value (Fin.append (Fin.append (Fin.append E H)
          (fun _ : Fin 1 => (if S.damped then 0 else x.2.2.1) + w)) x.2.2.2)) := by
  let taylorConstant : MixedRoomData → ℝ := fun D =>
    Classical.choose (exists_polydisc_taylor (D.left.count + D.right.count + 1))
  let roomScale : MixedRoomData → ℝ := fun D => min D.profileRadius D.stateRadius / 2
  let A₁ : MixedRoomData → ℝ := fun D =>
    if 0 < roomScale D then (taylorConstant D * roomScale D) / 2 else 1
  let ρ₁ : MixedRoomData → ℝ := fun D =>
    if 0 < roomScale D then (taylorConstant D * roomScale D) / 2 else 1
  have htaylor_pos (D : MixedRoomData) : 0 < taylorConstant D := by
    exact (Classical.choose_spec
      (exists_polydisc_taylor (D.left.count + D.right.count + 1))).1
  refine ⟨A₁, ρ₁, ?_, ?_⟩
  · intro D
    simp only [A₁, ρ₁]
    by_cases hδ : 0 < roomScale D
    · simp only [if_pos hδ]
      constructor <;> exact div_pos (mul_pos (htaylor_pos D) hδ) (by norm_num)
    · simp only [if_neg hδ]
      norm_num
  · intro S
    let D := mixedRoomData S
    let n := S.left.count + S.right.count + 1
    let c := taylorConstant D
    let δ : ℝ := min S.profileRadius S.stateRadius / 2
    have hc_pos : 0 < c := htaylor_pos D
    have hc_taylor := (Classical.choose_spec (exists_polydisc_taylor n)).2
    have hpr := S.profileRadius_positive
    have hsr := S.stateRadius_positive
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact div_pos (lt_min hpr hsr) (by norm_num)
    have hdelta_eq : roomScale D = δ := by
      rfl
    have hcd : 0 < c * δ := mul_pos hc_pos hδ_pos
    have hA₁_eq : A₁ D = (c * δ) / 2 := by
      change (if 0 < roomScale D then
        (taylorConstant D * roomScale D) / 2 else 1) = _
      rw [if_pos (by simpa [hdelta_eq] using hδ_pos), hdelta_eq]
    have hρ₁_eq : ρ₁ D = (c * δ) / 2 := by
      change (if 0 < roomScale D then
        (taylorConstant D * roomScale D) / 2 else 1) = _
      rw [if_pos (by simpa [hdelta_eq] using hδ_pos), hdelta_eq]
    intro x hx E H w hE0 hH0 hw0
    change ‖E‖ < A₁ D at hE0
    change ‖H‖ < A₁ D at hH0
    change ‖w‖ < ρ₁ D at hw0
    have hE_small : ‖E‖ < (c * δ) / 2 := by simpa [hA₁_eq] using hE0
    have hH_small : ‖H‖ < (c * δ) / 2 := by simpa [hA₁_eq] using hH0
    have hw_small : ‖w‖ < (c * δ) / 2 := by simpa [hρ₁_eq] using hw0
    let state : ℂ := if S.damped then 0 else x.2.2.1
    let η : ComplexSpace S.ordinaryDimension := x.2.2.2
    let f : ComplexSpace n → ℂ := fun Y => S.field.value (mixedFieldArgMap S state η Y)
    let U : Set (ComplexSpace n) := (mixedFieldArgMap S state η) ⁻¹' S.field.domain
    let M : ℝ := S.field.bound
    let X : ComplexSpace n := Fin.append (Fin.append E H) (fun _ => w)
    have hf_an : AnalyticOnNhd ℂ f U := by
      have harg_an := mixedFieldArgMap_analytic S state η
      have hmono := harg_an.mono (Set.subset_univ U)
      have hmaps : MapsTo (mixedFieldArgMap S state η) U S.field.domain := fun _ hy => hy
      exact S.field.analytic.comp hmono hmaps
    have hδ_le_pr : δ ≤ S.profileRadius / 2 := by
      dsimp [δ]
      linarith [min_le_left S.profileRadius S.stateRadius]
    have hδ_le_sr : δ ≤ S.stateRadius / 2 := by
      dsimp [δ]
      linarith [min_le_right S.profileRadius S.stateRadius]
    have hball_sub : Metric.closedBall (0 : ComplexSpace n) δ ⊆ U := by
      intro Y hY
      rw [Metric.mem_closedBall, dist_zero_right] at hY
      have hY_coord (i : Fin n) : ‖Y i‖ ≤ δ := le_trans (norm_le_pi_norm Y i) hY
      have hE_Y : ‖fun i : Fin S.left.count => Y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ <
          S.profileRadius := by
        have hle : ‖fun i : Fin S.left.count => Y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤
            S.profileRadius / 2 := by
          refine (pi_norm_le_iff_of_nonneg (by linarith [hpr])).mpr (fun i => ?_)
          exact le_trans (hY_coord _) hδ_le_pr
        linarith [hpr]
      have hH_Y : ‖fun i : Fin S.right.count => Y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ <
          S.profileRadius := by
        have hle : ‖fun i : Fin S.right.count => Y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤
            S.profileRadius / 2 := by
          refine (pi_norm_le_iff_of_nonneg (by linarith [hpr])).mpr (fun i => ?_)
          exact le_trans (hY_coord _) hδ_le_pr
        linarith [hpr]
      have hz_Y : ‖(state + Y (Fin.last (S.left.count + S.right.count))) - (S.stateCenter : ℂ)‖ <
          S.stateRadius := by
        have hY_last : ‖Y (Fin.last (S.left.count + S.right.count))‖ ≤ S.stateRadius / 2 :=
          le_trans (hY_coord _) hδ_le_sr
        by_cases hd : S.damped
        · have hsc : (S.stateCenter : ℂ) = 0 := by
            exact_mod_cast S.damped_center hd
          have hst : state = 0 := by simp [state, hd]
          calc ‖state + Y (Fin.last (S.left.count + S.right.count)) - (S.stateCenter : ℂ)‖
            _ = ‖Y (Fin.last (S.left.count + S.right.count))‖ := by
              rw [hst, hsc]
              simp
            _ ≤ S.stateRadius / 2 := hY_last
            _ < S.stateRadius := by linarith [hsr]
        · have hst : state = x.2.2.1 := by simp [state, hd]
          have hx_st : ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 := hx.2.2.1
          calc ‖state + Y (Fin.last (S.left.count + S.right.count)) - (S.stateCenter : ℂ)‖
            _ = ‖(x.2.2.1 - (S.stateCenter : ℂ)) + Y (Fin.last (S.left.count + S.right.count))‖ := by
              rw [hst]
              congr 1
              ring
            _ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖Y (Fin.last (S.left.count + S.right.count))‖ :=
              norm_add_le _ _
            _ < S.stateRadius / 4 + S.stateRadius / 2 := add_lt_add_of_lt_of_le hx_st hY_last
            _ < S.stateRadius := by linarith [hsr]
      have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := by
        have hx_par : ‖x.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 4 := hx.2.2.2
        linarith [S.parameterRadius_positive]
      exact S.larger_room _ _ _ _ hE_Y hH_Y hz_Y hη
    have hbound : ∀ Y ∈ Metric.closedBall (0 : ComplexSpace n) δ, ‖f Y‖ ≤ M := by
      intro Y hY
      exact S.field.bounded _ (hball_sub hY)
    have hX_norm : ‖X‖ < c * δ := by
      have hcoord (i : Fin n) : ‖X i‖ ≤ (c * δ) / 2 := by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · simp only [X, Fin.append_left]
            exact le_trans (norm_le_pi_norm E a) (le_of_lt hE_small)
          · simp only [X, Fin.append_left, Fin.append_right]
            exact le_trans (norm_le_pi_norm H b) (le_of_lt hH_small)
        · have hj : j = 0 := Fin.eq_zero j
          subst hj
          have hlast : Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) =
              Fin.last (S.left.count + S.right.count) := by
            ext; simp [Fin.last]
          simp only [X, Fin.append_right]
          exact le_of_lt hw_small
      have hle : ‖X‖ ≤ (c * δ) / 2 :=
        (pi_norm_le_iff_of_nonneg (by linarith)).mpr hcoord
      linarith
    have hsum := hc_taylor f U δ M hδ_pos hf_an hball_sub hbound X hX_norm
    have hfX : f X = S.field.value (Fin.append (Fin.append (Fin.append E H)
        (fun _ : Fin 1 => (if S.damped then 0 else x.2.2.1) + w)) x.2.2.2) := by
      change S.field.value (mixedFieldArgMap S state η X) = _
      rw [mixedFieldArgMap_point_eq]
    rw [hfX] at hsum
    have hsum_equiv := ((fastIndexEquiv S).symm.hasSum_iff).mpr hsum
    have hterm_eq (p : MixedFastIndex S × ℕ) :
        (complexProfileJet ((List.finRange n).flatMap (fun i =>
          List.replicate ((fastIndexEquiv S).invFun p i) i)) f 0 /
          ∏ i, (((fastIndexEquiv S).invFun p i).factorial : ℂ)) *
          ∏ i, X i ^ (fastIndexEquiv S).invFun p i =
        mixedEventCoefficient S p.1 p.2 x * fastMonomial (Fin.append E H) p.1 * w ^ p.2 := by
      rcases p with ⟨μ, j⟩
      change (complexProfileJet ((List.finRange n).flatMap (fun i =>
          List.replicate (Fin.append μ (fun _ => j) i) i)) f 0 /
          ∏ i : Fin n, ((Fin.append μ (fun _ => j) i).factorial : ℂ)) *
          ∏ i : Fin n, X i ^ (Fin.append μ (fun _ => j) i) = _
      have hcoef : complexProfileJet ((List.finRange n).flatMap (fun i =>
          List.replicate (Fin.append μ (fun _ => j) i) i)) f 0 /
          ∏ i : Fin n, ((Fin.append μ (fun _ => j) i).factorial : ℂ) =
          mixedEventCoefficient S μ j x := by
        rw [← mixed_profileTaylorCoefficient_zero]
        rfl
      have hmono : (∏ i : Fin n, X i ^ (Fin.append μ (fun _ => j) i)) =
          fastMonomial (Fin.append E H) μ * w ^ j :=
        prod_pow_eq_fastMonomial_mul_pow S E H w μ j
      rw [hcoef, hmono, mul_assoc]
    have hsum_pairs : HasSum (fun p : MixedFastIndex S × ℕ =>
        mixedEventCoefficient S p.1 p.2 x * fastMonomial (Fin.append E H) p.1 * w ^ p.2)
      (S.field.value (Fin.append (Fin.append (Fin.append E H)
        (fun _ : Fin 1 => (if S.damped then 0 else x.2.2.1) + w)) x.2.2.2)) := by
      refine hsum_equiv.congr_fun (fun p => ?_)
      exact (hterm_eq p).symm
    let T : Set (MixedFastIndex S × ℕ) := {p | IsMixedFast S p.1}
    have hsupp : Function.support (fun p : MixedFastIndex S × ℕ =>
        mixedEventCoefficient S p.1 p.2 x * fastMonomial (Fin.append E H) p.1 * w ^ p.2) ⊆ T := by
      intro p hp
      rw [Function.mem_support] at hp
      by_contra hnot
      have hnot_fast : ¬ IsMixedFast S p.1 := fun h => hnot h
      have hx_wide : x ∈ mixedCoefficientBox S S.profileRadius (S.stateRadius / 2) S.parameterRadius := by
        refine ⟨hx.1, hx.2.1, ?_, ?_⟩
        · have hst := hx.2.2.1
          linarith [hsr]
        · have hpar := hx.2.2.2
          linarith [S.parameterRadius_positive]
      have hzero := mixedEventCoefficient_eq_zero_of_not_fast S hx_wide p.1 hnot_fast p.2
      rw [hzero, zero_mul, zero_mul] at hp
      exact hp rfl
    have hsum_sub := (hasSum_subtype_iff_of_support_subset hsupp).mpr hsum_pairs
    have hfinal := ((mixedEventLabelEquiv S).symm.hasSum_iff).mpr hsum_sub
    exact hfinal

end Hilbert16.MixedLayers
