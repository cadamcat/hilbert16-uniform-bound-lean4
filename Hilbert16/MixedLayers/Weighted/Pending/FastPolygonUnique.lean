import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Weighted.Pending.FastFieldEstimates
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonSides
import Hilbert16.MixedLayers.Weighted.Pending.FastProfileBound
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Side by side (`i = 0, 1, 2`, equal initial values by the chaining clauses): both side functions solve
`z' = w F(γ(τ), z)` within `Icc 0 1` and stay in half the state disk, where `F(t, ·)` is Lipschitz with constant
`4 B r(τ)/(ρ_p ρ_s)` (`mixedFastField_estimates`; profiles bounded by `mixedComplexProfiles_norm_le` with the nonnegative fast time of
`mixedFastPolygonOK_sides`), plus the linear term `|W w|`; a bounded Lipschitz constant on `[0, 1]` suffices: Gronwall
(`ODE_solution_unique_of_mem_Icc_right`-type, with `HasDerivWithinAt` on `Icc 0 1`). Hence the sides agree, in particular the
endpoints. -/

/-- Along an admissible side the layer profiles have norm at most half the profile radius: the fast time is
nonnegative, so they do not grow beyond the amplitude of the outer box. -/
private theorem mixedFast_profile_norm_lt_half {S : MixedSpec} (h : S.damped = true)
    {L W t : ℂ} {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S)
    (ht : 0 ≤ (L * t).re) (ht' : 0 ≤ (L * (1 - t)).re) :
    ‖mixedComplexProfiles S.left L W t x.1‖ < S.profileRadius / 2 ∧
      ‖mixedComplexProfiles S.right L W (1 - t) x.2.1‖ < S.profileRadius / 2 := by
  have hx' := hx
  simp only [mixedFastOuterBox, mixedCoefficientBox, Set.mem_ofPred_eq] at hx'
  obtain ⟨hampL, hampR, -, -⟩ := hx'
  have hamp := mixedFastPassageAmplitude_le S
  have hpos := S.profileRadius_positive
  have hbig : 2 * mixedFastPassageAmplitude (mixedRoomData S) < S.profileRadius / 2 := by
    nlinarith
  constructor
  · calc
      ‖mixedComplexProfiles S.left L W t x.1‖
          ≤ ‖x.1‖ * Real.exp (-(S.fastLower * (L * t).re)) :=
            (mixedComplexProfiles_norm_le h L W t ht).1 x.1
      _ ≤ ‖x.1‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc
              Real.exp (-(S.fastLower * (L * t).re)) ≤ Real.exp 0 :=
                Real.exp_le_exp.mpr (by
                  have hfl : 0 ≤ S.fastLower := S.fastLower_positive.le
                  have := mul_nonneg hfl ht
                  linarith)
              _ = 1 := Real.exp_zero
      _ = ‖x.1‖ := mul_one _
      _ ≤ 2 * mixedFastPassageAmplitude (mixedRoomData S) := hampL.le
      _ < S.profileRadius / 2 := hbig
  · calc
      ‖mixedComplexProfiles S.right L W (1 - t) x.2.1‖
          ≤ ‖x.2.1‖ * Real.exp (-(S.fastLower * (L * (1 - t)).re)) :=
            (mixedComplexProfiles_norm_le h L W (1 - t) ht').2 x.2.1
      _ ≤ ‖x.2.1‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc
              Real.exp (-(S.fastLower * (L * (1 - t)).re)) ≤ Real.exp 0 :=
                Real.exp_le_exp.mpr (by
                  have hfl : 0 ≤ S.fastLower := S.fastLower_positive.le
                  have := mul_nonneg hfl ht'
                  linarith)
              _ = 1 := Real.exp_zero
      _ = ‖x.2.1‖ := mul_one _
      _ ≤ 2 * mixedFastPassageAmplitude (mixedRoomData S) := hampR.le
      _ < S.profileRadius / 2 := hbig

/-- On the open half state disk the complex field at fixed fast time is Lipschitz in the state with constant
`‖W‖ + 2‖L‖ B/ρ_s`, the sum of the homogeneous linear part and the field's state sensitivity. -/
private theorem mixedFastFieldC_lipschitz_halfDisk {S : MixedSpec} (h : S.damped = true)
    {L W t : ℂ} {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S)
    (ht : 0 ≤ (L * t).re) (ht' : 0 ≤ (L * (1 - t)).re)
    {z z' : ℂ} (hz : ‖z‖ < S.stateRadius / 2) (hz' : ‖z'‖ < S.stateRadius / 2) :
    ‖mixedFastFieldC S L W t z x - mixedFastFieldC S L W t z' x‖ ≤
      (‖W‖ + ‖L‖ * (2 * S.field.bound / S.stateRadius)) * ‖z - z'‖ := by
  obtain ⟨hE, hH⟩ := mixedFast_profile_norm_lt_half h hx ht ht'
  have hx' := hx
  simp only [mixedFastOuterBox, mixedCoefficientBox, Set.mem_ofPred_eq] at hx'
  obtain ⟨-, -, -, hη⟩ := hx'
  have hest := mixedFastField_estimates (S := S) h
    (r := S.profileRadius / 2) (half_pos S.profileRadius_positive) le_rfl
    (mixedComplexProfiles S.left L W t x.1)
    (mixedComplexProfiles S.right L W (1 - t) x.2.1) hE.le hH.le x.2.2.2 hη z z' hz hz'
  set φ : ℂ → ℂ := fun w => S.field.value (Fin.append (Fin.append (Fin.append
    (mixedComplexProfiles S.left L W t x.1)
    (mixedComplexProfiles S.right L W (1 - t) x.2.1)) (fun _ : Fin 1 => w)) x.2.2.2) with hφdef
  have hφ : ‖φ z - φ z'‖ ≤ (2 * S.field.bound / S.stateRadius) * ‖z - z'‖ := by
    have hcoef : 4 * S.field.bound * (S.profileRadius / 2) /
        (S.profileRadius * S.stateRadius) = 2 * S.field.bound / S.stateRadius := by
      have hρ : S.profileRadius ≠ 0 := S.profileRadius_positive.ne'
      have hσ : S.stateRadius ≠ 0 := S.stateRadius_positive.ne'
      field_simp
      ring
    have hlip := hest.2
    rw [hcoef] at hlip
    simpa [hφdef] using hlip
  have hfield : ∀ w : ℂ, mixedFastFieldC S L W t w x = -W * w + L * φ w := by
    intro w
    simp only [mixedFastFieldC, hφdef]
  have hdecomp : mixedFastFieldC S L W t z x - mixedFastFieldC S L W t z' x
      = -(W * (z - z')) + L * (φ z - φ z') := by
    rw [hfield z, hfield z']
    ring
  calc
    ‖mixedFastFieldC S L W t z x - mixedFastFieldC S L W t z' x‖
        = ‖-(W * (z - z')) + L * (φ z - φ z')‖ := by rw [hdecomp]
    _ ≤ ‖W * (z - z')‖ + ‖L * (φ z - φ z')‖ := by
          simpa using norm_add_le (-(W * (z - z'))) (L * (φ z - φ z'))
    _ = ‖W‖ * ‖z - z'‖ + ‖L‖ * ‖φ z - φ z'‖ := by simp
    _ ≤ ‖W‖ * ‖z - z'‖ + ‖L‖ * ((2 * S.field.bound / S.stateRadius) * ‖z - z'‖) := by
          gcongr
    _ = (‖W‖ + ‖L‖ * (2 * S.field.bound / S.stateRadius)) * ‖z - z'‖ := by ring

/-- Two solutions of the rescaled equation on one polygon side, with the same initial value and staying in the
open half state disk, agree at the endpoint: the rescaled field is Lipschitz there with a constant independent of
the side parameter. -/
private theorem mixedFast_side_unique {S : MixedSpec} (h : S.damped = true)
    {L W : ℂ} {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S)
    {σ : ℂ × ℂ} (hσ : MixedFastPolygonOK S L W σ) (i : Fin 3) {y y' : ℝ → ℂ}
    (h0 : y 0 = y' 0)
    (hy : ∀ τ ∈ Icc (0 : ℝ) 1, ‖y τ‖ < S.stateRadius / 2 ∧
      HasDerivWithinAt y ((mixedFastPolygonVertex L σ i.succ -
          mixedFastPolygonVertex L σ i.castSucc) *
        mixedFastFieldC S L W (mixedFastPolygonVertex L σ i.castSucc +
          (τ : ℂ) * (mixedFastPolygonVertex L σ i.succ -
            mixedFastPolygonVertex L σ i.castSucc)) (y τ) x) (Icc 0 1) τ)
    (hy' : ∀ τ ∈ Icc (0 : ℝ) 1, ‖y' τ‖ < S.stateRadius / 2 ∧
      HasDerivWithinAt y' ((mixedFastPolygonVertex L σ i.succ -
          mixedFastPolygonVertex L σ i.castSucc) *
        mixedFastFieldC S L W (mixedFastPolygonVertex L σ i.castSucc +
          (τ : ℂ) * (mixedFastPolygonVertex L σ i.succ -
            mixedFastPolygonVertex L σ i.castSucc)) (y' τ) x) (Icc 0 1) τ) :
    y 1 = y' 1 := by
  let v : ℝ → ℂ → ℂ := fun τ w =>
    (mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc) *
      mixedFastFieldC S L W (mixedFastPolygonVertex L σ i.castSucc +
        (τ : ℂ) * (mixedFastPolygonVertex L σ i.succ -
          mixedFastPolygonVertex L σ i.castSucc)) w x
  let K : NNReal := ⟨‖mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc‖ *
      (‖W‖ + ‖L‖ * (2 * S.field.bound / S.stateRadius)),
      mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _)
          (div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
            S.stateRadius_positive.le)))⟩
  have hLip : ∀ τ ∈ Ico (0 : ℝ) 1,
      LipschitzOnWith K (v τ) {z : ℂ | ‖z‖ < S.stateRadius / 2} := by
    intro τ hτ
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz z' hz'
    obtain ⟨ht, ht'⟩ := (mixedFastPolygonOK_sides hσ i).2.1 τ (Ico_subset_Icc_self hτ)
    have hb := mixedFastFieldC_lipschitz_halfDisk (W := W) h hx ht ht' hz hz'
    simp only [v, dist_eq_norm]
    calc
      ‖(mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc) *
          mixedFastFieldC S L W (mixedFastPolygonVertex L σ i.castSucc +
            (τ : ℂ) * (mixedFastPolygonVertex L σ i.succ -
              mixedFastPolygonVertex L σ i.castSucc)) z x -
        (mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc) *
          mixedFastFieldC S L W (mixedFastPolygonVertex L σ i.castSucc +
            (τ : ℂ) * (mixedFastPolygonVertex L σ i.succ -
              mixedFastPolygonVertex L σ i.castSucc)) z' x‖
          = ‖mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc‖ *
              ‖mixedFastFieldC S L W (mixedFastPolygonVertex L σ i.castSucc +
                (τ : ℂ) * (mixedFastPolygonVertex L σ i.succ -
                  mixedFastPolygonVertex L σ i.castSucc)) z x -
              mixedFastFieldC S L W (mixedFastPolygonVertex L σ i.castSucc +
                (τ : ℂ) * (mixedFastPolygonVertex L σ i.succ -
                  mixedFastPolygonVertex L σ i.castSucc)) z' x‖ := by
              rw [← mul_sub, norm_mul]
      _ ≤ ‖mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc‖ *
            ((‖W‖ + ‖L‖ * (2 * S.field.bound / S.stateRadius)) * ‖z - z'‖) :=
              mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (‖mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc‖ *
            (‖W‖ + ‖L‖ * (2 * S.field.bound / S.stateRadius))) * ‖z - z'‖ := by ring
  have hcont : ContinuousOn y (Icc (0 : ℝ) 1) := fun τ hτ => (hy τ hτ).2.continuousWithinAt
  have hcont' : ContinuousOn y' (Icc (0 : ℝ) 1) := fun τ hτ => (hy' τ hτ).2.continuousWithinAt
  have hderiv : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y (v τ (y τ)) (Ici τ) τ := by
    intro τ hτ
    have hd := (hy τ (Ico_subset_Icc_self hτ)).2
    have hmem : Icc (0 : ℝ) 1 ∈ nhdsWithin τ (Ici τ) := Icc_mem_nhdsGE_of_mem hτ
    simpa only [v] using hd.mono_of_mem_nhdsWithin hmem
  have hderiv' : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y' (v τ (y' τ)) (Ici τ) τ := by
    intro τ hτ
    have hd := (hy' τ (Ico_subset_Icc_self hτ)).2
    have hmem : Icc (0 : ℝ) 1 ∈ nhdsWithin τ (Ici τ) := Icc_mem_nhdsGE_of_mem hτ
    simpa only [v] using hd.mono_of_mem_nhdsWithin hmem
  have hEq := ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => {z : ℂ | ‖z‖ < S.stateRadius / 2}) (a := 0) (b := 1)
    hLip hcont hderiv (fun τ hτ => (hy τ (Ico_subset_Icc_self hτ)).1)
    hcont' hderiv' (fun τ hτ => (hy' τ (Ico_subset_Icc_self hτ)).1) h0
  exact hEq (by constructor <;> norm_num)

/-- Polygon solutions with the same configuration have the same endpoint. Source: `08-mixed.tex:292–297`. -/
theorem mixedFast_polygon_solution_unique {S : MixedSpec} (h : S.damped = true) {L W : ℂ}
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedFastOuterBox S) {σ : ℂ × ℂ} (hσ : MixedFastPolygonOK S L W σ)
    {z z' : Fin 3 → ℝ → ℂ} (hz : MixedFastPolygonSolution S L W x σ z)
    (hz' : MixedFastPolygonSolution S L W x σ z') : z 2 1 = z' 2 1 := by
  unfold MixedFastPolygonSolution at hz hz'
  rcases hz with ⟨hz0, hz1, hz2, hzs⟩
  rcases hz' with ⟨hz0', hz1', hz2', hzs'⟩
  have hs0 : z 0 1 = z' 0 1 :=
    mixedFast_side_unique h hx hσ 0 (by rw [hz0, hz0'])
      (fun τ hτ => hzs 0 τ hτ) (fun τ hτ => hzs' 0 τ hτ)
  have hs1 : z 1 1 = z' 1 1 :=
    mixedFast_side_unique h hx hσ 1 (by rw [hz1, hs0, ← hz1'])
      (fun τ hτ => hzs 1 τ hτ) (fun τ hτ => hzs' 1 τ hτ)
  have hs2 : z 2 1 = z' 2 1 :=
    mixedFast_side_unique h hx hσ 2 (by rw [hz2, hs1, ← hz2'])
      (fun τ hτ => hzs 2 τ hτ) (fun τ hτ => hzs' 2 τ hτ)
  exact hs2

end Hilbert16.MixedLayers
