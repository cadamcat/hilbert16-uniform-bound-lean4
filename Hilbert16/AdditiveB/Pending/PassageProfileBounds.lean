import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.PassageActionRoom
import Hilbert16.AdditiveB.Pending.PassagePathRegular
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
/-! # Profiles along the endpoint path of the residual passage -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (inverseAction inverseAction_spec inverseActionRoom complexAction)

private lemma passage_complexPow_norm {r : ℚ} {w c : ℂ} (hw : 0 < ‖w‖)
    (hc : 0 < ‖c‖) :
    ‖Complex.exp (((r : ℚ) : ℂ) * (Complex.log w - Complex.log c))‖ =
      (‖w‖ / ‖c‖) ^ (r : ℝ) := by
  have hre : ((((r : ℚ) : ℂ) * (Complex.log w - Complex.log c)).re) =
      (r : ℝ) * (Real.log ‖w‖ - Real.log ‖c‖) := by
    simp [Complex.mul_re, Complex.log_re]
  rw [Complex.norm_exp, hre, Real.rpow_def_of_pos (div_pos hw hc),
    Real.log_div hw.ne' hc.ne']
  congr 1
  ring

private lemma additiveBActionPath_continuous (M : ℝ) (q Q : ℂ) :
    Continuous (fun τ : ℝ => additiveBActionPath M q Q τ) := by
  let f₀ : ℝ → ℂ := fun τ => q + (smoothStep (3 * τ) : ℂ) *
    ((M : ℂ) * Complex.log Q)
  let f₁ : ℝ → ℂ := fun τ =>
    (q + (M : ℂ) * Complex.log Q) + (smoothStep (3 * τ - 1) : ℂ) *
      (Q - q - 2 * ((M : ℂ) * Complex.log Q))
  let f₂ : ℝ → ℂ := fun τ =>
    (Q - (M : ℂ) * Complex.log Q) + (smoothStep (3 * τ - 2) : ℂ) *
      ((M : ℂ) * Complex.log Q)
  have hf₀ : Continuous f₀ := by fun_prop [smoothStep]
  have hf₁ : Continuous f₁ := by fun_prop [smoothStep]
  have hf₂ : Continuous f₂ := by fun_prop [smoothStep]
  have hmid : Continuous (fun τ : ℝ => if τ ≤ 2 / 3 then f₁ τ else f₂ τ) := by
    rw [← continuousOn_univ]
    apply ContinuousOn.if
    · intro τ hτ
      change τ ∈ Set.univ ∩ frontier (Set.Iic (2 / 3 : ℝ)) at hτ
      rw [frontier_Iic] at hτ
      have hτ' : τ = (2 / 3 : ℝ) := Set.mem_singleton_iff.mp hτ.2
      subst τ
      simp [f₁, f₂, smoothStep]
      ring_nf
    · exact hf₁.continuousOn.mono (by intro τ hτ; exact Set.mem_univ τ)
    · exact hf₂.continuousOn.mono (by intro τ hτ; exact Set.mem_univ τ)
  have hpath : Continuous (fun τ : ℝ =>
      if τ ≤ 1 / 3 then f₀ τ else if τ ≤ 2 / 3 then f₁ τ else f₂ τ) := by
    rw [← continuousOn_univ]
    apply ContinuousOn.if
    · intro τ hτ
      change τ ∈ Set.univ ∩ frontier (Set.Iic (1 / 3 : ℝ)) at hτ
      rw [frontier_Iic] at hτ
      have hτ' : τ = (1 / 3 : ℝ) := Set.mem_singleton_iff.mp hτ.2
      subst τ
      have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
      simp only [if_pos hle]
      simp [f₀, f₁, smoothStep]
      ring_nf
    · exact hf₀.continuousOn.mono (by intro τ hτ; exact Set.mem_univ τ)
    · exact hmid.continuousOn.mono (by intro τ hτ; exact Set.mem_univ τ)
  simpa [additiveBActionPath, f₀, f₁, f₂] using hpath

private lemma additiveBActionPathDeriv_continuous (M : ℝ) (q Q : ℂ) :
    Continuous (fun τ : ℝ => additiveBActionPathDeriv M q Q τ) := by
  let g₀ : ℝ → ℂ := fun τ =>
    (3 * smoothStepDeriv (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q)
  let g₁ : ℝ → ℂ := fun τ =>
    (3 * smoothStepDeriv (3 * τ - 1) : ℂ) *
      (Q - q - 2 * ((M : ℂ) * Complex.log Q))
  let g₂ : ℝ → ℂ := fun τ =>
    (3 * smoothStepDeriv (3 * τ - 2) : ℂ) * ((M : ℂ) * Complex.log Q)
  have hg₀ : Continuous g₀ := by fun_prop [smoothStepDeriv]
  have hg₁ : Continuous g₁ := by fun_prop [smoothStepDeriv]
  have hg₂ : Continuous g₂ := by fun_prop [smoothStepDeriv]
  have hmid : Continuous (fun τ : ℝ => if τ ≤ 2 / 3 then g₁ τ else g₂ τ) := by
    rw [← continuousOn_univ]
    apply ContinuousOn.if
    · intro τ hτ
      change τ ∈ Set.univ ∩ frontier (Set.Iic (2 / 3 : ℝ)) at hτ
      rw [frontier_Iic] at hτ
      have hτ' : τ = (2 / 3 : ℝ) := Set.mem_singleton_iff.mp hτ.2
      subst τ
      norm_num [g₁, g₂, smoothStepDeriv]
    · exact hg₁.continuousOn.mono (by intro τ hτ; exact Set.mem_univ τ)
    · exact hg₂.continuousOn.mono (by intro τ hτ; exact Set.mem_univ τ)
  have hpath : Continuous (fun τ : ℝ =>
      if τ ≤ 1 / 3 then g₀ τ else if τ ≤ 2 / 3 then g₁ τ else g₂ τ) := by
    rw [← continuousOn_univ]
    apply ContinuousOn.if
    · intro τ hτ
      change τ ∈ Set.univ ∩ frontier (Set.Iic (1 / 3 : ℝ)) at hτ
      rw [frontier_Iic] at hτ
      have hτ' : τ = (1 / 3 : ℝ) := Set.mem_singleton_iff.mp hτ.2
      subst τ
      have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
      simp only [if_pos hle]
      norm_num [g₀, g₁, smoothStepDeriv]
    · exact hg₀.continuousOn.mono (by intro τ hτ; exact Set.mem_univ τ)
    · exact hmid.continuousOn.mono (by intro τ hτ; exact Set.mem_univ τ)
  simpa [additiveBActionPathDeriv, g₀, g₁, g₂] using hpath

private lemma passage_near_rightSlit {a w : ℂ} (ha : 0 < a.re)
    (hnear : ‖w - a‖ ≤ ‖a‖ / 64) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have hima : |a.im| ≤ ‖a‖ / 64 := by
      have h := Complex.abs_im_le_norm (a - w)
      rw [Complex.sub_im, him, sub_zero, norm_sub_rev] at h
      exact h.trans hnear
    have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_im a
      nlinarith
    have hre : ‖a‖ / 2 < a.re := by
      have himsq : a.im ^ 2 ≤ (‖a‖ / 64) ^ 2 := by
        rw [← sq_abs a.im]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hima
      nlinarith [hsq, sq_nonneg (‖a‖)]
    have hreal : |a.re - w.re| ≤ ‖a‖ / 64 := by
      have h := Complex.abs_re_le_norm (a - w)
      rw [Complex.sub_re, norm_sub_rev] at h
      exact h.trans hnear
    have hwre : 0 < w.re := by
      have hlow := (abs_le.mp hreal).2
      linarith
    exact hwre
  · exact Or.inr him

private lemma additiveBPassagePath_point_data {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (p.1, p.2.1, additiveBActionPath M p.1 p.2.2 τ) ∈ inverseActionRoom ∧
      ‖p.1‖ / 3 ≤ ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ ∧
      ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ ≤ 3 * ‖p.2.2‖ ∧
      complexAction p.1 p.2.1 (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) =
        additiveBActionPath M p.1 p.2.2 τ ∧
      ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
        18 * (‖p.2.2‖ + M * (Real.log ‖p.2.2‖ + 2)) := by
  rcases hp with ⟨hwide, hδ⟩
  have hgeom :
      (p.1, p.2.1, additiveBActionPath M p.1 p.2.2 τ) ∈ inverseActionRoom ∧
        ‖p.1‖ / 2 ≤ ‖additiveBActionPath M p.1 p.2.2 τ‖ ∧
        ‖additiveBActionPath M p.1 p.2.2 τ‖ ≤ 2 * ‖p.2.2‖ ∧
        0 ≤ (additiveBActionPath M p.1 p.2.2 τ - p.1).re ∧
        0 ≤ (p.2.2 - additiveBActionPath M p.1 p.2.2 τ).re ∧
        (1 / 3 ≤ τ → M * Real.log ‖p.2.2‖ ≤
          (additiveBActionPath M p.1 p.2.2 τ - p.1).re) ∧
        (τ ≤ 2 / 3 → M * Real.log ‖p.2.2‖ ≤
          (p.2.2 - additiveBActionPath M p.1 p.2.2 τ).re) ∧
        (τ ≤ 1 / 3 → (additiveBActionPath M p.1 p.2.2 τ - p.1).re =
          smoothStep (3 * τ) * (M * Real.log ‖p.2.2‖) ∧
          ‖additiveBActionPath M p.1 p.2.2 τ - p.1‖ ≤
            smoothStep (3 * τ) * (M * (Real.log ‖p.2.2‖ + 2))) ∧
        (2 / 3 ≤ τ → (p.2.2 - additiveBActionPath M p.1 p.2.2 τ).re =
          (1 - smoothStep (3 * τ - 2)) * (M * Real.log ‖p.2.2‖) ∧
          ‖p.2.2 - additiveBActionPath M p.1 p.2.2 τ‖ ≤
            (1 - smoothStep (3 * τ - 2)) * (M * (Real.log ‖p.2.2‖ + 2))) ∧
        ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ ≤
          9 * (‖p.2.2‖ + M * (Real.log ‖p.2.2‖ + 2)) := by
    rcases hwide with hroom | hroom
    · exact additiveBActionPath_room hθ hM hs hε0 hε hroom hδ hτ
    · exact additiveBActionPath_room hθ hM hs hε0 hε hroom hδ hτ
  rcases hgeom with ⟨hAroom, hAlo, hAhi, hAq, hQA, hfrom, hto, hfirst, hlast, hAderiv⟩
  let A := additiveBActionPath M p.1 p.2.2 τ
  let w := additiveBPassagePath M p.1 p.2.1 p.2.2 τ
  have hqre : 0 < p.1.re := by
    rcases hwide with hroom | hroom
    · change θ < p.1.re ∧ 3 * ‖p.1‖ < ‖p.2.2‖ ∧
        s * Real.log ‖p.2.2‖ < (p.2.2 - p.1).re ∧ _ ∧ _ at hroom
      exact lt_trans (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hθ) hroom.1
    · change θ < p.1.re ∧ 3 * ‖p.1‖ < ‖p.2.2‖ ∧
        s * Real.log ‖p.2.2‖ < (p.2.2 - p.1).re ∧ _ ∧ _ at hroom
      exact lt_trans (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hθ) hroom.1
  have hAre : 0 < A.re := by
    have : 0 ≤ (A - p.1).re := by simpa [A] using hAq
    rw [Complex.sub_re] at this
    linarith
  have hnear16 : ‖w - A‖ ≤ 16 * ‖p.2.1‖ * ‖A‖ := by
    have hspecific := (inverseAction_spec.2 (p.1, p.2.1, A) hAroom).2.1
    simpa [w, A, additiveBPassagePath] using hspecific
  have hnear : ‖w - A‖ ≤ ‖A‖ / 64 := by
    calc
      ‖w - A‖ ≤ 16 * ‖p.2.1‖ * ‖A‖ := hnear16
      _ ≤ 16 * (1 / 1024) * ‖A‖ := by
        have hδ' : ‖p.2.1‖ ≤ 1 / 1024 := le_of_lt hδ
        have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hδ' hA0]
      _ = ‖A‖ / 64 := by ring
  have hAlo' : ‖p.1‖ / 2 ≤ ‖A‖ := by simpa [A] using hAlo
  have hAhi' : ‖A‖ ≤ 2 * ‖p.2.2‖ := by simpa [A] using hAhi
  have hwlo : ‖p.1‖ / 3 ≤ ‖w‖ := by
    have htri := norm_sub_norm_le A w
    rw [norm_sub_rev] at htri
    nlinarith [hAlo', hnear, htri, norm_nonneg p.1]
  have hwhi : ‖w‖ ≤ 3 * ‖p.2.2‖ := by
    have htri := norm_sub_norm_le w A
    nlinarith [hAhi', hnear, htri, norm_nonneg p.2.2]
  have hceq : complexAction p.1 p.2.1 w = A := by
    have heq := (inverseAction_spec.2 (p.1, p.2.1, A) hAroom).1
    simpa [w, A, additiveBPassagePath, complexAction] using heq
  have hwpos : 0 < ‖w‖ := by
    have hq : 0 < ‖p.1‖ := lt_of_lt_of_le hqre (Complex.re_le_norm _)
    linarith
  have hratio : ‖p.1‖ / ‖w‖ ≤ 3 := by
    rw [div_le_iff₀ hwpos]
    nlinarith [hwlo]
  have hz : ‖p.2.1 * p.1 / w‖ ≤ 3 / 1024 := by
    rw [Complex.norm_div, Complex.norm_mul]
    have hδ' : ‖p.2.1‖ ≤ 1 / 1024 := le_of_lt hδ
    calc
      ‖p.2.1‖ * ‖p.1‖ / ‖w‖ = ‖p.2.1‖ * (‖p.1‖ / ‖w‖) := by ring
      _ ≤ (1 / 1024) * 3 := by
        exact mul_le_mul hδ' hratio (by positivity) (by norm_num)
      _ = 3 / 1024 := by ring
  have hden : 1 / 2 ≤ ‖1 + p.2.1 * p.1 / w‖ := by
    have hsum := norm_add_le (1 + p.2.1 * p.1 / w) (-(p.2.1 * p.1 / w))
    have heq : (1 + p.2.1 * p.1 / w) + (-(p.2.1 * p.1 / w)) = (1 : ℂ) := by ring
    rw [heq, norm_one, norm_neg] at hsum
    nlinarith [hz]
  have hspeed : ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
      18 * (‖p.2.2‖ + M * (Real.log ‖p.2.2‖ + 2)) := by
    rw [additiveBPassagePathDeriv, Complex.norm_div]
    calc
      ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ /
          ‖1 + p.2.1 * p.1 / w‖ ≤
        ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
      _ = 2 * ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ := by ring
      _ ≤ 18 * (‖p.2.2‖ + M * (Real.log ‖p.2.2‖ + 2)) := by
        nlinarith [hAderiv]
  exact ⟨by simpa [A] using hAroom, hwlo, hwhi, by simpa [A] using hceq,
    by simpa [w] using hspeed⟩

private def passageSlowConstant (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.slow.count, (3 : ℝ) ^ |((D.slow.exponent j : ℚ) : ℝ)|

private lemma passageSlowConstant_pos (D : AdditiveBRoomData) :
    0 < passageSlowConstant D := by
  unfold passageSlowConstant
  positivity

private lemma passageSlowProfiles_le (S : AdditiveBSpec) {θ s ε : ℝ}
    (hθ : 3 ≤ θ) (hs : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (χ : ComplexSpace S.slow.count) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖passageSlowProfiles S p.1 p.2.2
      (additiveBPassagePath (passageMargin (additiveBRoomData S))
        p.1 p.2.1 p.2.2 τ) χ‖ ≤
      passageSlowConstant (additiveBRoomData S) * ‖χ‖ := by
  let D := additiveBRoomData S
  let M := passageMargin D
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let w := additiveBPassagePath M q δ Q τ
  have hM : 1 ≤ M := by
    have hleft : 0 ≤ ∑ j : Fin D.left.count, |((D.leftPower j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hright : 0 ≤ ∑ j : Fin D.right.count, |((D.rightPower j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M, passageMargin]
    linarith
  have hpath := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
  have hwlo : ‖q‖ / 3 ≤ ‖w‖ := by simpa [q, w, M] using hpath.2.1
  have hwhi : ‖w‖ ≤ 3 * ‖Q‖ := by simpa [Q, w, M] using hpath.2.2.1
  have hqpos : 0 < ‖q‖ := by
    rcases hp with ⟨hwide, -⟩
    rcases hwide with hroom | hroom
    · change θ < q.re ∧ _ at hroom
      have hq : 0 < q.re := lt_trans (by norm_num : (0 : ℝ) < 3) (lt_of_le_of_lt hθ hroom.1)
      exact lt_of_lt_of_le hq (Complex.re_le_norm _)
    · change θ < q.re ∧ _ at hroom
      have hq : 0 < q.re := lt_trans (by norm_num : (0 : ℝ) < 3) (lt_of_le_of_lt hθ hroom.1)
      exact lt_of_lt_of_le hq (Complex.re_le_norm _)
  have hQpos : 0 < ‖Q‖ := by
    rcases hp with ⟨hwide, -⟩
    rcases hwide with hroom | hroom
    · change θ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧ _ at hroom
      exact lt_trans (by positivity : (0 : ℝ) < 3 * ‖q‖) hroom.2.1
    · change θ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧ _ at hroom
      exact lt_trans (by positivity : (0 : ℝ) < 3 * ‖q‖) hroom.2.1
  have hwpos : 0 < ‖w‖ := by nlinarith [hwlo]
  have hfactor_nonneg : 0 ≤ passageSlowConstant D := (passageSlowConstant_pos D).le
  have hfactor_slot (j : Fin S.slow.count) :
      (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤ passageSlowConstant D := by
    unfold passageSlowConstant
    dsimp [D, additiveBRoomData]
    have hsum := Finset.single_le_sum
      (f := fun i : Fin S.slow.count =>
        (3 : ℝ) ^ |((S.slow.exponent i : ℚ) : ℝ)|)
      (fun i hi => by positivity) (Finset.mem_univ j)
    exact le_trans hsum (le_add_of_nonneg_left (by norm_num : 0 ≤ (1 : ℝ)))
  have hslot (j : Fin S.slow.count) :
      ‖passageSlowProfiles S q Q w χ j‖ ≤
        ‖χ‖ * (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
    let r : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
    have hrne : r ≠ 0 := by
      dsimp [r]
      exact_mod_cast S.slow.nonzero j
    have hnorm (c : ℂ) (hc : 0 < ‖c‖) :
        ‖χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
          (Complex.log w - Complex.log c))‖ =
          ‖χ j‖ * (‖w‖ / ‖c‖) ^ r := by
      rw [norm_mul, passage_complexPow_norm hwpos hc]
    by_cases hneg : S.slow.exponent j < 0
    · have hr : r < 0 := by dsimp [r]; exact_mod_cast hneg
      have hratio_pos : 0 < ‖w‖ / ‖q‖ := div_pos hwpos hqpos
      have hratio_low : (1 / 3 : ℝ) ≤ ‖w‖ / ‖q‖ := by
        rw [le_div_iff₀ hqpos]
        nlinarith [hwlo]
      have hpow : (‖w‖ / ‖q‖) ^ r ≤ (3 : ℝ) ^ |r| := by
        calc
          (‖w‖ / ‖q‖) ^ r ≤ (1 / 3 : ℝ) ^ r :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hratio_low hr.le
          _ = (3 : ℝ) ^ |r| := by
            rw [abs_of_neg hr, Real.rpow_def_of_pos (by norm_num : 0 < (1 / 3 : ℝ)),
              Real.rpow_def_of_pos (by norm_num : 0 < (3 : ℝ)),
              Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
              Real.log_one]
            congr 1
            ring
      have hprof := hnorm q hqpos
      have hprof' : ‖χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
          (Complex.log w - Complex.log q))‖ = ‖χ j‖ * (‖w‖ / ‖q‖) ^ r := hprof
      have hprofile : passageSlowProfiles S q Q w χ j =
          χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
            (Complex.log w - Complex.log q)) := by
        simp [passageSlowProfiles, hneg]
      rw [hprofile, hprof']
      calc
        ‖χ j‖ * (‖w‖ / ‖q‖) ^ r ≤ ‖χ j‖ * (3 : ℝ) ^ |r| :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ ‖χ‖ * (3 : ℝ) ^ |r| :=
          mul_le_mul_of_nonneg_right (norm_le_pi_norm χ j)
            (Real.rpow_nonneg (by norm_num : 0 ≤ (3 : ℝ)) _)
    · have hrposQ : 0 < S.slow.exponent j := by
        rcases lt_or_gt_of_ne (S.slow.nonzero j) with h | h
        · exact False.elim (hneg h)
        · exact h
      have hr : 0 < r := by dsimp [r]; exact_mod_cast hrposQ
      have hratio_pos : 0 < ‖w‖ / ‖Q‖ := div_pos hwpos hQpos
      have hratio_high : ‖w‖ / ‖Q‖ ≤ 3 := by
        rw [div_le_iff₀ hQpos]
        nlinarith [hwhi]
      have hpow : (‖w‖ / ‖Q‖) ^ r ≤ (3 : ℝ) ^ |r| := by
        calc
          (‖w‖ / ‖Q‖) ^ r ≤ (3 : ℝ) ^ r := Real.rpow_le_rpow hratio_pos.le hratio_high hr.le
          _ = (3 : ℝ) ^ |r| := by rw [abs_of_pos hr]
      have hprof := hnorm Q hQpos
      have hprof' : ‖χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
          (Complex.log w - Complex.log Q))‖ = ‖χ j‖ * (‖w‖ / ‖Q‖) ^ r := hprof
      have hprofile : passageSlowProfiles S q Q w χ j =
          χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
            (Complex.log w - Complex.log Q)) := by
        simp [passageSlowProfiles, hneg]
      rw [hprofile, hprof']
      calc
        ‖χ j‖ * (‖w‖ / ‖Q‖) ^ r ≤ ‖χ j‖ * (3 : ℝ) ^ |r| :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ ‖χ‖ * (3 : ℝ) ^ |r| :=
          mul_le_mul_of_nonneg_right (norm_le_pi_norm χ j)
            (Real.rpow_nonneg (by norm_num : 0 ≤ (3 : ℝ)) _)
  have hbound_nonneg : 0 ≤ passageSlowConstant D * ‖χ‖ :=
    mul_nonneg hfactor_nonneg (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hbound_nonneg]
  intro j
  have hslot' := hslot j
  calc
    ‖passageSlowProfiles S q Q w χ j‖ ≤ ‖χ‖ * (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| := hslot'
    _ ≤ passageSlowConstant D * ‖χ‖ := by
      calc
        ‖χ‖ * (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| =
            (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| * ‖χ‖ := by ring
        _ ≤ passageSlowConstant D * ‖χ‖ :=
          mul_le_mul_of_nonneg_right (hfactor_slot j) (norm_nonneg _)

private def passagePolynomialFactor (b : ℝ) : ℝ :=
  let n := Nat.ceil b + 1
  (2 : ℝ) ^ n * (1 + (2 * (n : ℝ)) ^ n)

private lemma passage_rpow_exp_half_bound {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    (1 + u) ^ b * Real.exp (-u) ≤
      passagePolynomialFactor b * Real.exp (-u / 2) := by
  let n : ℕ := Nat.ceil b + 1
  have hn : b ≤ (n : ℝ) := by
    dsimp [n]
    have h := Nat.le_ceil b
    exact h.trans (by norm_num)
  have hbase : 1 ≤ 1 + u := by linarith
  have hrpow : (1 + u) ^ b ≤ (1 + u) ^ n := by
    have h := Real.rpow_le_rpow_of_exponent_le hbase hn
    simpa [Real.rpow_natCast] using h
  have hmax : 1 + u ≤ 2 * max 1 u := by
    have h1 := le_max_left (1 : ℝ) u
    have h2 := le_max_right (1 : ℝ) u
    nlinarith
  have hmaxpow : max 1 u ^ n ≤ 1 + u ^ n := by
    by_cases hu1 : u ≤ 1
    · rw [max_eq_left hu1, one_pow]
      exact le_add_of_nonneg_right (pow_nonneg hu n)
    · have hu1' : 1 ≤ u := le_of_not_ge hu1
      rw [max_eq_right hu1']
      exact le_add_of_nonneg_left (by norm_num)
  have hpoly : (1 + u) ^ n ≤ (2 : ℝ) ^ n * (1 + u ^ n) := by
    calc
      (1 + u) ^ n ≤ (2 * max 1 u) ^ n := by gcongr
      _ = 2 ^ n * (max 1 u) ^ n := by rw [mul_pow]
      _ ≤ 2 ^ n * (1 + u ^ n) :=
        mul_le_mul_of_nonneg_left hmaxpow (by positivity)
  let z : ℝ := u / (2 * (n : ℝ))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hexp : (Real.exp 1 * z) ^ n ≤ (Real.exp z) ^ n := by
    gcongr
    exact Real.exp_one_mul_le_exp
  have hexp1 : 1 ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp1pow : 1 ≤ Real.exp 1 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          1 = 1 * 1 := by ring
          _ ≤ Real.exp 1 ^ n * Real.exp 1 :=
            mul_le_mul ih hexp1 (by positivity) (by positivity)
          _ = Real.exp 1 ^ (n + 1) := by rw [pow_succ]
  have hzpow : z ^ n ≤ Real.exp (u / 2) := by
    calc
      z ^ n = 1 * z ^ n := by ring
      _ ≤ (Real.exp 1) ^ n * z ^ n :=
        mul_le_mul_of_nonneg_right hexp1pow (pow_nonneg hz n)
      _ = (Real.exp 1 * z) ^ n := by rw [mul_pow]
      _ ≤ (Real.exp z) ^ n := hexp
      _ = Real.exp (u / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [z]
        push_cast
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (Nat.ceil b)]
  have hden : 0 < (2 * (n : ℝ)) ^ n := by positivity
  have hzpow' : u ^ n / (2 * (n : ℝ)) ^ n ≤ Real.exp (u / 2) := by
    simpa [z, div_pow] using hzpow
  have hu_pow : u ^ n ≤ (2 * (n : ℝ)) ^ n * Real.exp (u / 2) := by
    have h := (div_le_iff₀ hden).mp hzpow'
    simpa [mul_comm] using h
  have hexpneg : Real.exp (-u / 2) ≤ 1 := by
    calc
      Real.exp (-u / 2) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := by simp
  have hu_pow_exp : u ^ n * Real.exp (-u / 2) ≤ (2 * (n : ℝ)) ^ n := by
    calc
      u ^ n * Real.exp (-u / 2) ≤
          ((2 * (n : ℝ)) ^ n * Real.exp (u / 2)) * Real.exp (-u / 2) :=
        mul_le_mul_of_nonneg_right hu_pow (Real.exp_nonneg _)
      _ = (2 * (n : ℝ)) ^ n := by
        calc
          ((2 * (n : ℝ)) ^ n * Real.exp (u / 2)) * Real.exp (-u / 2) =
              (2 * (n : ℝ)) ^ n * (Real.exp (u / 2) * Real.exp (-u / 2)) := by ring
          _ = (2 * (n : ℝ)) ^ n := by
            rw [← Real.exp_add]
            have hs : u / 2 + -u / 2 = 0 := by ring
            rw [hs, Real.exp_zero, mul_one]
  have hpolyexp : (1 + u) ^ b * Real.exp (-u / 2) ≤
      (2 : ℝ) ^ n * (1 + (2 * (n : ℝ)) ^ n) := by
    calc
      (1 + u) ^ b * Real.exp (-u / 2) ≤
          (1 + u) ^ n * Real.exp (-u / 2) :=
        mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
      _ ≤ (2 : ℝ) ^ n * (1 + u ^ n) * Real.exp (-u / 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ = (2 : ℝ) ^ n *
          (Real.exp (-u / 2) + u ^ n * Real.exp (-u / 2)) := by ring
      _ ≤ (2 : ℝ) ^ n * (1 + (2 * (n : ℝ)) ^ n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
  have hexp_split : Real.exp (-u) = Real.exp (-u / 2) * Real.exp (-u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (1 + u) ^ b * Real.exp (-u) =
        ((1 + u) ^ b * Real.exp (-u / 2)) * Real.exp (-u / 2) := by rw [hexp_split]; ring
    _ ≤
        ((2 : ℝ) ^ n * (1 + (2 * (n : ℝ)) ^ n)) * Real.exp (-u / 2) :=
      mul_le_mul_of_nonneg_right hpolyexp (Real.exp_nonneg _)
    _ = passagePolynomialFactor b * Real.exp (-u / 2) := by
      simp [passagePolynomialFactor, n]

private def passageFastPowerFactor (M : ℝ) (r : ℚ) : ℝ :=
  let b := |((r : ℚ) : ℝ)|
  (8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b

private def passageFastProfileFactor (D : AdditiveBRoomData) : ℝ :=
  let M := passageMargin D
  1 + (∑ j : Fin D.left.count, passageFastPowerFactor M (D.leftPower j)) +
    ∑ j : Fin D.right.count, passageFastPowerFactor M (D.rightPower j)

private def passageFastConstant (D : AdditiveBRoomData) : ℝ :=
  64 * (1 + passageMargin D) * passageFastProfileFactor D

private lemma passageFastProfileFactor_pos (D : AdditiveBRoomData) :
    0 < passageFastProfileFactor D := by
  let M := passageMargin D
  have hM : 0 < M := by
    dsimp [M, passageMargin]
    positivity
  have hleft : 0 ≤ ∑ j : Fin D.left.count, passageFastPowerFactor M (D.leftPower j) :=
    Finset.sum_nonneg fun j _ => by
      unfold passageFastPowerFactor passagePolynomialFactor
      positivity
  have hright : 0 ≤ ∑ j : Fin D.right.count, passageFastPowerFactor M (D.rightPower j) :=
    Finset.sum_nonneg fun j _ => by
      unfold passageFastPowerFactor passagePolynomialFactor
      positivity
  dsimp [passageFastProfileFactor, M]
  linarith

private lemma passageFastConstant_pos (D : AdditiveBRoomData) :
    0 < passageFastConstant D := by
  unfold passageFastConstant
  have hM : 0 ≤ passageMargin D := by
    unfold passageMargin
    positivity
  have hP := passageFastProfileFactor_pos D
  positivity

private lemma passageMargin_one_le (D : AdditiveBRoomData) :
    1 ≤ passageMargin D := by
  have hleft : 0 ≤ ∑ j : Fin D.left.count, |((D.leftPower j : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hright : 0 ≤ ∑ j : Fin D.right.count, |((D.rightPower j : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold passageMargin
  linarith

private lemma passageFastPowerFactor_nonneg (M : ℝ) (r : ℚ) (hM : 0 ≤ M) :
    0 ≤ passageFastPowerFactor M r := by
  unfold passageFastPowerFactor passagePolynomialFactor
  positivity

private lemma passageFastPowerFactor_ge_three (M : ℝ) (r : ℚ) (hM : 1 ≤ M) :
    (3 : ℝ) ^ |((r : ℚ) : ℝ)| ≤ passageFastPowerFactor M r := by
  unfold passageFastPowerFactor
  have hb : 0 ≤ |((r : ℚ) : ℝ)| := abs_nonneg _
  have hbase : (3 : ℝ) ≤ 8 * M := by nlinarith
  have htail : 0 ≤ (2 : ℝ) ^ |((r : ℚ) : ℝ)| *
      passagePolynomialFactor |((r : ℚ) : ℝ)| := by
    apply mul_nonneg
    · exact Real.rpow_nonneg (by norm_num) _
    · unfold passagePolynomialFactor
      positivity
  exact le_trans (Real.rpow_le_rpow (by norm_num) hbase hb)
    (le_add_of_nonneg_right htail)

private lemma passageFastPowerFactor_le_left (D : AdditiveBRoomData)
    (j : Fin D.left.count) :
    passageFastPowerFactor (passageMargin D) (D.leftPower j) ≤
      passageFastProfileFactor D := by
  let M := passageMargin D
  have hM : 1 ≤ M := by exact passageMargin_one_le D
  have hsum : passageFastPowerFactor M (D.leftPower j) ≤
      ∑ i : Fin D.left.count, passageFastPowerFactor M (D.leftPower i) := by
    exact Finset.single_le_sum (fun i hi =>
      passageFastPowerFactor_nonneg M (D.leftPower i) (by linarith)) (Finset.mem_univ j)
  have hright : 0 ≤ ∑ i : Fin D.right.count,
      passageFastPowerFactor M (D.rightPower i) :=
    Finset.sum_nonneg fun i hi =>
      passageFastPowerFactor_nonneg M (D.rightPower i) (by linarith)
  dsimp [passageFastProfileFactor, M]
  linarith

private lemma passageFastPowerFactor_le_right (D : AdditiveBRoomData)
    (j : Fin D.right.count) :
    passageFastPowerFactor (passageMargin D) (D.rightPower j) ≤
      passageFastProfileFactor D := by
  let M := passageMargin D
  have hM : 1 ≤ M := by exact passageMargin_one_le D
  have hsum : passageFastPowerFactor M (D.rightPower j) ≤
      ∑ i : Fin D.right.count, passageFastPowerFactor M (D.rightPower i) := by
    exact Finset.single_le_sum (fun i hi =>
      passageFastPowerFactor_nonneg M (D.rightPower i) (by linarith)) (Finset.mem_univ j)
  have hleft : 0 ≤ ∑ i : Fin D.left.count,
      passageFastPowerFactor M (D.leftPower i) :=
    Finset.sum_nonneg fun i hi =>
      passageFastPowerFactor_nonneg M (D.leftPower i) (by linarith)
  dsimp [passageFastProfileFactor, M]
  linarith

private lemma passageMargin_ge_left_power (D : AdditiveBRoomData)
    (j : Fin D.left.count) :
    |((D.leftPower j : ℚ) : ℝ)| + 2 ≤ passageMargin D := by
  have hsum : |((D.leftPower j : ℚ) : ℝ)| ≤
      ∑ i : Fin D.left.count, |((D.leftPower i : ℚ) : ℝ)| :=
    Finset.single_le_sum (f := fun i : Fin D.left.count =>
      |((D.leftPower i : ℚ) : ℝ)|) (fun i hi => abs_nonneg _) (Finset.mem_univ j)
  have hright : 0 ≤ ∑ i : Fin D.right.count, |((D.rightPower i : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold passageMargin
  linarith

private lemma passageMargin_ge_right_power (D : AdditiveBRoomData)
    (j : Fin D.right.count) :
    |((D.rightPower j : ℚ) : ℝ)| + 2 ≤ passageMargin D := by
  have hsum : |((D.rightPower j : ℚ) : ℝ)| ≤
      ∑ i : Fin D.right.count, |((D.rightPower i : ℚ) : ℝ)| :=
    Finset.single_le_sum (f := fun i : Fin D.right.count =>
      |((D.rightPower i : ℚ) : ℝ)|) (fun i hi => abs_nonneg _) (Finset.mem_univ j)
  have hleft : 0 ≤ ∑ i : Fin D.left.count, |((D.leftPower i : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold passageMargin
  linarith

private lemma passage_smoothStep_hasDerivAt (x : ℝ) :
    HasDerivAt smoothStep (smoothStepDeriv x) x := by
  change HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) (6 * x * (1 - x)) x
  have h₂ : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (3 : ℝ) using 1
    · funext t
      rfl
    · simpa [id_eq] using (show 6 * x = 3 * (2 * x) by ring)
  have h₃ : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (6 * x ^ 2) x := by
    convert ((hasDerivAt_id x).pow 3).const_mul (2 : ℝ) using 1
    · funext t
      rfl
    · simpa [id_eq] using (show 6 * x ^ 2 = 2 * (3 * x ^ 2) by ring)
  convert h₂.sub h₃ using 1 <;> ring

private lemma passage_scaledSmoothStep_hasDerivAt (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c * smoothStep (3 * t))
      (c * (3 * smoothStepDeriv (3 * x))) x := by
  have hinner : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
    convert (hasDerivAt_id x).const_mul (3 : ℝ) using 1
    · funext t
      rfl
    · norm_num
  have hcomp := (passage_smoothStep_hasDerivAt (3 * x)).comp x hinner
  convert hcomp.const_mul c using 1
  · funext t
    simp only [Function.comp_apply]
  · ring

private lemma passage_scaledTail_hasDerivAt (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c * (1 - smoothStep (3 * t - 2)))
      (-c * (3 * smoothStepDeriv (3 * x - 2))) x := by
  have hinner : HasDerivAt (fun t : ℝ => 3 * t - 2) 3 x := by
    convert ((hasDerivAt_id x).const_mul (3 : ℝ)).sub_const (2 : ℝ) using 1
    · funext t
      rfl
    · ring
  have hcomp := (passage_smoothStep_hasDerivAt (3 * x - 2)).comp x hinner
  have htail : HasDerivAt (fun t : ℝ => 1 - smoothStep (3 * t - 2))
      (-(3 * smoothStepDeriv (3 * x - 2))) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub hcomp using 1
    · funext t
      rfl
    · ring
  convert htail.const_mul c using 1 <;> ring

private lemma passage_interval_comp_mul_deriv {a b : ℝ} {f g g' : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) :
    ∫ x in a..b, f (g x) * g' x = ∫ u in g a..g b, f u := by
  let F : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, f u
  have hF : ∀ x, HasDerivAt F (f x) x := by
    intro x
    dsimp [F]
    exact intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 x)
      (hf.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hf.continuousAt
  have hcomp : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => F (g x)) (g' x * f (g x)) x := by
    intro x hx
    convert (hF (g x)).comp x (hderiv x hx) using 1
    · funext t
      rfl
    · ring
  have hcont : Continuous (fun x : ℝ => g' x * f (g x)) := hg'.mul (hf.comp hg)
  have hint : IntervalIntegrable (fun x : ℝ => g' x * f (g x))
      MeasureTheory.volume a b := hcont.intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 (g a))
    (hf.intervalIntegrable (μ := MeasureTheory.volume) (g a) (g b))
  have haddF : F (g a) + ∫ u in g a..g b, f u = F (g b) := by
    simpa [F] using hadd
  have hcongr : EqOn (fun x : ℝ => f (g x) * g' x)
      (fun x => g' x * f (g x)) (Set.uIcc a b) := by
    intro x hx
    ring
  calc
    ∫ x in a..b, f (g x) * g' x = ∫ x in a..b, g' x * f (g x) :=
      intervalIntegral.integral_congr (μ := MeasureTheory.volume) hcongr
    _ = F (g b) - F (g a) := hFTC
    _ = ∫ u in g a..g b, f u := by linarith

private lemma passage_integral_affine {a b A c : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ τ in a..b, A * f τ + c =
      A * (∫ τ in a..b, f τ) + (b - a) * c := by
  have hleft : IntervalIntegrable (fun τ : ℝ => A * f τ)
      MeasureTheory.volume a b := (continuous_const.mul hf).intervalIntegrable a b
  have hright : IntervalIntegrable (fun _ : ℝ => c)
      MeasureTheory.volume a b := continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add hleft hright]
  simp [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]

private lemma passage_integral_exp_half_le (C : ℝ) (hC : 0 ≤ C) :
    ∫ u in (0 : ℝ)..C, Real.exp (-u / 2) ≤ 2 := by
  have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ => -2 * Real.exp (-t / 2))
      (Real.exp (-x / 2)) x := by
    have hlin : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) x := by
      convert ((hasDerivAt_id x).neg).div_const (2 : ℝ) using 1
      · funext t
        change (-t) / 2 = (-t) / 2
        rfl
    have h := (Real.hasDerivAt_exp (-x / 2)).comp x hlin
    convert h.const_mul (-2 : ℝ) using 1
    · funext t
      simp only [Function.comp_apply]
    · ring
  have hf : Continuous (fun u : ℝ => Real.exp (-u / 2)) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hf.intervalIntegrable 0 C)
  rw [hFTC]
  norm_num
  have hnonneg : 0 ≤ Real.exp (-C / 2) := Real.exp_nonneg _
  nlinarith

private lemma passage_tail_integral_exp_half_le (C : ℝ) (hC : 0 ≤ C) :
    ∫ τ in (2 / 3 : ℝ)..1,
      Real.exp (-(C * (1 - smoothStep (3 * τ - 2))) / 2) *
        (C * (3 * smoothStepDeriv (3 * τ - 2))) ≤ 2 := by
  let g : ℝ → ℝ := fun τ => C * (1 - smoothStep (3 * τ - 2))
  let g' : ℝ → ℝ := fun τ => -C * (3 * smoothStepDeriv (3 * τ - 2))
  have hf : Continuous (fun u : ℝ => Real.exp (-u / 2)) := by fun_prop
  have hg : Continuous (fun τ : ℝ => C * (1 - smoothStep (3 * τ - 2))) := by
    fun_prop [smoothStep]
  have hg' : Continuous (fun τ : ℝ =>
      -C * (3 * smoothStepDeriv (3 * τ - 2))) := by fun_prop [smoothStepDeriv]
  have hderiv : ∀ τ ∈ Set.uIcc (2 / 3 : ℝ) 1, HasDerivAt g (g' τ) τ := by
    intro τ hτ
    exact passage_scaledTail_hasDerivAt C τ
  have hsub := passage_interval_comp_mul_deriv
    (f := fun u : ℝ => Real.exp (-u / 2))
    (g := fun τ : ℝ => C * (1 - smoothStep (3 * τ - 2)))
    (g' := fun τ : ℝ => -C * (3 * smoothStepDeriv (3 * τ - 2)))
    hf hg hg' hderiv
  have hchange : (∫ τ in (2 / 3 : ℝ)..1,
      Real.exp (-(g τ) / 2) * (-g' τ)) =
      ∫ u in (0 : ℝ)..C, Real.exp (-u / 2) := by
    calc
      (∫ τ in (2 / 3 : ℝ)..1, Real.exp (-(g τ) / 2) * (-g' τ)) =
          -(∫ τ in (2 / 3 : ℝ)..1, Real.exp (-(g τ) / 2) * g' τ) := by
            have hfun : (fun τ : ℝ =>
                Real.exp (-(g τ) / 2) * (-g' τ)) =
                fun τ => -(Real.exp (-(g τ) / 2) * g' τ) := by
              funext τ
              ring
            rw [hfun, intervalIntegral.integral_neg]
      _ = -(∫ u in g (2 / 3)..g 1, Real.exp (-u / 2)) := by
        rw [hsub]
      _ = ∫ u in (0 : ℝ)..C, Real.exp (-u / 2) := by
        have hstart : g (2 / 3) = C := by norm_num [g, smoothStep]
        have hend : g 1 = 0 := by norm_num [g, smoothStep]
        rw [hstart, hend, intervalIntegral.integral_symm]
        simp
  have hbound : (∫ τ in (2 / 3 : ℝ)..1,
      Real.exp (-(g τ) / 2) * (-g' τ)) ≤ 2 := by
    rw [hchange]
    exact passage_integral_exp_half_le C hC
  have hfun : (fun τ : ℝ =>
      Real.exp (-(g τ) / 2) * (-g' τ)) =
      fun τ => Real.exp (-(C * (1 - smoothStep (3 * τ - 2))) / 2) *
        (C * (3 * smoothStepDeriv (3 * τ - 2))) := by
    funext τ
    simp [g, g']
  simpa only [hfun] using hbound

private lemma passage_first_integral_exp_half_le (C : ℝ) (hC : 0 ≤ C) :
    ∫ τ in (0 : ℝ)..(1 / 3),
      Real.exp (-(C * smoothStep (3 * τ)) / 2) *
        (C * (3 * smoothStepDeriv (3 * τ))) ≤ 2 := by
  let g : ℝ → ℝ := fun τ => C * smoothStep (3 * τ)
  let g' : ℝ → ℝ := fun τ => C * (3 * smoothStepDeriv (3 * τ))
  let f : ℝ → ℝ := fun u => Real.exp (-u / 2)
  have hf : Continuous (fun u : ℝ => Real.exp (-u / 2)) := by fun_prop
  have hg : Continuous (fun τ : ℝ => C * smoothStep (3 * τ)) := by
    fun_prop [smoothStep]
  have hg' : Continuous (fun τ : ℝ => C * (3 * smoothStepDeriv (3 * τ))) := by
    fun_prop [smoothStepDeriv]
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (1 / 3),
      HasDerivAt g (g' τ) τ := by
    intro τ hτ
    exact passage_scaledSmoothStep_hasDerivAt C τ
  have hsub := passage_interval_comp_mul_deriv
    (f := fun u : ℝ => Real.exp (-u / 2)) (g := g) (g' := g') hf hg hg' hderiv
  have hstart : g (0 : ℝ) = 0 := by simp [g, smoothStep]
  have hend : g (1 / 3 : ℝ) = C := by norm_num [g, smoothStep]
  have hsub' := hsub
  rw [hstart, hend] at hsub'
  have hchange : (∫ τ in (0 : ℝ)..(1 / 3),
      Real.exp (-(C * smoothStep (3 * τ)) / 2) *
        (C * (3 * smoothStepDeriv (3 * τ)))) =
      ∫ u in (0 : ℝ)..C, Real.exp (-u / 2) := by
    simpa [g, g', f] using hsub'
  rw [hchange]
  exact passage_integral_exp_half_le C hC

private lemma passage_smoothStep_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    smoothStep x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [smoothStep]
    calc
      0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith [hx.2])
      _ = 3 * x ^ 2 - 2 * x ^ 3 := by ring
  · have hfactor : 1 - smoothStep x = (1 - x) ^ 2 * (1 + 2 * x) := by
      rw [smoothStep]
      ring
    have hnonneg : 0 ≤ (1 - x) ^ 2 * (1 + 2 * x) :=
      mul_nonneg (sq_nonneg _) (by linarith [hx.1])
    linarith

private lemma passage_smoothStepDeriv_mem_Icc {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    smoothStepDeriv x ∈ Icc (0 : ℝ) (3 / 2) := by
  constructor
  · rw [smoothStepDeriv]
    exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hx.1)
      (by linarith [hx.2])
  · have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    rw [smoothStepDeriv]
    nlinarith [hx.1, hx.2, hsq]

private lemma passage_complexLog_norm_le {z : ℂ}
    (hzre : 0 < z.re) (hL : 2 < Real.log ‖z‖) :
    ‖Complex.log z‖ ≤ Real.log ‖z‖ + 2 := by
  have harg : |z.arg| ≤ Real.pi / 2 := by
    apply (Complex.abs_arg_le_pi_div_two_iff).2
    exact le_of_lt hzre
  have hpi : Real.pi / 2 ≤ 2 := by
    have := Real.pi_lt_four
    linarith
  have hlog : 0 < Real.log ‖z‖ := by linarith
  rw [Complex.log]
  calc
    ‖(Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I‖ ≤
        ‖(Real.log ‖z‖ : ℂ)‖ + ‖(z.arg : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖z‖| + |z.arg| := by simp
    _ ≤ Real.log ‖z‖ + 2 := by
      rw [abs_of_pos hlog]
      linarith

private lemma passage_natWeight_exp_norm (n : ℕ) (z : ℂ) :
    ‖Complex.exp (-(n : ℂ) * z)‖ = Real.exp (-(n : ℝ) * z.re) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private lemma passage_path_clock_facts {θ s ε M : ℝ} (hθ : 3 ≤ θ)
    (hs : 2 * M + 1 ≤ s) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ passagePathRoom θ s ε) :
    3 < p.1.re ∧ 0 < ‖p.1‖ ∧ 0 < ‖p.2.2‖ ∧ 2 < Real.log ‖p.2.2‖ ∧
      (2 * M + 1) * Real.log ‖p.2.2‖ < p.2.2.re := by
  let q := p.1
  let Q := p.2.2
  have hw : θ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧
      s * Real.log ‖Q‖ < (Q - q).re := by
    rcases hp.1 with h | h
    · change θ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧
        s * Real.log ‖Q‖ < (Q - q).re ∧ _ ∧ _ at h
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · change θ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧
        s * Real.log ‖Q‖ < (Q - q).re ∧ _ ∧ _ at h
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hqre : 3 < q.re := lt_of_le_of_lt hθ hw.1
  have hqnorm : 3 < ‖q‖ := by
    exact lt_of_lt_of_le (lt_of_le_of_lt hθ hw.1) (Complex.re_le_norm _)
  have hq : 0 < ‖q‖ := lt_trans (by norm_num : (0 : ℝ) < 3) hqnorm
  have hQ9 : 9 < ‖Q‖ := by
    calc
      9 = 3 * 3 := by norm_num
      _ < 3 * ‖q‖ := by nlinarith
      _ < ‖Q‖ := hw.2.1
  have hQpos : 0 < ‖Q‖ := lt_trans (by norm_num) hQ9
  have hexp2 : Real.exp 2 < 9 := by
    have he : Real.exp 1 < 3 := by
      have h := Real.exp_lt_two_add_div_two_sub (x := (1 : ℝ))
        (by norm_num) (by norm_num)
      norm_num at h
      exact h
    have hep : 0 < Real.exp 1 := Real.exp_pos _
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [mul_lt_mul_of_pos_left he hep,
      mul_lt_mul_of_pos_left he (by norm_num : (0 : ℝ) < 3)]
  have hL : 2 < Real.log ‖Q‖ := (Real.lt_log_iff_exp_lt hQpos).2 (lt_trans hexp2 hQ9)
  have hQre : (2 * M + 1) * Real.log ‖Q‖ < Q.re := by
    have hLpos : 0 < Real.log ‖Q‖ := by linarith
    have hmul : (2 * M + 1) * Real.log ‖Q‖ ≤ s * Real.log ‖Q‖ :=
      mul_le_mul_of_nonneg_right hs hLpos.le
    have hroom := hw.2.2
    rw [Complex.sub_re] at hroom
    have hqpos' : 0 < q.re := lt_trans (by norm_num : (0 : ℝ) < 3) hqre
    nlinarith
  exact ⟨hqre, hq, hQpos, hL, hQre⟩

private lemma passage_action_path_data {θ s ε M : ℝ} (hθ : 3 ≤ θ)
    (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (p.1, p.2.1, additiveBActionPath M p.1 p.2.2 τ) ∈ inverseActionRoom ∧
      0 ≤ (additiveBActionPath M p.1 p.2.2 τ - p.1).re ∧
      0 ≤ (p.2.2 - additiveBActionPath M p.1 p.2.2 τ).re ∧
      (1 / 3 ≤ τ → M * Real.log ‖p.2.2‖ ≤
        (additiveBActionPath M p.1 p.2.2 τ - p.1).re) ∧
      (τ ≤ 2 / 3 → M * Real.log ‖p.2.2‖ ≤
        (p.2.2 - additiveBActionPath M p.1 p.2.2 τ).re) ∧
      (τ ≤ 1 / 3 →
        (additiveBActionPath M p.1 p.2.2 τ - p.1).re =
          smoothStep (3 * τ) * (M * Real.log ‖p.2.2‖) ∧
        ‖additiveBActionPath M p.1 p.2.2 τ - p.1‖ ≤
          smoothStep (3 * τ) * (M * (Real.log ‖p.2.2‖ + 2))) ∧
      (2 / 3 ≤ τ →
        (p.2.2 - additiveBActionPath M p.1 p.2.2 τ).re =
          (1 - smoothStep (3 * τ - 2)) *
          (M * Real.log ‖p.2.2‖) ∧
        ‖p.2.2 - additiveBActionPath M p.1 p.2.2 τ‖ ≤
          (1 - smoothStep (3 * τ - 2)) *
          (M * (Real.log ‖p.2.2‖ + 2))) := by
  dsimp
  rcases hp.1 with hroom | hroom
  · have hg := additiveBActionPath_room hθ hM hs hε0 hε hroom hp.2 hτ
    rcases hg with ⟨hAroom, hAlo, hAhi, hAq, hQA, hfrom, hto, hfirst, hlast, hAderiv⟩
    exact ⟨hAroom, hAq, hQA, hfrom, hto, hfirst, hlast⟩
  · have hg := additiveBActionPath_room hθ hM hs hε0 hε hroom hp.2 hτ
    rcases hg with ⟨hAroom, hAlo, hAhi, hAq, hQA, hfrom, hto, hfirst, hlast, hAderiv⟩
    exact ⟨hAroom, hAq, hQA, hfrom, hto, hfirst, hlast⟩

private lemma passage_path_near_action {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ -
        additiveBActionPath M p.1 p.2.2 τ‖ ≤
      ‖additiveBActionPath M p.1 p.2.2 τ‖ / 64 := by
  let A := additiveBActionPath M p.1 p.2.2 τ
  let w := additiveBPassagePath M p.1 p.2.1 p.2.2 τ
  have hroom := (passage_action_path_data hθ hM hs hε0 hε hp hτ).1
  have hspecific := (inverseAction_spec.2 (p.1, p.2.1, A) (by simpa [A] using hroom)).2.1
  have hδ' : ‖p.2.1‖ ≤ 1 / 1024 := le_of_lt hp.2
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
  calc
    ‖w - A‖ ≤ 16 * ‖p.2.1‖ * ‖A‖ := by simpa [w, additiveBPassagePath] using hspecific
    _ ≤ 16 * (1 / 1024) * ‖A‖ := by nlinarith
    _ = ‖A‖ / 64 := by ring

private lemma passage_path_mem_slitPlane {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    additiveBPassagePath M p.1 p.2.1 p.2.2 τ ∈ Complex.slitPlane := by
  have hq3 : 3 < p.1.re := (passage_path_clock_facts hθ hs hp).1
  have hgeom := passage_action_path_data hθ hM hs hε0 hε hp hτ
  have hAq := hgeom.2.1
  have hAre : 0 < (additiveBActionPath M p.1 p.2.2 τ).re := by
    have h : 0 ≤ (additiveBActionPath M p.1 p.2.2 τ - p.1).re := hAq
    rw [Complex.sub_re] at h
    linarith
  exact passage_near_rightSlit hAre (passage_path_near_action hθ hM hs hε0 hε hp hτ)

private lemma passage_path_continuousOn {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε) :
    ContinuousOn (fun τ : ℝ =>
      additiveBPassagePath M p.1 p.2.1 p.2.2 τ) (Icc (0 : ℝ) 1) := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let A : ℝ → ℂ := fun τ => additiveBActionPath M q Q τ
  have hA : ContinuousOn A (Icc (0 : ℝ) 1) :=
    (additiveBActionPath_continuous M q Q).continuousOn
  have hparam : ContinuousOn (fun τ : ℝ => (q, δ, A τ)) (Icc (0 : ℝ) 1) := by
    fun_prop
  have hrange : ∀ τ ∈ Icc (0 : ℝ) 1, (q, δ, A τ) ∈ inverseActionRoom := by
    intro τ hτ
    simpa [q, δ, A] using
      (passage_action_path_data hθ hM hs hε0 hε hp hτ).1
  have hinv : ContinuousOn inverseAction inverseActionRoom :=
    inverseAction_spec.1.continuousOn
  have hcomp := hinv.comp hparam hrange
  change ContinuousOn (inverseAction ∘ fun τ : ℝ => (q, δ, A τ))
    (Icc (0 : ℝ) 1)
  exact hcomp

private lemma passage_power_decay_bound {Q M b L : ℝ} (hQ : 0 < Q)
    (hlog : Real.log Q = L) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hmargin : b + 2 ≤ M) :
    Q ^ b * Real.exp (-M * L) ≤ Q ^ (-2 : ℝ) := by
  have heq : Q ^ b * Real.exp (-M * L) = Real.exp ((b - M) * L) := by
    calc
      Q ^ b * Real.exp (-M * L) =
          Real.exp (Real.log Q * b) * Real.exp (-M * L) := by
        rw [Real.rpow_def_of_pos hQ]
      _ = Real.exp (L * b) * Real.exp (-M * L) := by rw [hlog]
      _ = Real.exp ((b - M) * L) := by rw [← Real.exp_add]; congr 1 <;> ring
  have hpow : (b - M) * L ≤ (-2 : ℝ) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hL
  calc
    Q ^ b * Real.exp (-M * L) = Real.exp ((b - M) * L) := heq
    _ ≤ Real.exp ((-2 : ℝ) * L) := Real.exp_le_exp.mpr hpow
    _ = Q ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hQ]
      rw [hlog]
      congr 1
      ring

set_option maxHeartbeats 800000 in
private lemma passage_left_endpoint_profile_le {S : AdditiveBSpec} {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτle : τ ≤ 1 / 3)
    (j : Fin S.left.count) (e : ComplexSpace S.left.count) :
    ‖passageLeftProfiles S p.1 p.2.1
      (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e j‖ ≤
      passageFastPowerFactor M (S.leftPower j) * ‖e‖ *
        Real.exp (-(smoothStep (3 * τ) * (M * Real.log ‖p.2.2‖)) / 2) := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let A := additiveBActionPath M q Q τ
  let w := additiveBPassagePath M q δ Q τ
  let L := Real.log ‖Q‖
  let u := smoothStep (3 * τ) * (M * L)
  have hclocks := passage_path_clock_facts hθ hs hp
  have hq3 : 3 < q.re := by simpa [q] using hclocks.1
  have hqre : 0 < q.re := by linarith
  have hqpos : 0 < ‖q‖ := by simpa [q] using hclocks.2.1
  have hQpos : 0 < ‖Q‖ := by simpa [Q] using hclocks.2.2.1
  have hL : 2 < L := by simpa [L, Q] using hclocks.2.2.2.1
  have hM0 : 0 ≤ M := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hgeom := passage_action_path_data hθ hM hs hε0 hε hp hτ
  rcases hgeom with ⟨hAroom, hAq, hQA, hfrom, hto, hfirst, hlast⟩
  have hpath := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
  have hwlo : ‖q‖ / 3 ≤ ‖w‖ := by simpa [q, w] using hpath.2.1
  have hceq : complexAction q δ w = A := by simpa [q, δ, w, A] using hpath.2.2.2.1
  have hWroom : (q, δ, A) ∈ inverseActionRoom := by simpa [q, δ, A] using hAroom
  have hnear : ‖w - A‖ ≤ ‖A‖ / 64 := by
    have hspecific := (inverseAction_spec.2 (q, δ, A) hWroom).2.1
    have hδ' : ‖δ‖ ≤ 1 / 1024 := le_of_lt hp.2
    have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
    calc
      ‖w - A‖ ≤ 16 * ‖δ‖ * ‖A‖ := by simpa [w, additiveBPassagePath] using hspecific
      _ ≤ 16 * (1 / 1024) * ‖A‖ := by nlinarith
      _ = ‖A‖ / 64 := by ring
  have hWtri : ‖w‖ ≤ ‖w - A‖ + ‖A‖ := by
    calc
      ‖w‖ = ‖(w - A) + A‖ := by congr 1 <;> ring
      _ ≤ ‖w - A‖ + ‖A‖ := norm_add_le _ _
  have hWupper : ‖w‖ ≤ (65 / 64 : ℝ) * ‖A‖ := by nlinarith
  have hx : 3 * τ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have ht := hτ.1
      nlinarith
    · have ht := hτ.2
      nlinarith
  have hstep := passage_smoothStep_mem_Icc hx
  have hu : 0 ≤ u := by
    dsimp [u]
    exact mul_nonneg hstep.1 (mul_nonneg hM0 hL0)
  have hfirstData := hfirst hτle
  have hAqnorm : ‖A - q‖ ≤ 2 * u := by
    calc
      ‖A - q‖ ≤ smoothStep (3 * τ) * (M * (L + 2)) := by simpa [A, q, Q, L] using hfirstData.2
      _ ≤ smoothStep (3 * τ) * (M * (2 * L)) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left (by linarith) hM0
        · exact hstep.1
      _ = 2 * u := by dsimp [u]; ring
  have hAupper : ‖A‖ ≤ ‖q‖ + 2 * u := by
    calc
      ‖A‖ = ‖q + (A - q)‖ := by congr 1 <;> ring
      _ ≤ ‖q‖ + ‖A - q‖ := norm_add_le _ _
      _ ≤ ‖q‖ + 2 * u := by linarith
  have hqone : 1 ≤ ‖q‖ := by
    have h := Complex.re_le_norm q
    linarith [hq3]
  have hqthree : 3 ≤ ‖q‖ := by
    have h := Complex.re_le_norm q
    linarith [hq3]
  have hratioNum : ‖w‖ ≤ 2 * ‖q‖ * (1 + u) := by
    have hprod : (65 / 64 : ℝ) * (2 * u) ≤ 2 * ‖q‖ * u := by
      have h := mul_le_mul_of_nonneg_right hqthree hu
      nlinarith
    calc
      ‖w‖ ≤ (65 / 64 : ℝ) * (‖q‖ + 2 * u) := by nlinarith [hWupper, hAupper]
      _ ≤ 2 * ‖q‖ * (1 + u) := by nlinarith [hprod, hqthree]
  have hratio : ‖w‖ / ‖q‖ ≤ 2 * (1 + u) := by
    rw [div_le_iff₀ hqpos]
    nlinarith [hratioNum]
  have hratioLow : (1 / 3 : ℝ) ≤ ‖w‖ / ‖q‖ := by
    rw [le_div_iff₀ hqpos]
    nlinarith [hwlo]
  have hwpos : 0 < ‖w‖ := by
    have hqthird : 0 < ‖q‖ / 3 := div_pos hqpos (by norm_num)
    exact lt_of_lt_of_le hqthird hwlo
  let r : ℝ := ((S.leftPower j : ℚ) : ℝ)
  let b : ℝ := |r|
  have hb : 0 ≤ b := abs_nonneg _
  have hrbound : (‖w‖ / ‖q‖) ^ r ≤
      (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b := by
    by_cases hrneg : r < 0
    · have hpow : (‖w‖ / ‖q‖) ^ r ≤ (1 / 3 : ℝ) ^ r :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hratioLow hrneg.le
      have hpowid : (1 / 3 : ℝ) ^ r = (3 : ℝ) ^ b := by
        calc
          (1 / 3 : ℝ) ^ r = (3⁻¹ : ℝ) ^ r := by norm_num
          _ = (3 : ℝ) ^ (-r) := by rw [← Real.rpow_neg_eq_inv_rpow]
          _ = (3 : ℝ) ^ b := by
            change (3 : ℝ) ^ (-r) = (3 : ℝ) ^ |r|
            rw [abs_of_neg hrneg]
      have hbase : (3 : ℝ) ≤ 8 * M := by nlinarith [hM]
      calc
        (‖w‖ / ‖q‖) ^ r ≤ (1 / 3 : ℝ) ^ r := hpow
        _ = (3 : ℝ) ^ b := hpowid
        _ ≤ (8 * M) ^ b := Real.rpow_le_rpow (by norm_num) hbase hb
        _ ≤ (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b :=
          le_add_of_nonneg_right (by positivity)
    · have hrnonneg : 0 ≤ r := le_of_not_gt hrneg
      calc
        (‖w‖ / ‖q‖) ^ r ≤ (2 * (1 + u)) ^ r :=
          Real.rpow_le_rpow (by positivity) hratio hrnonneg
        _ = (2 : ℝ) ^ b * (1 + u) ^ b := by
          change (2 * (1 + u)) ^ r =
            (2 : ℝ) ^ |r| * (1 + u) ^ |r|
          rw [Real.mul_rpow (by norm_num) (by positivity), abs_of_nonneg hrnonneg]
        _ ≤ (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b :=
          le_add_of_nonneg_left (by positivity)
  have hweight : ‖Complex.exp (-(S.left.weight j : ℂ) * (A - q))‖ =
      Real.exp (-(S.left.weight j : ℝ) * (A - q).re) := by
    exact passage_natWeight_exp_norm _ _
  have hprofileNorm : ‖passageLeftProfiles S q δ w e j‖ =
      ‖e j‖ * (‖w‖ / ‖q‖) ^ r * Real.exp (-(S.left.weight j : ℝ) * u) := by
    rw [passageLeftProfiles, hceq, norm_mul, norm_mul,
      passage_complexPow_norm hwpos hqpos, hweight, hfirstData.1]
  have hweightOne : (1 : ℝ) ≤ (S.left.weight j : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (S.left.positive j)
  have hdecay : Real.exp (-(S.left.weight j : ℝ) * u) ≤ Real.exp (-u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hweightOne hu]
  have hpoly := passage_rpow_exp_half_bound hb hu
  have hfac :
      ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u) ≤
        ((8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b) * Real.exp (-u / 2) := by
    have hExp : Real.exp (-u) ≤ Real.exp (-u / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfirst :
        (8 * M) ^ b * Real.exp (-u) ≤ (8 * M) ^ b * Real.exp (-u / 2) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    have hsecond :
        (2 : ℝ) ^ b * ((1 + u) ^ b * Real.exp (-u)) ≤
          (2 : ℝ) ^ b * (passagePolynomialFactor b * Real.exp (-u / 2)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    calc
      ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u) =
          (8 * M) ^ b * Real.exp (-u) +
            (2 : ℝ) ^ b * ((1 + u) ^ b * Real.exp (-u)) := by ring
      _ ≤ (8 * M) ^ b * Real.exp (-u / 2) +
            (2 : ℝ) ^ b * (passagePolynomialFactor b * Real.exp (-u / 2)) :=
        add_le_add hfirst hsecond
      _ = ((8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b) *
            Real.exp (-u / 2) := by ring
  calc
    ‖passageLeftProfiles S q δ w e j‖ =
        ‖e j‖ * (‖w‖ / ‖q‖) ^ r * Real.exp (-(S.left.weight j : ℝ) * u) := hprofileNorm
    _ ≤ ‖e‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u) := by
      have he : ‖e j‖ ≤ ‖e‖ := norm_le_pi_norm e j
      have hK : 0 ≤ (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b := by positivity
      have hpart := mul_le_mul hrbound hdecay (Real.exp_nonneg _) hK
      calc
        ‖e j‖ * (‖w‖ / ‖q‖) ^ r * Real.exp (-(S.left.weight j : ℝ) * u) =
            ‖e j‖ * ((‖w‖ / ‖q‖) ^ r *
              Real.exp (-(S.left.weight j : ℝ) * u)) := by ring
        _ ≤ ‖e j‖ * (((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) *
              Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left hpart (norm_nonneg _)
        _ = ‖e j‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) *
              Real.exp (-u) := by ring
        _ ≤ ‖e‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) *
              Real.exp (-u) := by
          have hK : 0 ≤ (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he hK) (Real.exp_nonneg _)
    _ ≤ ‖e‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b) *
          Real.exp (-u / 2) := by
      have hnonneg : 0 ≤ ‖e‖ := norm_nonneg _
      calc
        ‖e‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u) =
            ‖e‖ * (((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u)) := by ring
        _ ≤ ‖e‖ * (((8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b) *
              Real.exp (-u / 2)) :=
          mul_le_mul_of_nonneg_left hfac hnonneg
        _ = ‖e‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b) *
              Real.exp (-u / 2) := by ring
    _ = passageFastPowerFactor M (S.leftPower j) * ‖e‖ * Real.exp (-u / 2) := by
      unfold passageFastPowerFactor
      dsimp [b, r]
      ring

set_option maxHeartbeats 1500000 in
private lemma passage_right_endpoint_profile_le {S : AdditiveBSpec} {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτge : 2 / 3 ≤ τ)
    (j : Fin S.right.count) (d : ComplexSpace S.right.count) :
    ‖passageRightProfiles S p.1 p.2.2 p.2.1
      (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d j‖ ≤
      passageFastPowerFactor M (S.rightPower j) * ‖d‖ *
        Real.exp (-((1 - smoothStep (3 * τ - 2)) *
          (M * Real.log ‖p.2.2‖)) / 2) := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let A := additiveBActionPath M q Q τ
  let w := additiveBPassagePath M q δ Q τ
  let L := Real.log ‖Q‖
  let tail := 1 - smoothStep (3 * τ - 2)
  let u := tail * (M * L)
  have hclocks := passage_path_clock_facts hθ hs hp
  have hq3 : 3 < q.re := by simpa [q] using hclocks.1
  have hqpos : 0 < ‖q‖ := by simpa [q] using hclocks.2.1
  have hQpos : 0 < ‖Q‖ := by simpa [Q] using hclocks.2.2.1
  have hL : 2 < L := by simpa [L, Q] using hclocks.2.2.2.1
  have hM0 : 0 ≤ M := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hgeom := passage_action_path_data hθ hM hs hε0 hε hp hτ
  rcases hgeom with ⟨hAroom, hAq, hQA, hfrom, hto, hfirst, hlast⟩
  have hpath := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
  have hceq : complexAction q δ w = A := by simpa [q, δ, w, A] using hpath.2.2.2.1
  have hWroom : (q, δ, A) ∈ inverseActionRoom := by simpa [q, δ, A] using hAroom
  have hnear : ‖w - A‖ ≤ ‖A‖ / 64 := by
    have hspecific := (inverseAction_spec.2 (q, δ, A) hWroom).2.1
    have hδ' : ‖δ‖ ≤ 1 / 1024 := le_of_lt hp.2
    have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
    calc
      ‖w - A‖ ≤ 16 * ‖δ‖ * ‖A‖ := by simpa [w, additiveBPassagePath] using hspecific
      _ ≤ 16 * (1 / 1024) * ‖A‖ := by nlinarith
      _ = ‖A‖ / 64 := by ring
  have hWupper : ‖w‖ ≤ (65 / 64 : ℝ) * ‖A‖ := by
    have htri : ‖w‖ ≤ ‖w - A‖ + ‖A‖ := by
      calc
        ‖w‖ = ‖(w - A) + A‖ := by congr 1 <;> ring
        _ ≤ ‖w - A‖ + ‖A‖ := norm_add_le _ _
    nlinarith
  have hWlower : (63 / 64 : ℝ) * ‖A‖ ≤ ‖w‖ := by
    have htri := norm_sub_norm_le A w
    rw [norm_sub_rev] at htri
    nlinarith [hnear]
  have hx : 3 * τ - 2 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have ht := hτge
      nlinarith
    · have ht := hτ.2
      nlinarith
  have hstep := passage_smoothStep_mem_Icc hx
  have htail : 0 ≤ tail ∧ tail ≤ 1 := by
    dsimp [tail]
    constructor <;> linarith [hstep.1, hstep.2]
  have hu : 0 ≤ u := by
    dsimp [u]
    exact mul_nonneg htail.1 (mul_nonneg hM0 hL0)
  have hlastData := hlast hτge
  have hQoff : ‖Q - A‖ ≤ 2 * u := by
    calc
      ‖Q - A‖ ≤ tail * (M * (L + 2)) := by simpa [A, Q, L, tail] using hlastData.2
      _ ≤ tail * (M * (2 * L)) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left (by linarith) hM0
        · exact htail.1
      _ = 2 * u := by dsimp [u]; ring
  have hAupper : ‖A‖ ≤ ‖Q‖ + 2 * u := by
    calc
      ‖A‖ = ‖Q + (A - Q)‖ := by congr 1 <;> ring
      _ ≤ ‖Q‖ + ‖A - Q‖ := norm_add_le _ _
      _ ≤ ‖Q‖ + 2 * u := by simpa [norm_sub_rev] using add_le_add_left hQoff ‖Q‖
  have hQone : 1 ≤ ‖Q‖ := by
    have h := Complex.re_le_norm Q
    have hQre : 1 < Q.re := by
      have hm : 3 ≤ 2 * M + 1 := by nlinarith [hM]
      nlinarith [hclocks.2.2.2.2, hL]
    linarith
  have hQthree : 3 ≤ ‖Q‖ := by
    have h := Complex.re_le_norm Q
    have hm : 3 ≤ 2 * M + 1 := by nlinarith [hM]
    have hQre : 3 < Q.re := by nlinarith [hclocks.2.2.2.2, hL]
    linarith
  have hratioNum : ‖w‖ ≤ 2 * ‖Q‖ * (1 + u) := by
    have hprod : (65 / 64 : ℝ) * (2 * u) ≤ 2 * ‖Q‖ * u := by
      have h := mul_le_mul_of_nonneg_right hQthree hu
      nlinarith
    calc
      ‖w‖ ≤ (65 / 64 : ℝ) * (‖Q‖ + 2 * u) := by nlinarith [hWupper, hAupper]
      _ ≤ 2 * ‖Q‖ * (1 + u) := by nlinarith [hprod, hQthree]
  have hratio : ‖w‖ / ‖Q‖ ≤ 2 * (1 + u) := by
    rw [div_le_iff₀ hQpos]
    nlinarith [hratioNum]
  have hden : 0 < 2 * M + 1 := by linarith
  have hQmargin : (2 * M + 1) * L < ‖Q‖ := by
    exact lt_of_lt_of_le (by simpa [L, Q] using hclocks.2.2.2.2) (Complex.re_le_norm Q)
  have hLdiv : L < ‖Q‖ / (2 * M + 1) :=
    (lt_div_iff₀ hden).2 (by simpa [mul_comm] using hQmargin)
  have hQminus : ‖Q‖ / (2 * M + 1) ≤ ‖Q‖ - 2 * M * L := by
    have hmul : 2 * M * L < 2 * M * (‖Q‖ / (2 * M + 1)) :=
      mul_lt_mul_of_pos_left hLdiv (by nlinarith [hM])
    have heq : ‖Q‖ - 2 * M * (‖Q‖ / (2 * M + 1)) =
        ‖Q‖ / (2 * M + 1) := by
      field_simp
      ring
    nlinarith [hmul, heq]
  have huML : u ≤ M * L := by
    dsimp [u]
    simpa using mul_le_mul_of_nonneg_right htail.2 (mul_nonneg hM0 hL0)
  have hAlo : ‖Q‖ / (2 * M + 1) ≤ ‖A‖ := by
    have htri := norm_sub_norm_le Q A
    calc
      ‖Q‖ / (2 * M + 1) ≤ ‖Q‖ - 2 * M * L := hQminus
      _ ≤ ‖A‖ := by nlinarith [htri, hQoff, huML]
  have hsmall : (1 : ℝ) / (8 * M) ≤ (63 / 64 : ℝ) / (2 * M + 1) := by
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith [hM]
  have hratioLow : (1 : ℝ) / (8 * M) ≤ ‖w‖ / ‖Q‖ := by
    rw [le_div_iff₀ hQpos]
    calc
      (1 / (8 * M)) * ‖Q‖ ≤ ((63 / 64 : ℝ) / (2 * M + 1)) * ‖Q‖ :=
        mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      _ = (63 / 64 : ℝ) * (‖Q‖ / (2 * M + 1)) := by ring
      _ ≤ (63 / 64 : ℝ) * ‖A‖ :=
        mul_le_mul_of_nonneg_left hAlo (by norm_num)
      _ ≤ ‖w‖ := hWlower
  have hwpos : 0 < ‖w‖ := by
    have hQthird : 0 < ‖Q‖ / (2 * M + 1) := div_pos hQpos hden
    have hApos : 0 < ‖A‖ := lt_of_lt_of_le hQthird hAlo
    exact lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 63 / 64) hApos) hWlower
  let r : ℝ := ((S.rightPower j : ℚ) : ℝ)
  let b : ℝ := |r|
  have hb : 0 ≤ b := abs_nonneg _
  have hrbound : (‖w‖ / ‖Q‖) ^ r ≤
      (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b := by
    by_cases hrneg : r < 0
    · have hpow : (‖w‖ / ‖Q‖) ^ r ≤ (1 / (8 * M) : ℝ) ^ r :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hratioLow hrneg.le
      have hpowid : (1 / (8 * M) : ℝ) ^ r = (8 * M) ^ b := by
        calc
          (1 / (8 * M) : ℝ) ^ r = ((8 * M)⁻¹ : ℝ) ^ r := by norm_num
          _ = (8 * M) ^ (-r) := by rw [← Real.rpow_neg_eq_inv_rpow]
          _ = (8 * M) ^ b := by
            change (8 * M) ^ (-r) = (8 * M) ^ |r|
            rw [abs_of_neg hrneg]
      calc
        (‖w‖ / ‖Q‖) ^ r ≤ (1 / (8 * M) : ℝ) ^ r := hpow
        _ = (8 * M) ^ b := hpowid
        _ ≤ (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b :=
          le_add_of_nonneg_right (by positivity)
    · have hrnonneg : 0 ≤ r := le_of_not_gt hrneg
      calc
        (‖w‖ / ‖Q‖) ^ r ≤ (2 * (1 + u)) ^ r :=
          Real.rpow_le_rpow (by positivity) hratio hrnonneg
        _ = (2 : ℝ) ^ b * (1 + u) ^ b := by
          change (2 * (1 + u)) ^ r =
            (2 : ℝ) ^ |r| * (1 + u) ^ |r|
          rw [Real.mul_rpow (by norm_num) (by positivity), abs_of_nonneg hrnonneg]
        _ ≤ (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b :=
          le_add_of_nonneg_left (by positivity)
  have hweight : ‖Complex.exp (-(S.right.weight j : ℂ) * (Q - A))‖ =
      Real.exp (-(S.right.weight j : ℝ) * (Q - A).re) := by
    exact passage_natWeight_exp_norm _ _
  have hprofileNorm : ‖passageRightProfiles S q Q δ w d j‖ =
      ‖d j‖ * (‖w‖ / ‖Q‖) ^ r * Real.exp (-(S.right.weight j : ℝ) * u) := by
    rw [passageRightProfiles, hceq, norm_mul, norm_mul,
      passage_complexPow_norm hwpos hQpos, hweight, hlastData.1]
  have hweightOne : (1 : ℝ) ≤ (S.right.weight j : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (S.right.positive j)
  have hdecay : Real.exp (-(S.right.weight j : ℝ) * u) ≤ Real.exp (-u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hweightOne hu]
  have hpoly := passage_rpow_exp_half_bound hb hu
  have hfac :
      ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u) ≤
        ((8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b) * Real.exp (-u / 2) := by
    have hExp : Real.exp (-u) ≤ Real.exp (-u / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfirst :
        (8 * M) ^ b * Real.exp (-u) ≤ (8 * M) ^ b * Real.exp (-u / 2) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    have hsecond :
        (2 : ℝ) ^ b * ((1 + u) ^ b * Real.exp (-u)) ≤
          (2 : ℝ) ^ b * (passagePolynomialFactor b * Real.exp (-u / 2)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    calc
      ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u) =
          (8 * M) ^ b * Real.exp (-u) +
            (2 : ℝ) ^ b * ((1 + u) ^ b * Real.exp (-u)) := by ring
      _ ≤ (8 * M) ^ b * Real.exp (-u / 2) +
            (2 : ℝ) ^ b * (passagePolynomialFactor b * Real.exp (-u / 2)) :=
        add_le_add hfirst hsecond
      _ = ((8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b) *
            Real.exp (-u / 2) := by ring
  calc
    ‖passageRightProfiles S q Q δ w d j‖ =
        ‖d j‖ * (‖w‖ / ‖Q‖) ^ r * Real.exp (-(S.right.weight j : ℝ) * u) :=
          hprofileNorm
    _ ≤ ‖d‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u) := by
      have hd : ‖d j‖ ≤ ‖d‖ := norm_le_pi_norm d j
      have hK : 0 ≤ (8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b := by positivity
      have hpart := mul_le_mul hrbound hdecay (Real.exp_nonneg _) hK
      calc
        ‖d j‖ * (‖w‖ / ‖Q‖) ^ r * Real.exp (-(S.right.weight j : ℝ) * u) =
            ‖d j‖ * ((‖w‖ / ‖Q‖) ^ r *
              Real.exp (-(S.right.weight j : ℝ) * u)) := by ring
        _ ≤ ‖d j‖ * (((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) *
              Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left hpart (norm_nonneg _)
        _ = ‖d j‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) *
              Real.exp (-u) := by ring
        _ ≤ ‖d‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) *
              Real.exp (-u) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hd hK) (Real.exp_nonneg _)
    _ ≤ ‖d‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * passagePolynomialFactor b) *
          Real.exp (-u / 2) := by
      have hnonneg : 0 ≤ ‖d‖ := norm_nonneg _
      calc
        ‖d‖ * ((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u) =
            ‖d‖ * (((8 * M) ^ b + (2 : ℝ) ^ b * (1 + u) ^ b) * Real.exp (-u)) := by ring
        _ ≤ ‖d‖ * (((8 * M) ^ b +
              (2 : ℝ) ^ b * passagePolynomialFactor b) * Real.exp (-u / 2)) :=
          mul_le_mul_of_nonneg_left hfac hnonneg
        _ = ‖d‖ * ((8 * M) ^ b +
              (2 : ℝ) ^ b * passagePolynomialFactor b) * Real.exp (-u / 2) := by ring
    _ = passageFastPowerFactor M (S.rightPower j) * ‖d‖ * Real.exp (-u / 2) := by
      unfold passageFastPowerFactor
      dsimp [b, r]
      ring

set_option maxHeartbeats 800000 in
private lemma passage_left_nonendpoint_profile_le {S : AdditiveBSpec} {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτge : 1 / 3 ≤ τ)
    (j : Fin S.left.count) (e : ComplexSpace S.left.count)
    (hmargin : |((S.leftPower j : ℚ) : ℝ)| + 2 ≤ M) :
    ‖passageLeftProfiles S p.1 p.2.1
      (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e j‖ ≤
      (3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖ * ‖p.2.2‖ ^ (-2 : ℝ) := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let A := additiveBActionPath M q Q τ
  let w := additiveBPassagePath M q δ Q τ
  let L := Real.log ‖Q‖
  have hclocks := passage_path_clock_facts hθ hs hp
  have hqpos : 0 < ‖q‖ := by simpa [q] using hclocks.2.1
  have hQpos : 0 < ‖Q‖ := by simpa [Q] using hclocks.2.2.1
  have hL : 2 < L := by simpa [L, Q] using hclocks.2.2.2.1
  have hL0 : 0 ≤ L := by linarith
  have hQone : 1 ≤ ‖Q‖ := by
    have hQre := hclocks.2.2.2.2
    have hM' : 1 ≤ M := hM
    have hQre' : 1 < Q.re := by nlinarith [hQre, hM', hL]
    linarith [Complex.re_le_norm Q]
  have hgeom := passage_action_path_data hθ hM hs hε0 hε hp hτ
  rcases hgeom with ⟨hAroom, hAq, hQA, hfrom, hto, hfirst, hlast⟩
  have hpath := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
  have hwlo : ‖q‖ / 3 ≤ ‖w‖ := by simpa [q, w] using hpath.2.1
  have hwhi : ‖w‖ ≤ 3 * ‖Q‖ := by simpa [Q, w] using hpath.2.2.1
  have hceq : complexAction q δ w = A := by simpa [q, δ, w, A] using hpath.2.2.2.1
  have hratioLow : (1 / 3 : ℝ) ≤ ‖w‖ / ‖q‖ := by
    rw [le_div_iff₀ hqpos]
    nlinarith [hwlo]
  have hqone : 1 ≤ ‖q‖ := by
    have h := Complex.re_le_norm q
    have hq3 : 3 < q.re := by simpa [q] using hclocks.1
    linarith
  have hratioHigh : ‖w‖ / ‖q‖ ≤ 3 * ‖Q‖ := by
    rw [div_le_iff₀ hqpos]
    nlinarith [hwhi, hqone, norm_nonneg Q]
  let r : ℝ := ((S.leftPower j : ℚ) : ℝ)
  let b : ℝ := |r|
  have hb : 0 ≤ b := abs_nonneg _
  have hQpow : 1 ≤ ‖Q‖ ^ b := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hQone hb
    simpa using h
  have hratioPow : (‖w‖ / ‖q‖) ^ r ≤
      (3 : ℝ) ^ b * ‖Q‖ ^ b := by
    by_cases hrneg : r < 0
    · have hpow : (‖w‖ / ‖q‖) ^ r ≤ (1 / 3 : ℝ) ^ r :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hratioLow hrneg.le
      have hpowid : (1 / 3 : ℝ) ^ r = (3 : ℝ) ^ b := by
        calc
          (1 / 3 : ℝ) ^ r = (3⁻¹ : ℝ) ^ r := by norm_num
          _ = (3 : ℝ) ^ (-r) := by rw [← Real.rpow_neg_eq_inv_rpow]
          _ = (3 : ℝ) ^ b := by
            change (3 : ℝ) ^ (-r) = (3 : ℝ) ^ |r|
            rw [abs_of_neg hrneg]
      calc
        (‖w‖ / ‖q‖) ^ r ≤ (1 / 3 : ℝ) ^ r := hpow
        _ = (3 : ℝ) ^ b := hpowid
        _ ≤ (3 : ℝ) ^ b * ‖Q‖ ^ b := by
          simpa using mul_le_mul_of_nonneg_left hQpow (Real.rpow_nonneg (by norm_num) b)
    · have hrnonneg : 0 ≤ r := le_of_not_gt hrneg
      calc
        (‖w‖ / ‖q‖) ^ r ≤ (3 * ‖Q‖) ^ r :=
          Real.rpow_le_rpow (by positivity) hratioHigh hrnonneg
        _ = (3 : ℝ) ^ b * ‖Q‖ ^ b := by
          change (3 * ‖Q‖) ^ r = (3 : ℝ) ^ |r| * ‖Q‖ ^ |r|
          rw [Real.mul_rpow (by norm_num) (by positivity), abs_of_nonneg hrnonneg]
  have hfrom' := hfrom hτge
  have hweightOne : (1 : ℝ) ≤ (S.left.weight j : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (S.left.positive j)
  have hdecay : Real.exp (-(S.left.weight j : ℝ) * (A - q).re) ≤
      Real.exp (-M * L) := by
    apply Real.exp_le_exp.mpr
    have hAq : 0 ≤ (A - q).re := by simpa [A, q] using hAq
    have hscaled := mul_nonneg (sub_nonneg.mpr hweightOne) hAq
    nlinarith [hfrom']
  have hpowerdecay := passage_power_decay_bound hQpos (by rfl) hL0 hb (by simpa [b, r] using hmargin)
  have hweight : ‖Complex.exp (-(S.left.weight j : ℂ) * (A - q))‖ =
      Real.exp (-(S.left.weight j : ℝ) * (A - q).re) :=
    passage_natWeight_exp_norm _ _
  have hprofileNorm : ‖passageLeftProfiles S q δ w e j‖ =
      ‖e j‖ * (‖w‖ / ‖q‖) ^ r *
        Real.exp (-(S.left.weight j : ℝ) * (A - q).re) := by
    rw [passageLeftProfiles, hceq, norm_mul, norm_mul,
      passage_complexPow_norm (by nlinarith [hwlo]) hqpos, hweight]
  have hwhole :
      (‖w‖ / ‖q‖) ^ r *
          Real.exp (-(S.left.weight j : ℝ) * (A - q).re) ≤
        (3 : ℝ) ^ b * ‖Q‖ ^ (-2 : ℝ) := by
    calc
      _ ≤ (‖w‖ / ‖q‖) ^ r * Real.exp (-M * L) :=
        mul_le_mul_of_nonneg_left hdecay (Real.rpow_nonneg (by positivity) _)
      _ ≤ ((3 : ℝ) ^ b * ‖Q‖ ^ b) * Real.exp (-M * L) :=
        mul_le_mul_of_nonneg_right hratioPow (Real.exp_nonneg _)
      _ = (3 : ℝ) ^ b * (‖Q‖ ^ b * Real.exp (-M * L)) := by ring
      _ ≤ (3 : ℝ) ^ b * ‖Q‖ ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpowerdecay (Real.rpow_nonneg (by norm_num) _)
  calc
    ‖passageLeftProfiles S q δ w e j‖ =
        ‖e j‖ * (‖w‖ / ‖q‖) ^ r *
          Real.exp (-(S.left.weight j : ℝ) * (A - q).re) := hprofileNorm
    _ = ‖e j‖ * ((‖w‖ / ‖q‖) ^ r *
          Real.exp (-(S.left.weight j : ℝ) * (A - q).re)) := by ring
    _ ≤ ‖e j‖ * ((3 : ℝ) ^ b * ‖Q‖ ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hwhole (norm_nonneg _)
    _ ≤ ‖e‖ * ((3 : ℝ) ^ b * ‖Q‖ ^ (-2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm e j)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
    _ = (3 : ℝ) ^ b * ‖e‖ * ‖Q‖ ^ (-2 : ℝ) := by ring

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
private lemma passage_right_nonendpoint_profile_le {S : AdditiveBSpec} {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτle : τ ≤ 2 / 3)
    (j : Fin S.right.count) (d : ComplexSpace S.right.count)
    (hmargin : |((S.rightPower j : ℚ) : ℝ)| + 2 ≤ M) :
    ‖passageRightProfiles S p.1 p.2.2 p.2.1
      (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d j‖ ≤
      (3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖ * ‖p.2.2‖ ^ (-2 : ℝ) := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let A := additiveBActionPath M q Q τ
  let w := additiveBPassagePath M q δ Q τ
  let L := Real.log ‖Q‖
  have hclocks := passage_path_clock_facts hθ hs hp
  have hqpos : 0 < ‖q‖ := by simpa [q] using hclocks.2.1
  have hQpos : 0 < ‖Q‖ := by simpa [Q] using hclocks.2.2.1
  have hL : 2 < L := by simpa [L, Q] using hclocks.2.2.2.1
  have hL0 : 0 ≤ L := by linarith
  have hQone : 1 ≤ ‖Q‖ := by
    have hQre := hclocks.2.2.2.2
    have hM' : 1 ≤ M := hM
    have hQre' : 1 < Q.re := by nlinarith [hQre, hM', hL]
    linarith [Complex.re_le_norm Q]
  have hgeom := passage_action_path_data hθ hM hs hε0 hε hp hτ
  rcases hgeom with ⟨hAroom, hAq, hQA, hfrom, hto, hfirst, hlast⟩
  have hpath := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
  have hwlo : ‖q‖ / 3 ≤ ‖w‖ := by simpa [q, w] using hpath.2.1
  have hwhi : ‖w‖ ≤ 3 * ‖Q‖ := by simpa [Q, w] using hpath.2.2.1
  have hceq : complexAction q δ w = A := by simpa [q, δ, w, A] using hpath.2.2.2.1
  have hqone : 1 ≤ ‖q‖ := by
    have h := Complex.re_le_norm q
    have hq3 : 3 < q.re := by simpa [q] using hclocks.1
    linarith
  have hwthird : (1 / 3 : ℝ) ≤ ‖w‖ := by nlinarith [hwlo, hqone]
  have hratioLow : (1 : ℝ) / (3 * ‖Q‖) ≤ ‖w‖ / ‖Q‖ := by
    rw [le_div_iff₀ hQpos]
    calc
      (1 / (3 * ‖Q‖)) * ‖Q‖ = 1 / 3 := by field_simp
      _ ≤ ‖w‖ := hwthird
  have hratioHigh : ‖w‖ / ‖Q‖ ≤ 3 := by
    rw [div_le_iff₀ hQpos]
    nlinarith [hwhi]
  let r : ℝ := ((S.rightPower j : ℚ) : ℝ)
  let b : ℝ := |r|
  have hb : 0 ≤ b := abs_nonneg _
  have hratioPow : (‖w‖ / ‖Q‖) ^ r ≤ (3 : ℝ) ^ b * ‖Q‖ ^ b := by
    by_cases hrneg : r < 0
    · have hpow : (‖w‖ / ‖Q‖) ^ r ≤ (1 / (3 * ‖Q‖) : ℝ) ^ r :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hratioLow hrneg.le
      have hpowid : (1 / (3 * ‖Q‖) : ℝ) ^ r =
          (3 : ℝ) ^ b * ‖Q‖ ^ b := by
        calc
          (1 / (3 * ‖Q‖) : ℝ) ^ r =
              ((3 * ‖Q‖)⁻¹ : ℝ) ^ r := by norm_num
          _ = (3 * ‖Q‖) ^ (-r) := by rw [← Real.rpow_neg_eq_inv_rpow]
          _ = (3 : ℝ) ^ b * ‖Q‖ ^ b := by
            change (3 * ‖Q‖) ^ (-r) = (3 : ℝ) ^ |r| * ‖Q‖ ^ |r|
            rw [Real.mul_rpow (by norm_num) (by positivity), abs_of_neg hrneg]
      exact hpow.trans_eq hpowid
    · have hrnonneg : 0 ≤ r := le_of_not_gt hrneg
      calc
        (‖w‖ / ‖Q‖) ^ r ≤ (3 : ℝ) ^ r :=
          Real.rpow_le_rpow (by positivity) hratioHigh hrnonneg
        _ = (3 : ℝ) ^ b := by
          change (3 : ℝ) ^ r = (3 : ℝ) ^ |r|
          rw [abs_of_nonneg hrnonneg]
        _ ≤ (3 : ℝ) ^ b * ‖Q‖ ^ b := by
          simpa using mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hQone hb)
            (Real.rpow_nonneg (by norm_num) b)
  have hto' := hto hτle
  have hweightOne : (1 : ℝ) ≤ (S.right.weight j : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (S.right.positive j)
  have hdecay : Real.exp (-(S.right.weight j : ℝ) * (Q - A).re) ≤
      Real.exp (-M * L) := by
    apply Real.exp_le_exp.mpr
    have hQA : 0 ≤ (Q - A).re := by simpa [Q, A] using hQA
    have hscaled := mul_nonneg (sub_nonneg.mpr hweightOne) hQA
    nlinarith [hto']
  have hpowerdecay := passage_power_decay_bound hQpos (by rfl) hL0 hb
    (by simpa [b, r] using hmargin)
  have hweight : ‖Complex.exp (-(S.right.weight j : ℂ) * (Q - A))‖ =
      Real.exp (-(S.right.weight j : ℝ) * (Q - A).re) :=
    passage_natWeight_exp_norm _ _
  have hprofileNorm : ‖passageRightProfiles S q Q δ w d j‖ =
      ‖d j‖ * (‖w‖ / ‖Q‖) ^ r *
        Real.exp (-(S.right.weight j : ℝ) * (Q - A).re) := by
    rw [passageRightProfiles, hceq, norm_mul, norm_mul,
      passage_complexPow_norm (by positivity) hQpos, hweight]
  have hwhole :
      (‖w‖ / ‖Q‖) ^ r *
          Real.exp (-(S.right.weight j : ℝ) * (Q - A).re) ≤
        (3 : ℝ) ^ b * ‖Q‖ ^ (-2 : ℝ) := by
    calc
      _ ≤ (‖w‖ / ‖Q‖) ^ r * Real.exp (-M * L) :=
        mul_le_mul_of_nonneg_left hdecay (Real.rpow_nonneg (by positivity) _)
      _ ≤ ((3 : ℝ) ^ b * ‖Q‖ ^ b) * Real.exp (-M * L) :=
        mul_le_mul_of_nonneg_right hratioPow (Real.exp_nonneg _)
      _ = (3 : ℝ) ^ b * (‖Q‖ ^ b * Real.exp (-M * L)) := by ring
      _ ≤ (3 : ℝ) ^ b * ‖Q‖ ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpowerdecay (Real.rpow_nonneg (by norm_num) _)
  calc
    ‖passageRightProfiles S q Q δ w d j‖ =
        ‖d j‖ * (‖w‖ / ‖Q‖) ^ r *
          Real.exp (-(S.right.weight j : ℝ) * (Q - A).re) := hprofileNorm
    _ = ‖d j‖ * ((‖w‖ / ‖Q‖) ^ r *
          Real.exp (-(S.right.weight j : ℝ) * (Q - A).re)) := by ring
    _ ≤ ‖d j‖ * ((3 : ℝ) ^ b * ‖Q‖ ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hwhole (norm_nonneg _)
    _ ≤ ‖d‖ * ((3 : ℝ) ^ b * ‖Q‖ ^ (-2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm d j)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
    _ = (3 : ℝ) ^ b * ‖d‖ * ‖Q‖ ^ (-2 : ℝ) := by ring

set_option maxHeartbeats 800000 in
private lemma passage_left_profiles_le {S : AdditiveBSpec} {θ s ε : ℝ}
    (hθ : 3 ≤ θ) (hs : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (e : ComplexSpace S.left.count) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖passageLeftProfiles S p.1 p.2.1
      (additiveBPassagePath (passageMargin (additiveBRoomData S))
        p.1 p.2.1 p.2.2 τ) e‖ ≤
      passageFastProfileFactor (additiveBRoomData S) * ‖e‖ := by
  let D := additiveBRoomData S
  let M := passageMargin D
  let Q := p.2.2
  have hM : 1 ≤ M := passageMargin_one_le D
  have hP : 0 ≤ passageFastProfileFactor D := (passageFastProfileFactor_pos D).le
  have hbound : 0 ≤ passageFastProfileFactor D * ‖e‖ :=
    mul_nonneg hP (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hbound]
  intro j
  by_cases hτle : τ ≤ 1 / 3
  · have hslot := passage_left_endpoint_profile_le hθ hM hs hε0 hε hp hτ hτle j e
    have hclocks := passage_path_clock_facts hθ hs hp
    have hQpos : 0 < ‖Q‖ := by simpa [Q] using hclocks.2.2.1
    have hL : 2 < Real.log ‖Q‖ := hclocks.2.2.2.1
    have hx : 3 * τ ∈ Icc (0 : ℝ) 1 := by
      constructor
      · have ht := hτ.1
        nlinarith
      · have ht := hτ.2
        nlinarith
    have hstep := passage_smoothStep_mem_Icc hx
    have harg : 0 ≤ smoothStep (3 * τ) * (M * Real.log ‖Q‖) :=
      mul_nonneg hstep.1 (mul_nonneg (by linarith) (by linarith))
    have hexp : Real.exp (-(smoothStep (3 * τ) *
        (M * Real.log ‖Q‖)) / 2) ≤ 1 := by
      calc
        Real.exp (-(smoothStep (3 * τ) * (M * Real.log ‖Q‖)) / 2) ≤
            Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [harg])
        _ = 1 := by simp
    have hcoef : 0 ≤ passageFastPowerFactor M (S.leftPower j) * ‖e‖ :=
      mul_nonneg (passageFastPowerFactor_nonneg M _ (by linarith)) (norm_nonneg _)
    have hslot' :
        ‖passageLeftProfiles S p.1 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e j‖ ≤
          passageFastPowerFactor M (S.leftPower j) * ‖e‖ := by
      calc
        _ ≤ passageFastPowerFactor M (S.leftPower j) * ‖e‖ *
            Real.exp (-(smoothStep (3 * τ) * (M * Real.log ‖Q‖)) / 2) := hslot
        _ ≤ passageFastPowerFactor M (S.leftPower j) * ‖e‖ :=
          (mul_le_mul_of_nonneg_left hexp hcoef).trans_eq (by simp)
    have hfac := passageFastPowerFactor_le_left D j
    calc
      ‖passageLeftProfiles S p.1 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e j‖ ≤
          passageFastPowerFactor M (S.leftPower j) * ‖e‖ := by simpa [D, M] using hslot'
      _ ≤ passageFastProfileFactor D * ‖e‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  · have hτge : 1 / 3 ≤ τ := by
      by_contra hn
      have hlt : τ < 1 / 3 := lt_of_not_ge hn
      exact hτle hlt.le
    have hmargin := passageMargin_ge_left_power D j
    have hslot := passage_left_nonendpoint_profile_le hθ hM hs hε0 hε hp hτ hτge j e hmargin
    have hclocks := passage_path_clock_facts hθ hs hp
    have hQpos : 0 < ‖Q‖ := by simpa [Q] using hclocks.2.2.1
    have hQone : 1 ≤ ‖Q‖ := by
      have hQre := hclocks.2.2.2.2
      have hQre' : 1 < Q.re := by nlinarith [hQre, hM, hclocks.2.2.2.1]
      linarith [Complex.re_le_norm Q]
    have hQpow : ‖Q‖ ^ (-2 : ℝ) ≤ 1 := by
      calc
        ‖Q‖ ^ (-2 : ℝ) ≤ ‖Q‖ ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hQone (by norm_num)
        _ = 1 := by simp
    have hb : 0 ≤ |((S.leftPower j : ℚ) : ℝ)| := abs_nonneg _
    have hthree := passageFastPowerFactor_ge_three M (S.leftPower j) hM
    calc
      ‖passageLeftProfiles S p.1 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e j‖ ≤
          (3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖ *
            ‖Q‖ ^ (-2 : ℝ) := by simpa [Q] using hslot
      _ ≤ (3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖ := by
        calc
          (3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖ * ‖Q‖ ^ (-2 : ℝ) =
              ((3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖) * ‖Q‖ ^ (-2 : ℝ) := by ring
          _ ≤ ((3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖) * 1 :=
          mul_le_mul_of_nonneg_left hQpow
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _))
          _ = (3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖ := by simp
      _ ≤ passageFastPowerFactor M (S.leftPower j) * ‖e‖ :=
        mul_le_mul_of_nonneg_right hthree (norm_nonneg _)
      _ ≤ passageFastProfileFactor D * ‖e‖ :=
        mul_le_mul_of_nonneg_right (passageFastPowerFactor_le_left D j) (norm_nonneg _)

set_option maxHeartbeats 800000 in
private lemma passage_right_profiles_le {S : AdditiveBSpec} {θ s ε : ℝ}
    (hθ : 3 ≤ θ) (hs : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (d : ComplexSpace S.right.count) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖passageRightProfiles S p.1 p.2.2 p.2.1
      (additiveBPassagePath (passageMargin (additiveBRoomData S))
        p.1 p.2.1 p.2.2 τ) d‖ ≤
      passageFastProfileFactor (additiveBRoomData S) * ‖d‖ := by
  let D := additiveBRoomData S
  let M := passageMargin D
  let Q := p.2.2
  have hM : 1 ≤ M := passageMargin_one_le D
  have hP : 0 ≤ passageFastProfileFactor D := (passageFastProfileFactor_pos D).le
  have hbound : 0 ≤ passageFastProfileFactor D * ‖d‖ :=
    mul_nonneg hP (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hbound]
  intro j
  by_cases hτle : τ ≤ 2 / 3
  · have hslot := passage_right_nonendpoint_profile_le hθ hM hs hε0 hε hp hτ hτle j d
      (passageMargin_ge_right_power D j)
    have hclocks := passage_path_clock_facts hθ hs hp
    have hQpos : 0 < ‖Q‖ := by simpa [Q] using hclocks.2.2.1
    have hQone : 1 ≤ ‖Q‖ := by
      have hQre := hclocks.2.2.2.2
      have hQre' : 1 < Q.re := by nlinarith [hQre, hM, hclocks.2.2.2.1]
      linarith [Complex.re_le_norm Q]
    have hQpow : ‖Q‖ ^ (-2 : ℝ) ≤ 1 := by
      calc
        ‖Q‖ ^ (-2 : ℝ) ≤ ‖Q‖ ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hQone (by norm_num)
        _ = 1 := by simp
    have hthree := passageFastPowerFactor_ge_three M (S.rightPower j) hM
    calc
      ‖passageRightProfiles S p.1 p.2.2 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d j‖ ≤
          (3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖ *
            ‖Q‖ ^ (-2 : ℝ) := by simpa [Q] using hslot
      _ ≤ (3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖ := by
        calc
          (3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖ * ‖Q‖ ^ (-2 : ℝ) =
              ((3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖) * ‖Q‖ ^ (-2 : ℝ) := by ring
          _ ≤ ((3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖) * 1 :=
          mul_le_mul_of_nonneg_left hQpow
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _))
          _ = (3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖ := by simp
      _ ≤ passageFastPowerFactor M (S.rightPower j) * ‖d‖ :=
        mul_le_mul_of_nonneg_right hthree (norm_nonneg _)
      _ ≤ passageFastProfileFactor D * ‖d‖ :=
        mul_le_mul_of_nonneg_right (passageFastPowerFactor_le_right D j) (norm_nonneg _)
  · have hτge : 2 / 3 ≤ τ := by
      by_contra hn
      have hlt : τ < 2 / 3 := lt_of_not_ge hn
      exact hτle hlt.le
    have hslot := passage_right_endpoint_profile_le hθ hM hs hε0 hε hp hτ hτge j d
    have hclocks := passage_path_clock_facts hθ hs hp
    have hQpos : 0 < ‖Q‖ := by simpa [Q] using hclocks.2.2.1
    have hL : 2 < Real.log ‖Q‖ := hclocks.2.2.2.1
    have hx : 3 * τ - 2 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · have ht := hτge
        nlinarith
      · have ht := hτ.2
        nlinarith
    have hstep := passage_smoothStep_mem_Icc hx
    have htail : 0 ≤ 1 - smoothStep (3 * τ - 2) := by linarith [hstep.2]
    have harg : 0 ≤ (1 - smoothStep (3 * τ - 2)) *
        (M * Real.log ‖Q‖) :=
      mul_nonneg htail (mul_nonneg (by linarith) (by linarith))
    have hexp : Real.exp (-((1 - smoothStep (3 * τ - 2)) *
        (M * Real.log ‖Q‖)) / 2) ≤ 1 := by
      calc
        Real.exp (-((1 - smoothStep (3 * τ - 2)) * (M * Real.log ‖Q‖)) / 2) ≤
            Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [harg])
        _ = 1 := by simp
    have hcoef : 0 ≤ passageFastPowerFactor M (S.rightPower j) * ‖d‖ :=
      mul_nonneg (passageFastPowerFactor_nonneg M _ (by linarith)) (norm_nonneg _)
    have hslot' :
        ‖passageRightProfiles S p.1 p.2.2 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d j‖ ≤
          passageFastPowerFactor M (S.rightPower j) * ‖d‖ := by
      calc
        _ ≤ passageFastPowerFactor M (S.rightPower j) * ‖d‖ *
            Real.exp (-((1 - smoothStep (3 * τ - 2)) *
              (M * Real.log ‖Q‖)) / 2) := hslot
        _ ≤ passageFastPowerFactor M (S.rightPower j) * ‖d‖ :=
          (mul_le_mul_of_nonneg_left hexp hcoef).trans_eq (by simp)
    calc
      ‖passageRightProfiles S p.1 p.2.2 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d j‖ ≤
          passageFastPowerFactor M (S.rightPower j) * ‖d‖ := by simpa [D, M] using hslot'
      _ ≤ passageFastProfileFactor D * ‖d‖ :=
        mul_le_mul_of_nonneg_right (passageFastPowerFactor_le_right D j) (norm_nonneg _)

private lemma passage_leftProfiles_continuousOn {S : AdditiveBSpec} {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (e : ComplexSpace S.left.count) :
    ContinuousOn (fun τ : ℝ => passageLeftProfiles S p.1 p.2.1
      (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e) (Icc (0 : ℝ) 1) := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let w := fun τ : ℝ => additiveBPassagePath M q δ Q τ
  let A := fun τ : ℝ => additiveBActionPath M q Q τ
  let candidate : ℝ → ComplexSpace S.left.count := fun τ j =>
    e j * Complex.exp (((S.leftPower j : ℚ) : ℂ) *
      (Complex.log (w τ) - Complex.log q)) *
      Complex.exp (-(S.left.weight j : ℂ) * (A τ - q))
  have hw : ContinuousOn w (Icc (0 : ℝ) 1) :=
    passage_path_continuousOn hθ hM hs hε0 hε hp
  have hlog : ContinuousOn (fun τ => Complex.log (w τ)) (Icc (0 : ℝ) 1) :=
    hw.clog fun τ hτ => passage_path_mem_slitPlane hθ hM hs hε0 hε hp hτ
  have hA : ContinuousOn A (Icc (0 : ℝ) 1) :=
    (additiveBActionPath_continuous M q Q).continuousOn
  have hcandidate : ContinuousOn candidate (Icc (0 : ℝ) 1) := by
    fun_prop
  have heq : ∀ τ ∈ Icc (0 : ℝ) 1,
      passageLeftProfiles S q δ (w τ) e = candidate τ := by
    intro τ hτ
    have hceq := (additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ).2.2.2.1
    funext j
    simp only [passageLeftProfiles, candidate]
    have hceq' : complexAction q δ (w τ) = A τ := by
      simpa [q, δ, w, A] using hceq
    rw [hceq']
  have hcont := ContinuousOn.congr hcandidate heq
  simpa [q, δ, Q, w] using hcont

private lemma passage_rightProfiles_continuousOn {S : AdditiveBSpec} {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (d : ComplexSpace S.right.count) :
    ContinuousOn (fun τ : ℝ => passageRightProfiles S p.1 p.2.2 p.2.1
      (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d) (Icc (0 : ℝ) 1) := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let w := fun τ : ℝ => additiveBPassagePath M q δ Q τ
  let A := fun τ : ℝ => additiveBActionPath M q Q τ
  let candidate : ℝ → ComplexSpace S.right.count := fun τ j =>
    d j * Complex.exp (((S.rightPower j : ℚ) : ℂ) *
      (Complex.log (w τ) - Complex.log Q)) *
      Complex.exp (-(S.right.weight j : ℂ) * (Q - A τ))
  have hw : ContinuousOn w (Icc (0 : ℝ) 1) :=
    passage_path_continuousOn hθ hM hs hε0 hε hp
  have hlog : ContinuousOn (fun τ => Complex.log (w τ)) (Icc (0 : ℝ) 1) :=
    hw.clog fun τ hτ => passage_path_mem_slitPlane hθ hM hs hε0 hε hp hτ
  have hA : ContinuousOn A (Icc (0 : ℝ) 1) :=
    (additiveBActionPath_continuous M q Q).continuousOn
  have hcandidate : ContinuousOn candidate (Icc (0 : ℝ) 1) := by
    fun_prop
  have heq : ∀ τ ∈ Icc (0 : ℝ) 1,
      passageRightProfiles S q Q δ (w τ) d = candidate τ := by
    intro τ hτ
    have hceq := (additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ).2.2.2.1
    funext j
    simp only [passageRightProfiles, candidate]
    have hceq' : complexAction q δ (w τ) = A τ := by
      simpa [q, δ, w, A] using hceq
    rw [hceq']
  have hcont := ContinuousOn.congr hcandidate heq
  simpa [q, δ, Q, w] using hcont

private lemma passage_path_deriv_continuousOn {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε) :
    ContinuousOn (fun τ : ℝ =>
      additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ) (Icc (0 : ℝ) 1) := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let w := fun τ : ℝ => additiveBPassagePath M q δ Q τ
  let Aderiv := fun τ : ℝ => additiveBActionPathDeriv M q Q τ
  have hw : ContinuousOn w (Icc (0 : ℝ) 1) :=
    passage_path_continuousOn hθ hM hs hε0 hε hp
  have hAderiv : ContinuousOn Aderiv (Icc (0 : ℝ) 1) :=
    (additiveBActionPathDeriv_continuous M q Q).continuousOn
  have hwnonzero : ∀ τ ∈ Icc (0 : ℝ) 1, w τ ≠ 0 := by
    intro τ hτ
    have hclock := passage_path_clock_facts hθ hs hp
    have hqpos : 0 < ‖q‖ := by simpa [q] using hclock.2.1
    have hdata := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
    have hlow : ‖q‖ / 3 ≤ ‖w τ‖ := by simpa [q, w] using hdata.2.1
    have hwpos : 0 < ‖w τ‖ := lt_of_lt_of_le (div_pos hqpos (by norm_num)) hlow
    exact norm_pos_iff.mp hwpos
  have hquot : ContinuousOn (fun τ : ℝ => δ * q / w τ) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div hw hwnonzero
  have hden : ContinuousOn (fun τ : ℝ => 1 + δ * q / w τ) (Icc (0 : ℝ) 1) :=
    continuousOn_const.add hquot
  have hdenNZ : ∀ τ ∈ Icc (0 : ℝ) 1, 1 + δ * q / w τ ≠ 0 := by
    intro τ hτ
    have hclock := passage_path_clock_facts hθ hs hp
    have hqpos : 0 < ‖q‖ := by simpa [q] using hclock.2.1
    have hdata := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
    have hlow : ‖q‖ / 3 ≤ ‖w τ‖ := by simpa [q, w] using hdata.2.1
    have hwpos : 0 < ‖w τ‖ := lt_of_lt_of_le (div_pos hqpos (by norm_num)) hlow
    have hratio : ‖q‖ / ‖w τ‖ ≤ 3 := by
      rw [div_le_iff₀ hwpos]
      nlinarith [hlow]
    have hδ : ‖δ‖ ≤ 1 / 1024 := le_of_lt hp.2
    have hz : ‖δ * q / w τ‖ ≤ 3 / 1024 := by
      rw [Complex.norm_div, Complex.norm_mul]
      calc
        ‖δ‖ * ‖q‖ / ‖w τ‖ = ‖δ‖ * (‖q‖ / ‖w τ‖) := by ring
        _ ≤ (1 / 1024) * 3 := mul_le_mul hδ hratio (by positivity) (by norm_num)
        _ = 3 / 1024 := by ring
    have htri : 1 ≤ ‖1 + δ * q / w τ‖ + ‖δ * q / w τ‖ := by
      have h := norm_add_le (1 + δ * q / w τ) (-(δ * q / w τ))
      have heq : (1 + δ * q / w τ) + (-(δ * q / w τ)) = (1 : ℂ) := by ring
      rw [heq, norm_one, norm_neg] at h
      exact h
    have hdenpos : 1 / 2 ≤ ‖1 + δ * q / w τ‖ := by nlinarith
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hdenpos)
  have hcont : ContinuousOn (fun τ : ℝ => Aderiv τ / (1 + δ * q / w τ))
      (Icc (0 : ℝ) 1) := hAderiv.div hden hdenNZ
  simpa [additiveBPassagePathDeriv, w, Aderiv] using hcont

private lemma passage_fast_integrand_continuousOn {S : AdditiveBSpec} {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (e : ComplexSpace S.left.count) (d : ComplexSpace S.right.count) :
    ContinuousOn (fun τ : ℝ =>
      (‖passageLeftProfiles S p.1 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e‖ +
        ‖passageRightProfiles S p.1 p.2.2 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d‖) *
        ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖)
      (Icc (0 : ℝ) 1) := by
  have hleft := passage_leftProfiles_continuousOn hθ hM hs hε0 hε hp e
  have hright := passage_rightProfiles_continuousOn hθ hM hs hε0 hε hp d
  have hspeed := passage_path_deriv_continuousOn hθ hM hs hε0 hε hp
  exact (hleft.norm.add hright.norm).mul hspeed.norm

private lemma passage_path_speed_le_two_action_deriv {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
      2 * ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ := by
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let w := additiveBPassagePath M q δ Q τ
  have hclock := passage_path_clock_facts hθ hs hp
  have hqpos : 0 < ‖q‖ := by simpa [q] using hclock.2.1
  have hdata := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
  have hwlo : ‖q‖ / 3 ≤ ‖w‖ := by simpa [q, w] using hdata.2.1
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (div_pos hqpos (by norm_num)) hwlo
  have hratio : ‖q‖ / ‖w‖ ≤ 3 := by
    rw [div_le_iff₀ hwpos]
    nlinarith [hwlo]
  have hδ : ‖δ‖ ≤ 1 / 1024 := le_of_lt hp.2
  have hz : ‖δ * q / w‖ ≤ 3 / 1024 := by
    rw [Complex.norm_div, Complex.norm_mul]
    calc
      ‖δ‖ * ‖q‖ / ‖w‖ = ‖δ‖ * (‖q‖ / ‖w‖) := by ring
      _ ≤ (1 / 1024) * 3 := mul_le_mul hδ hratio (by positivity) (by norm_num)
      _ = 3 / 1024 := by ring
  have htri : 1 ≤ ‖1 + δ * q / w‖ + ‖δ * q / w‖ := by
    have h := norm_add_le (1 + δ * q / w) (-(δ * q / w))
    have heq : (1 + δ * q / w) + (-(δ * q / w)) = (1 : ℂ) := by ring
    rw [heq, norm_one, norm_neg] at h
    exact h
  have hden : 1 / 2 ≤ ‖1 + δ * q / w‖ := by nlinarith
  rw [additiveBPassagePathDeriv, Complex.norm_div]
  calc
    ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ /
        ‖1 + p.2.1 * p.1 / additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ ≤
      ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ / (1 / 2) := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
        simpa [q, δ, w] using hden
    _ = 2 * ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ := by ring

set_option maxHeartbeats 800000 in
private lemma passage_left_endpoint_profiles_le {S : AdditiveBSpec} {θ s ε : ℝ}
    (hθ : 3 ≤ θ) (hs : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (e : ComplexSpace S.left.count) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hτle : τ ≤ 1 / 3) :
    ‖passageLeftProfiles S p.1 p.2.1
      (additiveBPassagePath (passageMargin (additiveBRoomData S))
        p.1 p.2.1 p.2.2 τ) e‖ ≤
      passageFastProfileFactor (additiveBRoomData S) * ‖e‖ *
        Real.exp (-(smoothStep (3 * τ) *
          (passageMargin (additiveBRoomData S) * Real.log ‖p.2.2‖)) / 2) := by
  let D := additiveBRoomData S
  let M := passageMargin D
  let Q := p.2.2
  have hM : 1 ≤ M := passageMargin_one_le D
  have hbound : 0 ≤ passageFastProfileFactor D * ‖e‖ *
      Real.exp (-(smoothStep (3 * τ) * (M * Real.log ‖Q‖)) / 2) := by
    exact mul_nonneg
      (mul_nonneg (le_of_lt (passageFastProfileFactor_pos D)) (norm_nonneg _))
      (Real.exp_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hbound]
  intro j
  have hslot := passage_left_endpoint_profile_le hθ hM hs hε0 hε hp hτ hτle j e
  have hfac := passageFastPowerFactor_le_left D j
  have hcoef : passageFastPowerFactor M (S.leftPower j) * ‖e‖ ≤
      passageFastProfileFactor D * ‖e‖ := by
    exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  calc
    ‖passageLeftProfiles S p.1 p.2.1
        (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e j‖ ≤
        passageFastPowerFactor M (S.leftPower j) * ‖e‖ *
          Real.exp (-(smoothStep (3 * τ) * (M * Real.log ‖Q‖)) / 2) := hslot
    _ ≤ passageFastProfileFactor D * ‖e‖ *
          Real.exp (-(smoothStep (3 * τ) * (M * Real.log ‖Q‖)) / 2) := by
      have := mul_le_mul_of_nonneg_right hcoef
        (Real.exp_nonneg (-(smoothStep (3 * τ) * (M * Real.log ‖Q‖)) / 2))
      simpa [mul_assoc] using this

set_option maxHeartbeats 800000 in
private lemma passage_left_nonendpoint_profiles_le {S : AdditiveBSpec} {θ s ε : ℝ}
    (hθ : 3 ≤ θ) (hs : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (e : ComplexSpace S.left.count) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hτge : 1 / 3 ≤ τ) :
    ‖passageLeftProfiles S p.1 p.2.1
      (additiveBPassagePath (passageMargin (additiveBRoomData S))
        p.1 p.2.1 p.2.2 τ) e‖ ≤
      passageFastProfileFactor (additiveBRoomData S) * ‖e‖ *
        ‖p.2.2‖ ^ (-2 : ℝ) := by
  let D := additiveBRoomData S
  let M := passageMargin D
  let Q := p.2.2
  have hM : 1 ≤ M := passageMargin_one_le D
  have hbound : 0 ≤ passageFastProfileFactor D * ‖e‖ * ‖Q‖ ^ (-2 : ℝ) :=
    mul_nonneg
      (mul_nonneg (le_of_lt (passageFastProfileFactor_pos D)) (norm_nonneg _))
      (Real.rpow_nonneg (by positivity) _)
  rw [pi_norm_le_iff_of_nonneg hbound]
  intro j
  have hslot := passage_left_nonendpoint_profile_le hθ hM hs hε0 hε hp hτ hτge j e
    (passageMargin_ge_left_power D j)
  have hfac := passageFastPowerFactor_ge_three M (S.leftPower j) hM
  have hcoord : (3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖ ≤
      passageFastPowerFactor M (S.leftPower j) * ‖e‖ :=
    mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  calc
    ‖passageLeftProfiles S p.1 p.2.1
        (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e j‖ ≤
        (3 : ℝ) ^ |((S.leftPower j : ℚ) : ℝ)| * ‖e‖ * ‖Q‖ ^ (-2 : ℝ) := by
      simpa [Q] using hslot
    _ ≤ passageFastPowerFactor M (S.leftPower j) * ‖e‖ * ‖Q‖ ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoord (Real.rpow_nonneg (by positivity) _)
    _ ≤ passageFastProfileFactor D * ‖e‖ * ‖Q‖ ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (passageFastPowerFactor_le_left D j) (norm_nonneg _))
        (Real.rpow_nonneg (by positivity) _)

set_option maxHeartbeats 800000 in
private lemma passage_right_endpoint_profiles_le {S : AdditiveBSpec} {θ s ε : ℝ}
    (hθ : 3 ≤ θ) (hs : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (d : ComplexSpace S.right.count) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hτge : 2 / 3 ≤ τ) :
    ‖passageRightProfiles S p.1 p.2.2 p.2.1
      (additiveBPassagePath (passageMargin (additiveBRoomData S))
        p.1 p.2.1 p.2.2 τ) d‖ ≤
      passageFastProfileFactor (additiveBRoomData S) * ‖d‖ *
        Real.exp (-((1 - smoothStep (3 * τ - 2)) *
          (passageMargin (additiveBRoomData S) * Real.log ‖p.2.2‖)) / 2) := by
  let D := additiveBRoomData S
  let M := passageMargin D
  let Q := p.2.2
  have hM : 1 ≤ M := passageMargin_one_le D
  have hclocks := passage_path_clock_facts hθ
    (s := s) (ε := ε) (M := M) hs hp
  have hL : 2 < Real.log ‖Q‖ := by simpa [Q] using hclocks.2.2.2.1
  have hx : 3 * τ - 2 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have ht := hτge
      nlinarith
    · have ht := hτ.2
      nlinarith
  have hstep := passage_smoothStep_mem_Icc hx
  have htail : 0 ≤ 1 - smoothStep (3 * τ - 2) := by linarith [hstep.2]
  have harg : 0 ≤ (1 - smoothStep (3 * τ - 2)) *
      (M * Real.log ‖Q‖) :=
    mul_nonneg htail (mul_nonneg (by linarith) (by linarith))
  have hexp : Real.exp (-((1 - smoothStep (3 * τ - 2)) *
      (M * Real.log ‖Q‖)) / 2) ≤ 1 := by
    calc
      Real.exp (-((1 - smoothStep (3 * τ - 2)) * (M * Real.log ‖Q‖)) / 2) ≤
          Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [harg])
      _ = 1 := by simp
  have hbound : 0 ≤ passageFastProfileFactor D * ‖d‖ *
      Real.exp (-((1 - smoothStep (3 * τ - 2)) *
        (M * Real.log ‖Q‖)) / 2) := by
    exact mul_nonneg
      (mul_nonneg (le_of_lt (passageFastProfileFactor_pos D)) (norm_nonneg _))
      (Real.exp_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hbound]
  intro j
  have hslot := passage_right_endpoint_profile_le hθ hM hs hε0 hε hp hτ hτge j d
  have hfac := passageFastPowerFactor_le_right D j
  have hcoef : passageFastPowerFactor M (S.rightPower j) * ‖d‖ ≤
      passageFastProfileFactor D * ‖d‖ :=
    mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  calc
    ‖passageRightProfiles S p.1 p.2.2 p.2.1
        (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d j‖ ≤
        passageFastPowerFactor M (S.rightPower j) * ‖d‖ *
          Real.exp (-((1 - smoothStep (3 * τ - 2)) *
            (M * Real.log ‖Q‖)) / 2) := hslot
    _ ≤ passageFastProfileFactor D * ‖d‖ *
          Real.exp (-((1 - smoothStep (3 * τ - 2)) *
            (M * Real.log ‖Q‖)) / 2) := by
      have := mul_le_mul_of_nonneg_right hcoef
        (Real.exp_nonneg (-((1 - smoothStep (3 * τ - 2)) *
          (M * Real.log ‖Q‖)) / 2))
      simpa [mul_assoc] using this

set_option maxHeartbeats 800000 in
private lemma passage_right_nonendpoint_profiles_le {S : AdditiveBSpec} {θ s ε : ℝ}
    (hθ : 3 ≤ θ) (hs : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (d : ComplexSpace S.right.count) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hτle : τ ≤ 2 / 3) :
    ‖passageRightProfiles S p.1 p.2.2 p.2.1
      (additiveBPassagePath (passageMargin (additiveBRoomData S))
        p.1 p.2.1 p.2.2 τ) d‖ ≤
      passageFastProfileFactor (additiveBRoomData S) * ‖d‖ *
        ‖p.2.2‖ ^ (-2 : ℝ) := by
  let D := additiveBRoomData S
  let M := passageMargin D
  let Q := p.2.2
  have hM : 1 ≤ M := passageMargin_one_le D
  have hbound : 0 ≤ passageFastProfileFactor D * ‖d‖ * ‖Q‖ ^ (-2 : ℝ) := by
    exact mul_nonneg
      (mul_nonneg (le_of_lt (passageFastProfileFactor_pos D)) (norm_nonneg _))
      (Real.rpow_nonneg (by positivity) _)
  rw [pi_norm_le_iff_of_nonneg hbound]
  intro j
  have hslot := passage_right_nonendpoint_profile_le hθ hM hs hε0 hε hp hτ hτle j d
    (passageMargin_ge_right_power D j)
  have hfac := passageFastPowerFactor_ge_three M (S.rightPower j) hM
  have hcoord : (3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖ ≤
      passageFastPowerFactor M (S.rightPower j) * ‖d‖ :=
    mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  calc
    ‖passageRightProfiles S p.1 p.2.2 p.2.1
        (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d j‖ ≤
        (3 : ℝ) ^ |((S.rightPower j : ℚ) : ℝ)| * ‖d‖ * ‖Q‖ ^ (-2 : ℝ) := by
      simpa [Q] using hslot
    _ ≤ passageFastPowerFactor M (S.rightPower j) * ‖d‖ * ‖Q‖ ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right hcoord (Real.rpow_nonneg (by positivity) _)
    _ ≤ passageFastProfileFactor D * ‖d‖ * ‖Q‖ ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (passageFastPowerFactor_le_right D j) (norm_nonneg _))
        (Real.rpow_nonneg (by positivity) _)

private lemma passage_action_first_deriv_bound {M : ℝ} {q Q : ℂ} {τ : ℝ}
    (hM : 0 ≤ M) (hQre : 0 < Q.re) (hL : 2 < Real.log ‖Q‖)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτle : τ ≤ 1 / 3) :
    ‖additiveBActionPathDeriv M q Q τ‖ ≤
      6 * smoothStepDeriv (3 * τ) * M * Real.log ‖Q‖ := by
  let L := Real.log ‖Q‖
  have hx : 3 * τ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have ht := hτ.1
      nlinarith
    · have ht := hτ.2
      nlinarith
  have hsd := passage_smoothStepDeriv_mem_Icc hx
  have hsd0 : 0 ≤ smoothStepDeriv (3 * τ) := hsd.1
  have hlog := passage_complexLog_norm_le hQre hL
  have hderiv : additiveBActionPathDeriv M q Q τ =
      (3 * smoothStepDeriv (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q) := by
    have hfirst : τ ≤ (3 : ℝ)⁻¹ := by simpa using hτle
    unfold additiveBActionPathDeriv
    simp only [one_div]
    rw [if_pos hfirst]
  have h3 : ‖(3 * smoothStepDeriv (3 * τ) : ℂ)‖ =
      3 * smoothStepDeriv (3 * τ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsd0]
    norm_num
  have hMnorm : ‖(M : ℂ)‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg hM
  have hcoef : 0 ≤ 3 * smoothStepDeriv (3 * τ) * M :=
    mul_nonneg (mul_nonneg (by norm_num) hsd0) hM
  have hnorm : ‖additiveBActionPathDeriv M q Q τ‖ =
      3 * smoothStepDeriv (3 * τ) * M * ‖Complex.log Q‖ := by
    rw [hderiv, norm_mul, h3, norm_mul, hMnorm]
    ring
  have hlog' : ‖Complex.log Q‖ ≤ L + 2 := by simpa [L] using hlog
  calc
    ‖additiveBActionPathDeriv M q Q τ‖ =
        3 * smoothStepDeriv (3 * τ) * M * ‖Complex.log Q‖ := hnorm
    _ ≤ 3 * smoothStepDeriv (3 * τ) * M * (L + 2) :=
      mul_le_mul_of_nonneg_left hlog' hcoef
    _ ≤ 6 * smoothStepDeriv (3 * τ) * M * L := by
      calc
        3 * smoothStepDeriv (3 * τ) * M * (L + 2) ≤
            3 * smoothStepDeriv (3 * τ) * M * (2 * L) :=
          mul_le_mul_of_nonneg_left (by linarith [hL]) hcoef
        _ = 6 * smoothStepDeriv (3 * τ) * M * L := by ring

private lemma passage_action_last_deriv_bound {M : ℝ} {q Q : ℂ} {τ : ℝ}
    (hM : 0 ≤ M) (hQre : 0 < Q.re) (hL : 2 < Real.log ‖Q‖)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτge : 2 / 3 ≤ τ) :
    ‖additiveBActionPathDeriv M q Q τ‖ ≤
      6 * smoothStepDeriv (3 * τ - 2) * M * Real.log ‖Q‖ := by
  let L := Real.log ‖Q‖
  have hx : 3 * τ - 2 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have ht := hτge
      nlinarith
    · have ht := hτ.2
      nlinarith
  have hsd := passage_smoothStepDeriv_mem_Icc hx
  have hsd0 : 0 ≤ smoothStepDeriv (3 * τ - 2) := hsd.1
  have hlog := passage_complexLog_norm_le hQre hL
  by_cases hmid : τ ≤ 2 / 3
  · have hEq : τ = 2 / 3 := le_antisymm hmid hτge
    subst τ
    have hnot : ¬ (2 / 3 : ℝ) ≤ (3 : ℝ)⁻¹ := by norm_num
    have hle : (2 / 3 : ℝ) ≤ 2 / 3 := le_rfl
    unfold additiveBActionPathDeriv
    simp only [one_div]
    rw [if_neg hnot, if_pos hle]
    simp [smoothStepDeriv]
    norm_num
  · have hderiv : additiveBActionPathDeriv M q Q τ =
        (3 * smoothStepDeriv (3 * τ - 2) : ℂ) * ((M : ℂ) * Complex.log Q) := by
      have hfirst : ¬ τ ≤ 1 / 3 := by linarith
      have hfirst' : ¬ τ ≤ (3 : ℝ)⁻¹ := by simpa using hfirst
      unfold additiveBActionPathDeriv
      simp only [one_div]
      simp only [if_neg hfirst', if_neg hmid]
    have h3 : ‖(3 * smoothStepDeriv (3 * τ - 2) : ℂ)‖ =
        3 * smoothStepDeriv (3 * τ - 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsd0]
      norm_num
    have hMnorm : ‖(M : ℂ)‖ = M := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg hM
    have hcoef : 0 ≤ 3 * smoothStepDeriv (3 * τ - 2) * M :=
      mul_nonneg (mul_nonneg (by norm_num) hsd0) hM
    have hnorm : ‖additiveBActionPathDeriv M q Q τ‖ =
        3 * smoothStepDeriv (3 * τ - 2) * M * ‖Complex.log Q‖ := by
      rw [hderiv, norm_mul, h3, norm_mul, hMnorm]
      ring
    have hlog' : ‖Complex.log Q‖ ≤ L + 2 := by simpa [L] using hlog
    calc
      ‖additiveBActionPathDeriv M q Q τ‖ =
          3 * smoothStepDeriv (3 * τ - 2) * M * ‖Complex.log Q‖ := hnorm
      _ ≤ 3 * smoothStepDeriv (3 * τ - 2) * M * (L + 2) :=
        mul_le_mul_of_nonneg_left hlog' hcoef
      _ ≤ 6 * smoothStepDeriv (3 * τ - 2) * M * L := by
        calc
          3 * smoothStepDeriv (3 * τ - 2) * M * (L + 2) ≤
              3 * smoothStepDeriv (3 * τ - 2) * M * (2 * L) :=
            mul_le_mul_of_nonneg_left (by linarith [hL]) hcoef
          _ = 6 * smoothStepDeriv (3 * τ - 2) * M * L := by ring

private lemma passage_path_speed_global_bound {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
      18 * (1 + 2 * M) * ‖p.2.2‖ := by
  have hclock := passage_path_clock_facts hθ hs hp
  have hQpos : 0 < ‖p.2.2‖ := hclock.2.2.1
  have hQone : 1 ≤ ‖p.2.2‖ := by
    have hQre := hclock.2.2.2.2
    have hM' : 1 ≤ M := hM
    have hL : 2 < Real.log ‖p.2.2‖ := hclock.2.2.2.1
    have hQre' : 1 < p.2.2.re := by nlinarith [hQre, hM', hL]
    linarith [Complex.re_le_norm p.2.2]
  have hLle := Real.log_le_sub_one_of_pos hQpos
  have hLplus : Real.log ‖p.2.2‖ + 2 ≤ 2 * ‖p.2.2‖ := by
    nlinarith [hLle, hQone]
  have hdata := additiveBPassagePath_point_data hθ hM hs hε0 hε hp hτ
  have hM0 : 0 ≤ M := by linarith
  have hroom := hdata.2.2.2.2
  calc
    ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
        18 * (‖p.2.2‖ + M * (Real.log ‖p.2.2‖ + 2)) := hroom
    _ ≤ 18 * (1 + 2 * M) * ‖p.2.2‖ := by
      have hmul := mul_le_mul_of_nonneg_left hLplus hM0
      nlinarith [hmul]

private lemma passage_path_first_speed_le {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτle : τ ≤ 1 / 3) :
    ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
      4 * (3 * smoothStepDeriv (3 * τ) * (M * Real.log ‖p.2.2‖)) := by
  have hclock := passage_path_clock_facts hθ hs hp
  have hQre : 0 < p.2.2.re := by
    have h := hclock.2.2.2.2
    have hM' : 1 ≤ M := hM
    have hL : 2 < Real.log ‖p.2.2‖ := hclock.2.2.2.1
    have hden : 0 < 2 * M + 1 := by linarith
    have hlog : 0 < Real.log ‖p.2.2‖ := by linarith
    exact lt_trans (mul_pos hden hlog) h
  have hL : 2 < Real.log ‖p.2.2‖ := hclock.2.2.2.1
  have hM0 : 0 ≤ M := by linarith
  have haderiv := passage_action_first_deriv_bound (q := p.1) hM0 hQre hL hτ hτle
  have hspeed := passage_path_speed_le_two_action_deriv hθ hM hs hε0 hε hp hτ
  calc
    ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
        2 * ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ := hspeed
    _ ≤ 2 * (6 * smoothStepDeriv (3 * τ) * M * Real.log ‖p.2.2‖) :=
      mul_le_mul_of_nonneg_left haderiv (by norm_num)
    _ = 4 * (3 * smoothStepDeriv (3 * τ) * (M * Real.log ‖p.2.2‖)) := by ring

private lemma passage_path_last_speed_le {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτge : 2 / 3 ≤ τ) :
    ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
      4 * (3 * smoothStepDeriv (3 * τ - 2) *
        (M * Real.log ‖p.2.2‖)) := by
  by_cases hmid : τ ≤ 2 / 3
  · have hEq : τ = 2 / 3 := le_antisymm hmid hτge
    subst τ
    have hAderiv : additiveBActionPathDeriv M p.1 p.2.2 (2 / 3) = 0 := by
      have hnot : ¬ (2 / 3 : ℝ) ≤ (3 : ℝ)⁻¹ := by norm_num
      have hle : (2 / 3 : ℝ) ≤ 2 / 3 := le_rfl
      unfold additiveBActionPathDeriv
      simp only [one_div]
      rw [if_neg hnot, if_pos hle]
      norm_num [smoothStepDeriv]
    have hspeed0 : additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 (2 / 3) = 0 := by
      rw [additiveBPassagePathDeriv, hAderiv]
      simp
    rw [hspeed0]
    norm_num [smoothStepDeriv]
  · have hclock := passage_path_clock_facts hθ hs hp
    have hQre : 0 < p.2.2.re := by
      have h := hclock.2.2.2.2
      have hM' : 1 ≤ M := hM
      have hL : 2 < Real.log ‖p.2.2‖ := hclock.2.2.2.1
      have hden : 0 < 2 * M + 1 := by linarith
      have hlog : 0 < Real.log ‖p.2.2‖ := by linarith
      exact lt_trans (mul_pos hden hlog) h
    have hL : 2 < Real.log ‖p.2.2‖ := hclock.2.2.2.1
    have hM0 : 0 ≤ M := by linarith
    have haderiv := passage_action_last_deriv_bound (q := p.1) hM0 hQre hL hτ hτge
    have hspeed := passage_path_speed_le_two_action_deriv hθ hM hs hε0 hε hp hτ
    calc
      ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
          2 * ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ := hspeed
      _ ≤ 2 * (6 * smoothStepDeriv (3 * τ - 2) * M * Real.log ‖p.2.2‖) :=
        mul_le_mul_of_nonneg_left haderiv (by norm_num)
      _ = 4 * (3 * smoothStepDeriv (3 * τ - 2) *
            (M * Real.log ‖p.2.2‖)) := by ring

private lemma passage_fast_integrand_intervalIntegrable {S : AdditiveBSpec}
    {θ s ε M : ℝ} (hθ : 3 ≤ θ) (hM : 1 ≤ M)
    (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε)
    (e : ComplexSpace S.left.count) (d : ComplexSpace S.right.count) :
    IntervalIntegrable (fun τ : ℝ =>
      (‖passageLeftProfiles S p.1 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e‖ +
        ‖passageRightProfiles S p.1 p.2.2 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d‖) *
        ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖)
      MeasureTheory.volume 0 1 := by
  have hfcont : ContinuousOn (fun τ : ℝ =>
      (‖passageLeftProfiles S p.1 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) e‖ +
        ‖passageRightProfiles S p.1 p.2.2 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) d‖) *
        ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖)
      (Icc (0 : ℝ) 1) :=
    passage_fast_integrand_continuousOn hθ hM hs hε0 hε hp e d
  exact ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := 1) (by norm_num) hfcont

private lemma passage_norm_neg_two_mul_self_le_one {z : ℂ}
    (hz : 1 ≤ ‖z‖) : ‖z‖ ^ (-2 : ℝ) * ‖z‖ ≤ 1 := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  have hpow : ‖z‖ ^ (-2 : ℝ) * ‖z‖ = ‖z‖ ^ (-1 : ℝ) := by
    calc
      ‖z‖ ^ (-2 : ℝ) * ‖z‖ =
          ‖z‖ ^ (-2 : ℝ) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖z‖ ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hzpos]
        congr 1
        norm_num
  calc
    ‖z‖ ^ (-2 : ℝ) * ‖z‖ = ‖z‖ ^ (-1 : ℝ) := hpow
    _ ≤ ‖z‖ ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
    _ = 1 := by simp

private lemma passage_fast_scalar_bound {M : ℝ} (hM : 1 ≤ M) :
    8 + (2 / 3) * 18 * (1 + 2 * M) ≤ 64 * (1 + M) := by
  calc
    8 + (2 / 3) * 18 * (1 + 2 * M) = 20 + 24 * M := by ring
    _ ≤ 64 + 64 * M := by nlinarith [hM]
    _ = 64 * (1 + M) := by ring

/- Proof sketch (06-additive.tex:137–155). Write `M := passageMargin D`, `L := log ‖Q‖`,
`w τ := additiveBPassagePath M q δ Q τ`, `A τ` the action path. From `inverseAction_spec`:
`complexAction q δ (w τ) = A τ` exactly (so the fast exponents are `-(a (A τ - q))` and
`-(b (Q - A τ))`), and `‖w - A‖ ≤ ‖A‖/64`, hence `‖q‖/3 ≤ ‖w τ‖ ≤ 3‖Q‖`
(`additiveBActionPath_room`). Complex powers: `‖exp (r (log w - log c))‖ = (‖w‖/‖c‖)^r`.
Slow profiles: `r < 0`: `(‖w‖/‖q‖)^r ≤ 3^{|r|}`; `r > 0`: `(‖w‖/‖Q‖)^r ≤ 3^r`; so
`Cs D := ∑_j 3^{|r_j|}` (cf. `passageProfileFactor`).
Left profiles (weight `a ≥ 1`, power `β`): `‖E‖ ≤ ‖e‖ (‖w‖/‖q‖)^β exp (-a Re (A - q))`.
First third: `Re (A - q) = h M L`, `‖A - q‖ ≤ h M (L + 2) ≤ 2 h M L`, so with `u := h M L`,
`‖w‖/‖q‖ ≤ (1 + 1/64)(1 + 2u/‖q‖) ≤ 2 (1 + u)` and `‖E‖ ≤ ‖e‖ 2^{|β|}(1+u)^{|β|} e^{-u} ≤ C ‖e‖`.
Middle and last thirds: `Re (A - q) ≥ M L` and `‖w‖/‖q‖ ≤ 3‖Q‖` (`‖q‖ ≥ 1`), so
`‖E‖ ≤ ‖e‖ 3^{|β|} ‖Q‖^{|β| - M} ≤ 3^{|β|} ‖e‖ ‖Q‖^{-2}` (`M ≥ |β| + 2`). Right profiles
symmetric (first/middle thirds use `Re (Q - A) ≥ M L`, last third `Re (Q - A) = (1 - h) M L`).
Integral: `‖w'‖ ≤ 2‖A'‖` (`additiveBPassagePath_regular`). On the first third
`‖A'‖ = 3 smoothStepDeriv (3τ) ‖M log Q‖ ≤ 2 L⁻¹ ‖M log Q‖ · d(hML)/dτ`, so substituting
`u = h M L` the integral is `≤ 4 ∫₀^∞ 2^{|β|}(1+u)^{|β|} e^{-u} du · ‖e‖`; on the other thirds
the integrand is `≤ 3^{|β|} ‖e‖ ‖Q‖^{-2} · 18 (‖Q‖ + M (L + 2)) ≤ C ‖e‖`. Integrability from the
continuity of the integrand (`additiveBPassagePath_regular`, continuity of `log` and `exp`
off the negative axis: `w τ` stays in `{Re > 0} ∪ {±Im > 0}` of its side). `Cf D` collects the
constants over the finitely many weights and powers of `D`. -/
/-- Along the endpoint path of margin `passageMargin` between clocks of the wide clock room, the
slow profiles are bounded by a fixed multiple of their amplitudes, the fast profiles by a fixed
multiple of theirs, and the fast profiles have integral against the speed bounded by the same
multiple of their amplitudes; the multiples depend only on the room data.
Source: `06-additive.tex:137–155`. -/
theorem passage_profile_bounds : ∃ Cs Cf : AdditiveBRoomData → ℝ, (∀ D, 0 < Cs D ∧ 0 < Cf D) ∧
    ∀ (S : AdditiveBSpec) {θ s ε : ℝ}, 3 ≤ θ →
      2 * passageMargin (additiveBRoomData S) + 1 ≤ s → 0 < ε → ε ≤ 1 / 512 →
      ∀ p ∈ passagePathRoom θ s ε, ∀ (y : AdditiveBBoundedPoint S),
        (∀ τ ∈ Icc (0 : ℝ) 1,
          ‖passageSlowProfiles S p.1 p.2.2
              (additiveBPassagePath (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ) y.2.1‖ ≤
            Cs (additiveBRoomData S) * ‖y.2.1‖ ∧
          ‖passageLeftProfiles S p.1 p.2.1
              (additiveBPassagePath (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ) y.2.2.1‖ ≤
            Cf (additiveBRoomData S) * ‖y.2.2.1‖ ∧
          ‖passageRightProfiles S p.1 p.2.2 p.2.1
              (additiveBPassagePath (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ)
              y.2.2.2.1‖ ≤
            Cf (additiveBRoomData S) * ‖y.2.2.2.1‖) ∧
        IntervalIntegrable (fun τ : ℝ =>
          (‖passageLeftProfiles S p.1 p.2.1
              (additiveBPassagePath (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ) y.2.2.1‖ +
            ‖passageRightProfiles S p.1 p.2.2 p.2.1
              (additiveBPassagePath (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ)
              y.2.2.2.1‖) *
            ‖additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ‖)
          MeasureTheory.volume 0 1 ∧
        ∫ τ in (0 : ℝ)..1,
          (‖passageLeftProfiles S p.1 p.2.1
              (additiveBPassagePath (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ) y.2.2.1‖ +
            ‖passageRightProfiles S p.1 p.2.2 p.2.1
              (additiveBPassagePath (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ)
              y.2.2.2.1‖) *
            ‖additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) p.1 p.2.1 p.2.2 τ‖ ≤
          Cf (additiveBRoomData S) * (‖y.2.2.1‖ + ‖y.2.2.2.1‖) := by
  refine ⟨passageSlowConstant, passageFastConstant, ?_, ?_⟩
  · intro D
    exact ⟨passageSlowConstant_pos D, passageFastConstant_pos D⟩
  · intro S θ s ε hθ hs hε0 hε p hp y
    let D := additiveBRoomData S
    let M := passageMargin D
    let F := passageFastProfileFactor D
    let Q := p.2.2
    let e := y.2.2.1
    let d := y.2.2.2.1
    let L := Real.log ‖Q‖
    let C := M * L
    let K := 18 * (1 + 2 * M) * F
    let leftNorm : ℝ → ℝ := fun τ =>
      ‖passageLeftProfiles S p.1 p.2.1
        (additiveBPassagePath M p.1 p.2.1 Q τ) e‖
    let rightNorm : ℝ → ℝ := fun τ =>
      ‖passageRightProfiles S p.1 Q p.2.1
        (additiveBPassagePath M p.1 p.2.1 Q τ) d‖
    let pathSpeed : ℝ → ℝ := fun τ =>
      ‖additiveBPassagePathDeriv M p.1 p.2.1 Q τ‖
    let integrand : ℝ → ℝ := fun τ => (leftNorm τ + rightNorm τ) * pathSpeed τ
    let firstWeight : ℝ → ℝ := fun τ =>
      Real.exp (-(C * smoothStep (3 * τ)) / 2) *
        (C * (3 * smoothStepDeriv (3 * τ)))
    let lastWeight : ℝ → ℝ := fun τ =>
      Real.exp (-(C * (1 - smoothStep (3 * τ - 2))) / 2) *
        (C * (3 * smoothStepDeriv (3 * τ - 2)))
    let firstMajorant : ℝ → ℝ := fun τ =>
      (4 * F * ‖e‖) * firstWeight τ + K * ‖d‖
    let middleMajorant : ℝ → ℝ := fun _ => K * (‖e‖ + ‖d‖)
    let lastMajorant : ℝ → ℝ := fun τ =>
      (4 * F * ‖d‖) * lastWeight τ + K * ‖e‖
    have hM : 1 ≤ M := by simpa [M, D] using passageMargin_one_le D
    have hF : 0 < F := by simpa [F] using passageFastProfileFactor_pos D
    have hK : 0 ≤ K := by positivity
    have hFleCf : F ≤ passageFastConstant D := by
      have hscale : 1 ≤ 64 * (1 + M) := by nlinarith [hM]
      calc
        F = 1 * F := by ring
        _ ≤ (64 * (1 + M)) * F :=
          mul_le_mul_of_nonneg_right hscale hF.le
        _ = passageFastConstant D := by simp [passageFastConstant, M, F, D]
    have hclock := passage_path_clock_facts hθ (M := M) hs hp
    have hL : 2 < L := by simpa [L, Q] using hclock.2.2.2.1
    have hQre : 0 < Q.re := by
      have hroom := hclock.2.2.2.2
      have hcoef : 0 < 2 * M + 1 := by linarith
      have hlog : 0 < L := by linarith
      have hprod : 0 < (2 * M + 1) * L := mul_pos hcoef hlog
      have hQre' : (2 * M + 1) * L < Q.re := by simpa [Q, L] using hroom
      exact lt_trans hprod hQre'
    have hQone : 1 ≤ ‖Q‖ := by
      have hroom := hclock.2.2.2.2
      have hcoef : 3 ≤ 2 * M + 1 := by linarith
      have hprod : 6 < (2 * M + 1) * L := by
        calc
          6 = 3 * 2 := by norm_num
          _ ≤ (2 * M + 1) * 2 := by nlinarith
          _ < (2 * M + 1) * L := by
            exact mul_lt_mul_of_pos_left hL (by linarith)
      have hQre' : 6 < Q.re := by simpa [Q, L] using lt_trans hprod hroom
      have hQreOne : 1 < Q.re := by linarith
      have hQnorm' : 1 < ‖Q‖ := by linarith [Complex.re_le_norm Q]
      exact le_of_lt hQnorm'
    have hQdecay : ‖Q‖ ^ (-2 : ℝ) * ‖Q‖ ≤ 1 :=
      passage_norm_neg_two_mul_self_le_one hQone
    have hC : 0 < C := by
      apply mul_pos
      · exact lt_of_lt_of_le (by norm_num) hM
      · exact lt_trans (by norm_num) hL
    have hleftSup {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
        leftNorm τ ≤ F * ‖e‖ := by
      simpa [leftNorm, F, D, M, Q, e] using
        (passage_left_profiles_le hθ hs hε0 hε hp e hτ)
    have hrightSup {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
        rightNorm τ ≤ F * ‖d‖ := by
      simpa [rightNorm, F, D, M, Q, d] using
        (passage_right_profiles_le hθ hs hε0 hε hp d hτ)
    have hslow {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
        ‖passageSlowProfiles S p.1 Q
          (additiveBPassagePath M p.1 p.2.1 Q τ) y.2.1‖ ≤
          passageSlowConstant D * ‖y.2.1‖ := by
      simpa [D, M, Q] using
        (passageSlowProfiles_le S hθ hs hε0 hε hp y.2.1 hτ)
    have hpointwise : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖passageSlowProfiles S p.1 Q
          (additiveBPassagePath M p.1 p.2.1 Q τ) y.2.1‖ ≤
            passageSlowConstant D * ‖y.2.1‖ ∧
        leftNorm τ ≤ passageFastConstant D * ‖e‖ ∧
        rightNorm τ ≤ passageFastConstant D * ‖d‖ := by
      intro τ hτ
      refine ⟨hslow hτ, ?_, ?_⟩
      · calc
          leftNorm τ ≤ F * ‖e‖ := hleftSup hτ
          _ ≤ passageFastConstant D * ‖e‖ :=
            mul_le_mul_of_nonneg_right hFleCf (norm_nonneg _)
      · calc
          rightNorm τ ≤ F * ‖d‖ := hrightSup hτ
          _ ≤ passageFastConstant D * ‖d‖ :=
            mul_le_mul_of_nonneg_right hFleCf (norm_nonneg _)
    refine ⟨hpointwise, ?_⟩
    have hcont : ContinuousOn integrand (Icc (0 : ℝ) 1) := by
      simpa [integrand, leftNorm, rightNorm, pathSpeed, D, M, Q, e, d] using
        (passage_fast_integrand_continuousOn hθ hM hs hε0 hε hp e d)
    have hcontFirst : ContinuousOn integrand (Icc (0 : ℝ) (1 / 3)) :=
      hcont.mono (Icc_subset_Icc le_rfl (by norm_num))
    have hcontMiddle : ContinuousOn integrand (Icc (1 / 3 : ℝ) (2 / 3)) :=
      hcont.mono (Icc_subset_Icc (by norm_num) (by norm_num))
    have hcontLast : ContinuousOn integrand (Icc (2 / 3 : ℝ) 1) :=
      hcont.mono (Icc_subset_Icc (by norm_num) le_rfl)
    have hintFirst : IntervalIntegrable integrand MeasureTheory.volume 0 (1 / 3) :=
      hcontFirst.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (by norm_num)
    have hintMiddle : IntervalIntegrable integrand MeasureTheory.volume (1 / 3) (2 / 3) :=
      hcontMiddle.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (by norm_num)
    have hintZeroTwo : IntervalIntegrable integrand MeasureTheory.volume 0 (2 / 3) := by
      have hcontZeroTwo : ContinuousOn integrand (Icc (0 : ℝ) (2 / 3)) :=
        hcont.mono (Icc_subset_Icc le_rfl (by norm_num))
      exact hcontZeroTwo.intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) (by norm_num)
    have hintLast : IntervalIntegrable integrand MeasureTheory.volume (2 / 3) 1 :=
      hcontLast.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (by norm_num)
    have hfirstWeightCont : Continuous firstWeight := by
      dsimp [firstWeight]
      fun_prop [smoothStep, smoothStepDeriv]
    have hlastWeightCont : Continuous lastWeight := by
      dsimp [lastWeight]
      fun_prop [smoothStep, smoothStepDeriv]
    have hfirstMajorantCont : Continuous firstMajorant := by
      dsimp [firstMajorant, firstWeight]
      fun_prop [smoothStep, smoothStepDeriv]
    have hmiddleMajorantCont : Continuous middleMajorant := by
      dsimp [middleMajorant]
      fun_prop
    have hlastMajorantCont : Continuous lastMajorant := by
      dsimp [lastMajorant, lastWeight]
      fun_prop [smoothStep, smoothStepDeriv]
    have hfirstMajorantInt : IntervalIntegrable firstMajorant
        MeasureTheory.volume 0 (1 / 3) := hfirstMajorantCont.intervalIntegrable _ _
    have hmiddleMajorantInt : IntervalIntegrable middleMajorant
        MeasureTheory.volume (1 / 3) (2 / 3) := hmiddleMajorantCont.intervalIntegrable _ _
    have hlastMajorantInt : IntervalIntegrable lastMajorant
        MeasureTheory.volume (2 / 3) 1 := hlastMajorantCont.intervalIntegrable _ _
    have hpointFirst : ∀ τ ∈ Icc (0 : ℝ) (1 / 3),
        integrand τ ≤ firstMajorant τ := by
      intro τ hτ
      have hτIcc : τ ∈ Icc (0 : ℝ) (1 / 3) := hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 :=
        ⟨hτIcc.1, le_trans hτIcc.2 (by norm_num)⟩
      have hτle : τ ≤ 1 / 3 := hτIcc.2
      have hleftEndpoint := passage_left_endpoint_profiles_le
        hθ hs hε0 hε hp e hτ01 hτle
      have hfirstSpeed := passage_path_first_speed_le
        hθ hM hs hε0 hε hp hτ01 hτle
      have hleftTerm : leftNorm τ * pathSpeed τ ≤
          (4 * F * ‖e‖) * firstWeight τ := by
        calc
          leftNorm τ * pathSpeed τ ≤
              (F * ‖e‖ * Real.exp (-(smoothStep (3 * τ) * C) / 2)) *
                pathSpeed τ := by
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                  simpa [leftNorm, F, D, M, Q, e, C] using hleftEndpoint
          _ ≤ (F * ‖e‖ * Real.exp (-(smoothStep (3 * τ) * C) / 2)) *
                (4 * (3 * smoothStepDeriv (3 * τ) * C)) :=
              mul_le_mul_of_nonneg_left
                (by simpa [pathSpeed, M, Q, C] using hfirstSpeed)
                (by positivity)
          _ = (4 * F * ‖e‖) * firstWeight τ := by
            dsimp [firstWeight]
            rw [show -(smoothStep (3 * τ) * C) / 2 =
              -(C * smoothStep (3 * τ)) / 2 by ring]
            ring
      have hrightNonendpoint := passage_right_nonendpoint_profiles_le
        hθ hs hε0 hε hp d hτ01 (by linarith)
      have hglobalSpeed := passage_path_speed_global_bound
        hθ hM hs hε0 hε hp hτ01
      have hrightTerm : rightNorm τ * pathSpeed τ ≤ K * ‖d‖ := by
        calc
          rightNorm τ * pathSpeed τ ≤
              (F * ‖d‖ * ‖Q‖ ^ (-2 : ℝ)) * pathSpeed τ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                simpa [rightNorm, F, D, M, Q, d] using hrightNonendpoint
          _ ≤ (F * ‖d‖ * ‖Q‖ ^ (-2 : ℝ)) *
                (18 * (1 + 2 * M) * ‖Q‖) :=
              mul_le_mul_of_nonneg_left
                (by simpa [pathSpeed, M, Q] using hglobalSpeed) (by positivity)
          _ = K * ‖d‖ * (‖Q‖ ^ (-2 : ℝ) * ‖Q‖) := by
            dsimp [K]
            ring
          _ ≤ K * ‖d‖ := by
            calc
              K * ‖d‖ * (‖Q‖ ^ (-2 : ℝ) * ‖Q‖) ≤ K * ‖d‖ * 1 :=
                mul_le_mul_of_nonneg_left hQdecay (by positivity)
              _ = K * ‖d‖ := by ring
      dsimp [integrand, firstMajorant]
      nlinarith [hleftTerm, hrightTerm]
    have hpointMiddle : ∀ τ ∈ Icc (1 / 3 : ℝ) (2 / 3),
        integrand τ ≤ middleMajorant τ := by
      intro τ hτ
      have hτIcc : τ ∈ Icc (1 / 3 : ℝ) (2 / 3) := hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hτIcc.1], by linarith [hτIcc.2]⟩
      have hleftNonendpoint := passage_left_nonendpoint_profiles_le
        hθ hs hε0 hε hp e hτ01 (by linarith [hτIcc.1])
      have hrightNonendpoint := passage_right_nonendpoint_profiles_le
        hθ hs hε0 hε hp d hτ01 (by linarith [hτIcc.2])
      have hglobalSpeed := passage_path_speed_global_bound
        hθ hM hs hε0 hε hp hτ01
      have hleftTerm : leftNorm τ * pathSpeed τ ≤ K * ‖e‖ := by
        calc
          leftNorm τ * pathSpeed τ ≤
              (F * ‖e‖ * ‖Q‖ ^ (-2 : ℝ)) * pathSpeed τ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                simpa [leftNorm, F, D, M, Q, e] using hleftNonendpoint
          _ ≤ (F * ‖e‖ * ‖Q‖ ^ (-2 : ℝ)) *
                (18 * (1 + 2 * M) * ‖Q‖) :=
              mul_le_mul_of_nonneg_left
                (by simpa [pathSpeed, M, Q] using hglobalSpeed) (by positivity)
          _ = K * ‖e‖ * (‖Q‖ ^ (-2 : ℝ) * ‖Q‖) := by
            dsimp [K]
            ring
          _ ≤ K * ‖e‖ := by
            calc
              K * ‖e‖ * (‖Q‖ ^ (-2 : ℝ) * ‖Q‖) ≤ K * ‖e‖ * 1 :=
                mul_le_mul_of_nonneg_left hQdecay (by positivity)
              _ = K * ‖e‖ := by ring
      have hrightTerm : rightNorm τ * pathSpeed τ ≤ K * ‖d‖ := by
        calc
          rightNorm τ * pathSpeed τ ≤
              (F * ‖d‖ * ‖Q‖ ^ (-2 : ℝ)) * pathSpeed τ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                simpa [rightNorm, F, D, M, Q, d] using hrightNonendpoint
          _ ≤ (F * ‖d‖ * ‖Q‖ ^ (-2 : ℝ)) *
                (18 * (1 + 2 * M) * ‖Q‖) :=
              mul_le_mul_of_nonneg_left
                (by simpa [pathSpeed, M, Q] using hglobalSpeed) (by positivity)
          _ = K * ‖d‖ * (‖Q‖ ^ (-2 : ℝ) * ‖Q‖) := by
            dsimp [K]
            ring
          _ ≤ K * ‖d‖ := by
            calc
              K * ‖d‖ * (‖Q‖ ^ (-2 : ℝ) * ‖Q‖) ≤ K * ‖d‖ * 1 :=
                mul_le_mul_of_nonneg_left hQdecay (by positivity)
              _ = K * ‖d‖ := by ring
      dsimp [integrand, middleMajorant]
      nlinarith [hleftTerm, hrightTerm]
    have hpointLast : ∀ τ ∈ Icc (2 / 3 : ℝ) 1,
        integrand τ ≤ lastMajorant τ := by
      intro τ hτ
      have hτIcc : τ ∈ Icc (2 / 3 : ℝ) 1 := hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτIcc.1], hτIcc.2⟩
      have hτge : 2 / 3 ≤ τ := hτIcc.1
      have hleftNonendpoint := passage_left_nonendpoint_profiles_le
        hθ hs hε0 hε hp e hτ01 (by linarith [hτIcc.1])
      have hrightEndpoint := passage_right_endpoint_profiles_le
        hθ hs hε0 hε hp d hτ01 hτge
      have hlastSpeed := passage_path_last_speed_le
        hθ hM hs hε0 hε hp hτ01 hτge
      have hglobalSpeed := passage_path_speed_global_bound
        hθ hM hs hε0 hε hp hτ01
      have hleftTerm : leftNorm τ * pathSpeed τ ≤ K * ‖e‖ := by
        calc
          leftNorm τ * pathSpeed τ ≤
              (F * ‖e‖ * ‖Q‖ ^ (-2 : ℝ)) * pathSpeed τ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                simpa [leftNorm, F, D, M, Q, e] using hleftNonendpoint
          _ ≤ (F * ‖e‖ * ‖Q‖ ^ (-2 : ℝ)) *
                (18 * (1 + 2 * M) * ‖Q‖) :=
              mul_le_mul_of_nonneg_left
                (by simpa [pathSpeed, M, Q] using hglobalSpeed) (by positivity)
          _ = K * ‖e‖ * (‖Q‖ ^ (-2 : ℝ) * ‖Q‖) := by
            dsimp [K]
            ring
          _ ≤ K * ‖e‖ := by
            calc
              K * ‖e‖ * (‖Q‖ ^ (-2 : ℝ) * ‖Q‖) ≤ K * ‖e‖ * 1 :=
                mul_le_mul_of_nonneg_left hQdecay (by positivity)
              _ = K * ‖e‖ := by ring
      have hrightTerm : rightNorm τ * pathSpeed τ ≤
          (4 * F * ‖d‖) * lastWeight τ := by
        calc
          rightNorm τ * pathSpeed τ ≤
              (F * ‖d‖ * Real.exp
                (-((1 - smoothStep (3 * τ - 2)) * C) / 2)) * pathSpeed τ := by
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                  simpa [rightNorm, F, D, M, Q, d, C] using hrightEndpoint
          _ ≤ (F * ‖d‖ * Real.exp
                (-((1 - smoothStep (3 * τ - 2)) * C) / 2)) *
                (4 * (3 * smoothStepDeriv (3 * τ - 2) * C)) :=
              mul_le_mul_of_nonneg_left
                (by simpa [pathSpeed, M, Q, C] using hlastSpeed)
                (by positivity)
          _ = (4 * F * ‖d‖) * lastWeight τ := by
            dsimp [lastWeight]
            rw [show -((1 - smoothStep (3 * τ - 2)) * C) / 2 =
              -(C * (1 - smoothStep (3 * τ - 2))) / 2 by ring]
            ring
      dsimp [integrand, lastMajorant]
      nlinarith [hleftTerm, hrightTerm]
    have hmonoFirst := intervalIntegral.integral_mono_on
      (show (0 : ℝ) ≤ 1 / 3 by norm_num) hintFirst hfirstMajorantInt hpointFirst
    have hmonoMiddle := intervalIntegral.integral_mono_on
      (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num)
      hintMiddle hmiddleMajorantInt hpointMiddle
    have hmonoLast := intervalIntegral.integral_mono_on
      (show (2 / 3 : ℝ) ≤ 1 by norm_num) hintLast hlastMajorantInt hpointLast
    have hfirstIntegral : (∫ τ in (0 : ℝ)..(1 / 3), firstWeight τ) ≤ 2 := by
      simpa [firstWeight] using passage_first_integral_exp_half_le C hC.le
    have hlastIntegral : (∫ τ in (2 / 3 : ℝ)..1, lastWeight τ) ≤ 2 := by
      simpa [lastWeight] using passage_tail_integral_exp_half_le C hC.le
    have hfirstMajorantEq :
        (∫ τ in (0 : ℝ)..(1 / 3), firstMajorant τ) =
          (4 * F * ‖e‖) * (∫ τ in (0 : ℝ)..(1 / 3), firstWeight τ) +
            (1 / 3) * (K * ‖d‖) := by
      simpa [firstMajorant] using
        (passage_integral_affine (a := (0 : ℝ)) (b := (1 / 3))
          (A := 4 * F * ‖e‖) (c := K * ‖d‖) hfirstWeightCont)
    have hlastMajorantEq :
        (∫ τ in (2 / 3 : ℝ)..1, lastMajorant τ) =
          (4 * F * ‖d‖) * (∫ τ in (2 / 3 : ℝ)..1, lastWeight τ) +
            (1 / 3) * (K * ‖e‖) := by
      calc
        _ = (4 * F * ‖d‖) * (∫ τ in (2 / 3 : ℝ)..1, lastWeight τ) +
              (1 - 2 / 3) * (K * ‖e‖) := by
          simpa [lastMajorant] using
            (passage_integral_affine (a := (2 / 3 : ℝ)) (b := 1)
              (A := 4 * F * ‖d‖) (c := K * ‖e‖) hlastWeightCont)
        _ = _ := by norm_num
    have hfirstBound : (∫ τ in (0 : ℝ)..(1 / 3), integrand τ) ≤
        8 * F * ‖e‖ + (1 / 3) * (K * ‖d‖) := by
      calc
        _ ≤ ∫ τ in (0 : ℝ)..(1 / 3), firstMajorant τ := hmonoFirst
        _ = (4 * F * ‖e‖) * (∫ τ in (0 : ℝ)..(1 / 3), firstWeight τ) +
              (1 / 3) * (K * ‖d‖) := hfirstMajorantEq
        _ ≤ 8 * F * ‖e‖ + (1 / 3) * (K * ‖d‖) := by
          have hmul := mul_le_mul_of_nonneg_left hfirstIntegral
            (show 0 ≤ 4 * F * ‖e‖ by positivity)
          nlinarith [hmul]
    have hmiddleBound : (∫ τ in (1 / 3)..(2 / 3), integrand τ) ≤
        (1 / 3) * (K * (‖e‖ + ‖d‖)) := by
      calc
        _ ≤ ∫ τ in (1 / 3)..(2 / 3), middleMajorant τ := hmonoMiddle
        _ = (1 / 3) * (K * (‖e‖ + ‖d‖)) := by
          calc
            _ = (2 / 3 - 1 / 3) * (K * (‖e‖ + ‖d‖)) := by
              simp [middleMajorant, intervalIntegral.integral_const]
              ring
            _ = _ := by norm_num
    have hlastBound : (∫ τ in (2 / 3 : ℝ)..1, integrand τ) ≤
        (1 / 3) * (K * ‖e‖) + 8 * F * ‖d‖ := by
      calc
        _ ≤ ∫ τ in (2 / 3 : ℝ)..1, lastMajorant τ := hmonoLast
        _ = (4 * F * ‖d‖) * (∫ τ in (2 / 3 : ℝ)..1, lastWeight τ) +
              (1 / 3) * (K * ‖e‖) := hlastMajorantEq
        _ ≤ (1 / 3) * (K * ‖e‖) + 8 * F * ‖d‖ := by
          have hmul := mul_le_mul_of_nonneg_left hlastIntegral
            (show 0 ≤ 4 * F * ‖d‖ by positivity)
          nlinarith [hmul]
    have hsplitFirstMiddle := intervalIntegral.integral_add_adjacent_intervals
      hintFirst hintMiddle
    have hsplitAll := intervalIntegral.integral_add_adjacent_intervals
      hintZeroTwo hintLast
    have hsum : (∫ τ in (0 : ℝ)..1, integrand τ) ≤
        (8 * F * ‖e‖ + (1 / 3) * (K * ‖d‖)) +
          (1 / 3) * (K * (‖e‖ + ‖d‖)) +
          ((1 / 3) * (K * ‖e‖) + 8 * F * ‖d‖) := by
      calc
        _ = (∫ τ in (0 : ℝ)..(1 / 3), integrand τ) +
              (∫ τ in (1 / 3)..(2 / 3), integrand τ) +
              (∫ τ in (2 / 3)..1, integrand τ) := by
                rw [← hsplitAll, ← hsplitFirstMiddle]
        _ ≤ (8 * F * ‖e‖ + (1 / 3) * (K * ‖d‖)) +
              (1 / 3) * (K * (‖e‖ + ‖d‖)) +
              ((1 / 3) * (K * ‖e‖) + 8 * F * ‖d‖) := by
          exact add_le_add (add_le_add hfirstBound hmiddleBound) hlastBound
    have hcoef : 8 * F + (2 / 3) * K ≤ passageFastConstant D := by
      have hscalar := passage_fast_scalar_bound hM
      calc
        8 * F + (2 / 3) * K =
            (8 + (2 / 3) * 18 * (1 + 2 * M)) * F := by dsimp [K]; ring
        _ ≤ (64 * (1 + M)) * F :=
          mul_le_mul_of_nonneg_right hscalar hF.le
        _ = passageFastConstant D := by simp [passageFastConstant, M, F, D]
    have hsumEq :
        (8 * F * ‖e‖ + (1 / 3) * (K * ‖d‖)) +
          (1 / 3) * (K * (‖e‖ + ‖d‖)) +
          ((1 / 3) * (K * ‖e‖) + 8 * F * ‖d‖) =
        (8 * F + (2 / 3) * K) * (‖e‖ + ‖d‖) := by ring
    refine ⟨?_, ?_⟩
    · simpa [integrand, leftNorm, rightNorm, pathSpeed, D, M, Q, e, d] using
        (passage_fast_integrand_intervalIntegrable hθ hM hs hε0 hε hp e d)
    · calc
        (∫ τ in (0 : ℝ)..1, integrand τ) ≤
          (8 * F * ‖e‖ + (1 / 3) * (K * ‖d‖)) +
            (1 / 3) * (K * (‖e‖ + ‖d‖)) +
            ((1 / 3) * (K * ‖e‖) + 8 * F * ‖d‖) := hsum
        _ = (8 * F + (2 / 3) * K) * (‖e‖ + ‖d‖) := hsumEq
        _ ≤ passageFastConstant D * (‖e‖ + ‖d‖) :=
          mul_le_mul_of_nonneg_right hcoef (add_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = passageFastConstant (additiveBRoomData S) *
            (‖y.2.2.1‖ + ‖y.2.2.2.1‖) := by simp [D, e, d]

end Hilbert16.AdditiveB
