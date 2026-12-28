import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Profile boxes of neighboring anchors and polydiscs inside them -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem neighbor_box_weight_abs_le (S : SlowProfileList)
    (i : Fin (S.count + 1)) :
    |(additiveSlowWeight S i : ℝ)| ≤ profileWeightSum S := by
  unfold profileWeightSum
  exact Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin (S.count + 1) => |(additiveSlowWeight S j : ℝ)|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)

private theorem neighbor_box_profile_scale_mono (S : SlowProfileList)
    {R R' : ℝ} (hR : 1 ≤ R) (hRR : R ≤ R') (i : Fin (S.count + 1)) :
    ‖(if 0 < additiveSlowWeight S i then
      (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ ≤
    ‖(if 0 < additiveSlowWeight S i then
      (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := by
  by_cases hi : 0 < additiveSlowWeight S i
  · have hpow : Real.rpow R (additiveSlowWeight S i : ℝ) ≤
        Real.rpow R' (additiveSlowWeight S i : ℝ) :=
      Real.rpow_le_rpow (by linarith : 0 ≤ R) hRR (by exact_mod_cast hi.le)
    simpa [hi, Complex.norm_real,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R') _)] using hpow
  · simp [hi]

private theorem neighbor_box_profile_scale_le_pow (S : SlowProfileList)
    {R : ℝ} (hR : 1 ≤ R) (i : Fin (S.count + 1)) :
    ‖(if 0 < additiveSlowWeight S i then
      (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ ≤
      Real.rpow R (profileWeightSum S) := by
  have hW : 0 ≤ profileWeightSum S := by
    unfold profileWeightSum
    exact Finset.sum_nonneg fun j _ => abs_nonneg _
  by_cases hi : 0 < additiveSlowWeight S i
  · have hpow : Real.rpow R (additiveSlowWeight S i : ℝ) ≤
        Real.rpow R (profileWeightSum S) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R)
        ((le_abs_self _).trans (neighbor_box_weight_abs_le S i))
    simpa [hi, Complex.norm_real,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R) _)] using hpow
  · have hpow : 1 ≤ Real.rpow R (profileWeightSum S) := Real.one_le_rpow hR hW
    simpa [hi] using hpow

/- Proof sketch. Unfold `radialProfileBox`; the first condition is a sup norm over the
profile coordinates of `z_i * s_i(R)` with `s_i(R) = R ^ w_i` for positive weight `w_i` and
`1` otherwise. (1) `s_i(R) ≤ s_i(R')` (`Real.rpow_le_rpow`, `w_i > 0`, `1 ≤ R ≤ R'`), so the sup
norm decreases from `R'` to `R` (`pi_norm_le_iff_of_nonneg`, `norm_le_pi_norm`). (2) Put
`δ = min ρ η / (4 R' ^ W)`, `W = profileWeightSum S.slow ≥ |w_i|`. For `y ∈ closedBall z δ`,
`‖y_i - z_i‖ ≤ δ` coordinatewise (`norm_le_pi_norm`), and `s_i(R') ≤ R' ^ W`
(`Real.rpow_le_rpow_of_exponent_le`, `R' ≥ 1`, `w_i ≤ |w_i| ≤ W`), so
`‖y_i s_i‖ ≤ ‖z_i s_i‖ + δ R' ^ W < ρ / 2 + ρ / 4`; the ordinary part moves by at most
`δ ≤ η / 4 < η / 2`. -/
/-- Profile boxes shrink as the outer anchor grows, and a polydisc of radius
`min ρ η / (4 R' ^ W)` about a point of the half box stays in the box. -/
theorem neighbor_box_facts (S : AdditiveASpec) {ρ η R R' : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hR : 1 ≤ R) (hRR : R ≤ R') :
    radialProfileBox S.slow (complexify S.parameterCenter) ρ η R' ⊆
        radialProfileBox S.slow (complexify S.parameterCenter) ρ η R ∧
    ∀ z ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ρ / 2) (η / 2) R',
      Metric.closedBall z (min ρ η / (4 * R' ^ profileWeightSum S.slow)) ⊆
        radialProfileBox S.slow (complexify S.parameterCenter) ρ η R' := by
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [radialProfileBox, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with ⟨hzprof, hzpar⟩
    refine ⟨?_, hzpar⟩
    have hprof :
        ‖fun i : Fin (S.slow.count + 1) => z (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ ≤
        ‖fun i : Fin (S.slow.count + 1) => z (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      calc
        _ = ‖z (Fin.castAdd S.ordinaryDimension i)‖ *
            ‖(if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := norm_mul _ _
        _ ≤ ‖z (Fin.castAdd S.ordinaryDimension i)‖ *
            ‖(if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ :=
          mul_le_mul_of_nonneg_left (neighbor_box_profile_scale_mono S.slow hR hRR i)
            (norm_nonneg _)
        _ = ‖z (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := (norm_mul _ _).symm
        _ ≤ ‖fun j : Fin (S.slow.count + 1) => z (Fin.castAdd S.ordinaryDimension j) *
            (if 0 < additiveSlowWeight S.slow j then
              (Real.rpow R' (additiveSlowWeight S.slow j : ℝ) : ℂ) else 1)‖ :=
            norm_le_pi_norm
              (fun j : Fin (S.slow.count + 1) => z (Fin.castAdd S.ordinaryDimension j) *
                (if 0 < additiveSlowWeight S.slow j then
                  (Real.rpow R' (additiveSlowWeight S.slow j : ℝ) : ℂ) else 1)) i
    exact lt_of_le_of_lt hprof hzprof
  · intro z hz y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    simp only [radialProfileBox, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with ⟨hzprof, hzpar⟩
    let W : ℝ := profileWeightSum S.slow
    let P : ℝ := R' ^ W
    let δ : ℝ := min ρ η / (4 * P)
    have hR' : 1 ≤ R' := hR.trans hRR
    have hW : 0 ≤ W := by
      dsimp [W, profileWeightSum]
      exact Finset.sum_nonneg fun i _ => abs_nonneg _
    have hPpos : 0 < P := by
      dsimp [P]
      exact Real.rpow_pos_of_pos (by linarith : 0 < R') W
    have hPone : 1 ≤ P := by
      dsimp [P]
      exact Real.one_le_rpow hR' hW
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact div_pos (lt_min hρ hη) (by positivity)
    have hδP : δ * P = min ρ η / 4 := by
      dsimp [δ]
      field_simp [ne_of_gt hPpos]
    have hδη : δ ≤ η / 4 := by
      calc
        δ ≤ δ * P := le_mul_of_one_le_right hδpos.le hPone
        _ = min ρ η / 4 := hδP
        _ ≤ η / 4 := div_le_div_of_nonneg_right (min_le_right ρ η) (by norm_num)
    have hyδ : ‖y - z‖ ≤ δ := by
      simpa [δ, P, W] using hy
    have hprofDiff :
        ‖fun i : Fin (S.slow.count + 1) =>
          (y (Fin.castAdd S.ordinaryDimension i) - z (Fin.castAdd S.ordinaryDimension i)) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ ≤ δ * P := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      rw [norm_mul]
      have hcoord :
          ‖y (Fin.castAdd S.ordinaryDimension i) - z (Fin.castAdd S.ordinaryDimension i)‖ ≤ δ := by
        simpa using (norm_le_pi_norm (y - z) (Fin.castAdd S.ordinaryDimension i)).trans hyδ
      exact (mul_le_mul hcoord (neighbor_box_profile_scale_le_pow S.slow hR' i)
        (norm_nonneg _) hδpos.le)
    have hprofY :
        ‖fun i : Fin (S.slow.count + 1) => y (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρ := by
      have hcoord : ∀ i : Fin (S.slow.count + 1),
          ‖y (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρ / 2 + δ * P := by
        intro i
        have hzi : ‖z (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρ / 2 :=
          lt_of_le_of_lt
            (norm_le_pi_norm (fun j : Fin (S.slow.count + 1) =>
              z (Fin.castAdd S.ordinaryDimension j) *
                (if 0 < additiveSlowWeight S.slow j then
                  (Real.rpow R' (additiveSlowWeight S.slow j : ℝ) : ℂ) else 1)) i) hzprof
        have hdi : ‖(y (Fin.castAdd S.ordinaryDimension i) -
            z (Fin.castAdd S.ordinaryDimension i)) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ ≤ δ * P :=
          le_trans (norm_le_pi_norm (fun j : Fin (S.slow.count + 1) =>
            (y (Fin.castAdd S.ordinaryDimension j) - z (Fin.castAdd S.ordinaryDimension j)) *
              (if 0 < additiveSlowWeight S.slow j then
                (Real.rpow R' (additiveSlowWeight S.slow j : ℝ) : ℂ) else 1)) i) hprofDiff
        calc
          _ = ‖z (Fin.castAdd S.ordinaryDimension i) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1) +
              (y (Fin.castAdd S.ordinaryDimension i) - z (Fin.castAdd S.ordinaryDimension i)) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := by
                congr 1
                ring
          _ ≤ ‖z (Fin.castAdd S.ordinaryDimension i) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ +
              ‖(y (Fin.castAdd S.ordinaryDimension i) - z (Fin.castAdd S.ordinaryDimension i)) *
                (if 0 < additiveSlowWeight S.slow i then
                  (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ := norm_add_le _ _
          _ < ρ / 2 + δ * P := add_lt_add_of_lt_of_le hzi hdi
      have hle :
          ‖fun i : Fin (S.slow.count + 1) => y (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ ≤ 3 * ρ / 4 := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).2
        intro i
        have hi := (hcoord i).le
        rw [hδP] at hi
        exact hi.trans (by linarith [min_le_left ρ η])
      exact lt_of_le_of_lt hle (by linarith)
    have hparDiff :
        ‖(fun i : Fin S.ordinaryDimension => y (Fin.natAdd (S.slow.count + 1) i)) -
          (fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i))‖ ≤ δ := by
      change ‖fun i : Fin S.ordinaryDimension =>
        y (Fin.natAdd (S.slow.count + 1) i) - z (Fin.natAdd (S.slow.count + 1) i)‖ ≤ δ
      apply (pi_norm_le_iff_of_nonneg hδpos.le).2
      intro i
      simpa using (norm_le_pi_norm (y - z) (Fin.natAdd (S.slow.count + 1) i)).trans hyδ
    have hparY :
        ‖(fun i : Fin S.ordinaryDimension => y (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter‖ < η := by
      have heq :
          (fun i : Fin S.ordinaryDimension => y (Fin.natAdd (S.slow.count + 1) i)) -
              complexify S.parameterCenter =
            ((fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i)) -
                complexify S.parameterCenter) +
              ((fun i : Fin S.ordinaryDimension => y (Fin.natAdd (S.slow.count + 1) i)) -
                (fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i))) := by
        funext i
        simp
      calc
        _ = ‖((fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i)) -
              complexify S.parameterCenter) +
            ((fun i : Fin S.ordinaryDimension => y (Fin.natAdd (S.slow.count + 1) i)) -
              (fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i)))‖ := by rw [← heq]
        _ ≤ ‖(fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i)) -
              complexify S.parameterCenter‖ +
            ‖(fun i : Fin S.ordinaryDimension => y (Fin.natAdd (S.slow.count + 1) i)) -
              (fun i : Fin S.ordinaryDimension => z (Fin.natAdd (S.slow.count + 1) i))‖ := norm_add_le _ _
        _ < η / 2 + δ := add_lt_add_of_lt_of_le hzpar hparDiff
        _ ≤ η / 2 + η / 4 := by linarith [hδη]
        _ < η := by linarith
    exact ⟨hprofY, hparY⟩

end Hilbert16.AdditiveA
