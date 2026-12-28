import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Profile jets from bounds on the profile box -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Put `W = profileWeightSum S.slow` (`0 ≤ W`, a sum of absolute values) and
`δ = min ρ η / (4 R' ^ W) > 0`. By `neighbor_box_facts` (second part, `1 ≤ R'`),
`closedBall z δ ⊆ box ρ η R'`; `Hilbert16.AdditivePrimitives.norm_complexProfileJet_le`
gives `‖jet‖ ≤ B (n / δ) ^ n`, `n = word.length ≤ D`, and `0 ≤ B` (`hB` at `z`, which lies in
the box). Now `n / δ = 4 n R' ^ W / min ρ η ≤ 4 D 2 ^ W R ^ W / min ρ η ≤ A R ^ W` with
`A = 1 + 4 D 2 ^ W / min ρ η` (`R' ^ W ≤ (2 R) ^ W = 2 ^ W R ^ W`, `Real.mul_rpow`,
`1 ≤ R ^ W`), and `1 ≤ A R ^ W`, so `(n / δ) ^ n ≤ (A R ^ W) ^ D = A ^ D R ^ (W D)`
(`pow_le_pow_left`, `pow_le_pow_right₀`, `Real.rpow_mul_natCast` or `Real.rpow_natCast`). -/
/-- A bound `B` of an analytic function on the profile box of `R'` bounds its
profile jets of order at most `D` on the half box by `B A ^ D R ^ (W D)`. -/
theorem jet_le_of_box_bound (S : AdditiveASpec) {ρ η R R' B : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hR : 1 ≤ R) (hRR : R ≤ R') (hR2 : R' ≤ 2 * R)
    {φ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (radialProfileBox S.slow (complexify S.parameterCenter) ρ η R'))
    (hB : ∀ y ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρ η R', ‖φ y‖ ≤ B)
    {z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ radialProfileBox S.slow (complexify S.parameterCenter) (ρ / 2) (η / 2) R')
    (word : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) {D : ℕ}
    (hD : word.length ≤ D) :
    ‖complexProfileJet word φ z‖ ≤
      B * (1 + 4 * D * 2 ^ profileWeightSum S.slow / min ρ η) ^ D *
        R ^ (profileWeightSum S.slow * D) := by
  let W : ℝ := profileWeightSum S.slow
  let δ : ℝ := min ρ η / (4 * R' ^ W)
  let A : ℝ := 1 + 4 * D * 2 ^ W / min ρ η
  have hW : 0 ≤ W := by
    dsimp [W, profileWeightSum]
    positivity
  have hm : 0 < min ρ η := lt_min hρ hη
  have hR' : 1 ≤ R' := hR.trans hRR
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one hR'
  have hden : 0 < 4 * R' ^ W := by positivity
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hm hden
  have hweight_le (i : Fin (S.slow.count + 1)) :
      |(additiveSlowWeight S.slow i : ℝ)| ≤ W := by
    dsimp [W, profileWeightSum]
    exact Finset.single_le_sum
      (f := fun j : Fin (S.slow.count + 1) =>
        |(additiveSlowWeight S.slow j : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  let scale : Fin (S.slow.count + 1) → ℂ := fun i =>
    if 0 < additiveSlowWeight S.slow i then
      (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1
  let prof : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →
      ComplexSpace (S.slow.count + 1) := fun x i =>
    x (Fin.castAdd S.ordinaryDimension i) * scale i
  let pars : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) →
      ComplexSpace S.ordinaryDimension := fun x i =>
    x (Fin.natAdd (S.slow.count + 1) i)
  have hR'pow0 : 0 ≤ R' ^ W := Real.rpow_nonneg hR'pos.le W
  have hR'pow1 : 1 ≤ R' ^ W := Real.one_le_rpow hR' hW
  have hscale (i : Fin (S.slow.count + 1)) : ‖scale i‖ ≤ R' ^ W := by
    dsimp [scale]
    split_ifs with hi
    · have hr : 0 ≤ R' ^ (additiveSlowWeight S.slow i : ℝ) := by positivity
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      exact Real.rpow_le_rpow_of_exponent_le hR'
        ((le_abs_self _).trans (hweight_le i))
    · simpa using hR'pow1
  have hδdiv : δ = (min ρ η / 4) / (R' ^ W) := by
    dsimp [δ]
    have hr : 0 < R' ^ W := Real.rpow_pos_of_pos hR'pos W
    field_simp [hr.ne']
  have hδprof : δ * R' ^ W = min ρ η / 4 := by
    rw [hδdiv]
    have hr : 0 < R' ^ W := Real.rpow_pos_of_pos hR'pos W
    field_simp [hr.ne']
  have hδsmall : δ ≤ η / 4 := by
    calc
      δ = (min ρ η / 4) / (R' ^ W) := hδdiv
      _ ≤ min ρ η / 4 := div_le_self (by positivity) hR'pow1
      _ ≤ η / 4 := div_le_div_of_nonneg_right (min_le_right ρ η) (by norm_num)
  have hclosed : Metric.closedBall z δ ⊆
      radialProfileBox S.slow (complexify S.parameterCenter) ρ η R' := by
    intro y hy
    have hdist : ‖y - z‖ ≤ δ := by
      have hy' := Metric.mem_closedBall.mp hy
      simpa [dist_eq_norm] using hy'
    have hzProf : ‖prof z‖ < ρ / 2 := by
      simpa [prof, scale, radialProfileBox] using hz.1
    have hzPars : ‖pars z - complexify S.parameterCenter‖ < η / 2 := by
      simpa [pars, radialProfileBox] using hz.2
    have hprofDiff : ‖prof y - prof z‖ ≤ δ * R' ^ W := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hδ.le hR'pow0)).2
      intro i
      change ‖y (Fin.castAdd S.ordinaryDimension i) * scale i -
        z (Fin.castAdd S.ordinaryDimension i) * scale i‖ ≤ _
      rw [← sub_mul, norm_mul]
      have hcoord : ‖y (Fin.castAdd S.ordinaryDimension i) -
          z (Fin.castAdd S.ordinaryDimension i)‖ ≤ ‖y - z‖ := by
        simpa using norm_le_pi_norm (y - z) (Fin.castAdd S.ordinaryDimension i)
      calc
        ‖y (Fin.castAdd S.ordinaryDimension i) -
            z (Fin.castAdd S.ordinaryDimension i)‖ * ‖scale i‖ ≤
            ‖y - z‖ * ‖scale i‖ :=
          mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
        _ ≤ ‖y - z‖ * R' ^ W :=
          mul_le_mul_of_nonneg_left (hscale i) (norm_nonneg _)
        _ ≤ δ * R' ^ W := mul_le_mul_of_nonneg_right hdist hR'pow0
    have hprofDiff' : ‖prof y - prof z‖ ≤ min ρ η / 4 := by
      calc
        ‖prof y - prof z‖ ≤ δ * R' ^ W := hprofDiff
        _ = min ρ η / 4 := hδprof
    have hparsDiff : ‖pars y - pars z‖ ≤ δ := by
      apply le_trans _ hdist
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      simpa [pars] using norm_le_pi_norm (y - z)
        (Fin.natAdd (S.slow.count + 1) i)
    have hprofSmall : ‖prof y‖ < ρ := by
      calc
        ‖prof y‖ ≤ ‖prof z‖ + ‖prof y - prof z‖ :=
          norm_le_norm_add_norm_sub' _ _
        _ < ρ / 2 + min ρ η / 4 :=
          add_lt_add_of_lt_of_le hzProf hprofDiff'
        _ ≤ ρ / 2 + ρ / 4 :=
          add_le_add_right
            (div_le_div_of_nonneg_right (min_le_left ρ η) (show 0 ≤ (4 : ℝ) by norm_num)) _
        _ < ρ := by linarith
    have hparsSmall : ‖pars y - complexify S.parameterCenter‖ < η := by
      have hparsDiff' : ‖pars y - pars z‖ ≤ η / 4 := hparsDiff.trans hδsmall
      have hdiff : (pars y - complexify S.parameterCenter) -
          (pars z - complexify S.parameterCenter) = pars y - pars z := by abel
      calc
        ‖pars y - complexify S.parameterCenter‖ ≤
            ‖pars z - complexify S.parameterCenter‖ +
              ‖(pars y - complexify S.parameterCenter) -
                (pars z - complexify S.parameterCenter)‖ :=
          norm_le_norm_add_norm_sub' _ _
        _ ≤ ‖pars z - complexify S.parameterCenter‖ + ‖pars y - pars z‖ := by
          rw [hdiff]
        _ < η / 2 + η / 4 := add_lt_add_of_lt_of_le hzPars hparsDiff'
        _ < η := by linarith
    simpa [radialProfileBox, prof, pars, scale] using And.intro hprofSmall hparsSmall
  have hM : ∀ y ∈ Metric.closedBall z δ, ‖φ y‖ ≤ B := by
    intro y hy
    exact hB y (hclosed hy)
  have hcenter : z ∈ Metric.closedBall z δ := by
    rw [Metric.mem_closedBall, dist_self]
    exact hδ.le
  have hB0 : 0 ≤ B := (norm_nonneg (φ z)).trans (hM z hcenter)
  have hjet := Hilbert16.AdditivePrimitives.norm_complexProfileJet_le
    hφ hδ hclosed hM word
  have hRpow : 1 ≤ R ^ W := Real.one_le_rpow hR hW
  have hRpow0 : 0 ≤ R ^ W := le_of_lt (by positivity)
  have hR'pow : R' ^ W ≤ 2 ^ W * R ^ W := by
    calc
      R' ^ W ≤ (2 * R) ^ W := Real.rpow_le_rpow (by positivity) hR2 hW
      _ = 2 ^ W * R ^ W := by
        rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ R)]
  have hlen : (word.length : ℝ) ≤ D := by exact_mod_cast hD
  have hnum : 4 * (word.length : ℝ) * R' ^ W ≤
      4 * D * (2 ^ W * R ^ W) := by
    have hleft : 4 * (word.length : ℝ) ≤ 4 * D := by linarith
    have hpow0 : 0 ≤ R' ^ W := by positivity
    calc
      4 * (word.length : ℝ) * R' ^ W ≤ 4 * D * R' ^ W :=
        mul_le_mul_of_nonneg_right hleft hpow0
      _ ≤ 4 * D * (2 ^ W * R ^ W) :=
        mul_le_mul_of_nonneg_left hR'pow (by positivity)
  have hscale : (word.length : ℝ) / δ ≤ A * R ^ W := by
    have hratio : (word.length : ℝ) / δ =
        (4 * (word.length : ℝ) * R' ^ W) / min ρ η := by
      dsimp [δ]
      field_simp [hm.ne', hden.ne']
    rw [hratio]
    calc
      (4 * (word.length : ℝ) * R' ^ W) / min ρ η ≤
          (4 * D * (2 ^ W * R ^ W)) / min ρ η :=
        div_le_div_of_nonneg_right hnum hm.le
      _ = (4 * D * 2 ^ W / min ρ η) * R ^ W := by ring
      _ ≤ A * R ^ W := by
        dsimp [A]
        exact mul_le_mul_of_nonneg_right (by linarith) hRpow0
  have hbase : 1 ≤ A * R ^ W := by
    have hA : 1 ≤ A := by
      dsimp [A]
      have : 0 ≤ 4 * D * 2 ^ W / min ρ η := by positivity
      linarith
    calc
      1 = 1 * 1 := by ring
      _ ≤ A * R ^ W := mul_le_mul hA hRpow (by norm_num) (by linarith)
  have hpow : ((word.length : ℝ) / δ) ^ word.length ≤ (A * R ^ W) ^ D := by
    calc
      ((word.length : ℝ) / δ) ^ word.length ≤ (A * R ^ W) ^ word.length :=
        pow_le_pow_left₀ (by positivity) hscale _
      _ ≤ (A * R ^ W) ^ D := pow_le_pow_right₀ hbase hD
  have hRfactor : (R ^ W) ^ D = R ^ (W * (D : ℝ)) := by
    rw [← Real.rpow_natCast (R ^ W) D, Real.rpow_mul (by linarith : 0 ≤ R)]
  have hfactor : (A * R ^ W) ^ D = A ^ D * R ^ (W * D) := by
    calc
      (A * R ^ W) ^ D = Real.rpow (A * R ^ W) (D : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = Real.rpow A (D : ℝ) * Real.rpow (R ^ W) (D : ℝ) :=
        Real.mul_rpow (le_of_lt (by dsimp [A]; positivity)) hRpow0
      _ = A ^ D * (R ^ W) ^ D := by
        exact congrArg₂ (fun x y : ℝ => x * y)
          (Real.rpow_natCast A D) (Real.rpow_natCast (R ^ W) D)
      _ = A ^ D * R ^ (W * D) := by rw [hRfactor]
  calc
    ‖complexProfileJet word φ z‖ ≤ B * ((word.length : ℝ) / δ) ^ word.length := hjet
    _ ≤ B * (A * R ^ W) ^ D := mul_le_mul_of_nonneg_left hpow hB0
    _ = B * A ^ D * R ^ (W * D) := by rw [hfactor]; ring

end Hilbert16.AdditiveA
