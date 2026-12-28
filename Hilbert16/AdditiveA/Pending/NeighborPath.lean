import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # The comparison path inside a lateral polygon -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma neighbor_real_point_mem (G : AdditiveLateralGeometry) (upper : Bool)
    {q R τ : ℝ} (hq : 1 < q) (hR : 4 * q < R) (hτ : q ≤ τ)
    {w : ℂ} (hre : |w.re| = τ) (him : w.im = 0)
    (hbounds : -G.factor * R < w.re ∧ w.re < G.factor * R) :
    w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
  have hq0 : 0 < q := by linarith [G.threshold_large]
  have hR0 : 0 < R := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le hq0 hτ
  have hfactorR : 0 < G.factor * R := mul_pos (by linarith [G.factor_large]) hR0
  have hτfactor : τ < G.factor * R := by
    have habs : |w.re| < G.factor * R := abs_lt.mpr ⟨by linarith [hbounds.1], hbounds.2⟩
    rw [hre] at habs
    exact habs
  have hdiamond : 0 < G.slope * (G.factor * R - τ) :=
    mul_pos (by linarith [G.slope_large]) (by linarith [hτfactor])
  have hobs : G.obstacle * q - G.tilt * τ < 0 := by
    have h1 : G.obstacle * q < (G.tilt / 4) * q :=
      mul_lt_mul_of_pos_right G.obstacle_small hq0
    have h2 : (G.tilt / 4) * q ≤ G.tilt * τ := by
      calc
        (G.tilt / 4) * q = (G.tilt * q) / 4 := by ring
        _ ≤ G.tilt * q := div_le_self (mul_nonneg G.tilt_positive.le hq0.le) (by norm_num)
        _ ≤ G.tilt * τ := mul_le_mul_of_nonneg_left hτ G.tilt_positive.le
    linarith
  change -G.factor * R < w.re ∧ w.re < G.factor * R ∧
    |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im)
  refine ⟨hbounds.1, hbounds.2, ?_, ?_⟩
  · rw [him, abs_zero, hre]
    exact hdiamond
  · rw [hre, him]
    simp
    linarith [hobs]

private lemma neighbor_detour_geometry (G : AdditiveLateralGeometry) (upper : Bool)
    {q R : ℝ} (hq : 1 < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((ε : ℂ) * q + (s : ℂ) * (lateralApex upper * q - (ε : ℂ) * q)) ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
      q / 2 ≤ ‖(ε : ℂ) * q + (s : ℂ) * (lateralApex upper * q - (ε : ℂ) * q)‖ := by
  have hq0 : 0 < q := by linarith [G.threshold_large]
  have hR0 : 0 < R := by linarith
  have hfactorR8 : 8 * R < G.factor * R := mul_lt_mul_of_pos_right G.factor_large hR0
  have h32q : 32 * q < 8 * R := by nlinarith [hR]
  have hfactorR : 32 * q < G.factor * R := h32q.trans hfactorR8
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hrem : 0 ≤ 1 - s := by linarith
  let w : ℂ := (ε : ℂ) * q + (s : ℂ) * (lateralApex upper * q - (ε : ℂ) * q)
  have hre : w.re = ε * q * (1 - s) := by
    dsimp [w]
    cases upper <;> rcases hε with hε | hε <;> rw [hε] <;>
      simp [lateralApex, Complex.mul_re, Complex.mul_im] <;> ring_nf
  have him : w.im = (if upper then s * q else -(s * q)) := by
    dsimp [w]
    cases upper <;> rcases hε with hε | hε <;> rw [hε] <;>
      simp [lateralApex, Complex.mul_re, Complex.mul_im]
  have hεsq : ε ^ 2 = 1 := by rcases hε with hε | hε <;> simp [hε]
  have hεabs : |ε| = 1 := by rcases hε with hε | hε <;> simp [hε]
  have habsre : |w.re| = q * (1 - s) := by
    rw [hre]
    calc
      |ε * q * (1 - s)| = |ε| * |q| * |1 - s| := by rw [abs_mul, abs_mul]
      _ = q * (1 - s) := by
        rw [hεabs, abs_of_nonneg hq0.le, abs_of_nonneg hrem]
        ring_nf
  have hsq_nonneg : 0 ≤ s * q := mul_nonneg hs0 hq0.le
  have habsim : |w.im| = s * q := by
    cases upper <;> simp [him, abs_of_nonneg hsq_nonneg]
  have hside : (if upper then w.im else -w.im) = s * q := by
    cases upper <;> simp [him]
  have hreal_le : q * (1 - s) ≤ q := by nlinarith [mul_nonneg hq0.le hs0]
  have hinner : q < G.factor * R - |w.re| := by rw [habsre]; linarith
  have hdiamond : |w.im| < G.slope * (G.factor * R - |w.re|) := by
    have htwo : q < 2 * (G.factor * R - |w.re|) := by linarith [hinner, hq0]
    have hslope : 2 * (G.factor * R - |w.re|) <
        G.slope * (G.factor * R - |w.re|) :=
      mul_lt_mul_of_pos_right G.slope_large (by linarith [hinner, hq0])
    rw [habsim]
    exact (lt_of_le_of_lt (by nlinarith [hs1, hq0]) (lt_trans htwo hslope))
  have hobsNorm : G.obstacle - G.tilt * (1 - s) < s := by
    by_cases hlarge : G.tilt / 4 ≤ s
    · have hnonneg : 0 ≤ G.tilt * (1 - s) :=
        mul_nonneg G.tilt_positive.le hrem
      linarith [G.obstacle_small]
    · have hs_lt_three_quarters : s < 3 / 4 := by
        have : G.tilt / 4 < 1 / 32 := by linarith [G.tilt_small]
        linarith
      have hquarter : (1 : ℝ) / 4 < 1 - s := by linarith
      have hprod : G.tilt / 4 < G.tilt * (1 - s) := by
        calc
          G.tilt / 4 = G.tilt * (1 / 4) := by ring
          _ < G.tilt * (1 - s) := mul_lt_mul_of_pos_left hquarter G.tilt_positive
      linarith [G.obstacle_small]
  have hobs : G.obstacle * q - G.tilt * |w.re| < s * q := by
    rw [habsre]
    calc
      G.obstacle * q - G.tilt * (q * (1 - s)) =
          (G.obstacle - G.tilt * (1 - s)) * q := by ring
      _ < s * q := mul_lt_mul_of_pos_right hobsNorm hq0
  have hmem : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    change -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
        G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im)
    have habsre_le : |w.re| ≤ q := by rw [habsre]; exact hreal_le
    have hbound : -G.factor * R < w.re ∧ w.re < G.factor * R := by
      have hreal_lt : |w.re| < G.factor * R := by rw [habsre]; linarith [hfactorR, hq0]
      rcases abs_lt.mp hreal_lt with ⟨hlo, hhi⟩
      constructor
      · calc
          -G.factor * R = -(G.factor * R) := by ring
          _ < w.re := hlo
      · exact hhi
    exact ⟨hbound.1, hbound.2, hdiamond, by rw [hside]; exact hobs⟩
  have hnormsq : ‖w‖ ^ 2 = (q * (1 - s)) ^ 2 + (s * q) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    cases upper <;> simp <;> nlinarith [hεsq]
  have hconvex : (1 : ℝ) / 2 ≤ (1 - s) ^ 2 + s ^ 2 := by
    nlinarith [sq_nonneg (s - 1 / 2)]
  have hnormsqLower : (q / 2) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hnormsq]
    nlinarith [mul_le_mul_of_nonneg_left hconvex (sq_nonneg q)]
  have hnorm : q / 2 ≤ ‖w‖ := by
    have hqhalf : 0 ≤ q / 2 := by positivity
    exact (sq_le_sq₀ hqhalf (norm_nonneg w)).mp hnormsqLower
  exact ⟨hmem, hnorm⟩

/- Proof sketch. Unfold `additivePolygon`. Real points `±τ`, `q ≤ τ ≤ 8 R`: `|re| = τ < 8 R
< factor R` (`factor_large`, `R > 0`), `|im| = 0 < slope (factor R - τ)`, and the obstacle
condition reads `obstacle q - tilt τ < 0`, true as `obstacle < tilt / 4` and `τ ≥ q`.
Detour points `ε q (1 - s) + s ι q` (`ι = lateralApex upper`; im `= s q` for the upper and
`= -s q` for the lower polygon, so the signed imaginary part is `s q`): the diamond condition
`s q < slope (factor R - (1 - s) q)` holds since `slope > 2`, `factor R > 32 q`; the obstacle
condition `obstacle - tilt (1 - s) < s`: if `s ≥ tilt / 4` it follows from
`obstacle < tilt / 4`; otherwise `tilt (1 - s) > tilt / 4 > obstacle` (`tilt < 1/8`). The
modulus squared is `q² ((1 - s)² + s²) ≥ q² / 2 ≥ (q / 2)²`. The second form
`ι q + s (ε q - ι q)` is the first with `s` replaced by `1 - s`. -/
/-- The real parts `[q, 8 R]` and `[-8 R, -q]` and the two detour segments
through the apex lie in the polygon, the detour segments at distance at least
`q / 2` from the origin. -/
theorem neighbor_path_geometry (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : 1 < q) (hR : 4 * q < R) :
    (∀ τ : ℝ, q ≤ τ → τ ≤ 8 * R →
      (τ : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
      (-(τ : ℂ)) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) ∧
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ s ∈ Icc (0 : ℝ) 1,
      (ε : ℂ) * q + (s : ℂ) * (lateralApex upper * q - (ε : ℂ) * q) ∈
          additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
        q / 2 ≤ ‖(ε : ℂ) * q + (s : ℂ) * (lateralApex upper * q - (ε : ℂ) * q)‖ ∧
        lateralApex upper * q + (s : ℂ) * ((ε : ℂ) * q - lateralApex upper * q) ∈
          additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
        q / 2 ≤ ‖lateralApex upper * q + (s : ℂ) * ((ε : ℂ) * q - lateralApex upper * q)‖ := by
  constructor
  · intro τ hτq hτR
    have hq0 : 0 < q := by linarith [G.threshold_large]
    have hR0 : 0 < R := by linarith
    have hfactorR : 0 < G.factor * R := mul_pos (by linarith [G.factor_large]) hR0
    have h8Rfactor : 8 * R < G.factor * R := mul_lt_mul_of_pos_right G.factor_large hR0
    have hτ0 : 0 < τ := lt_of_lt_of_le hq0 hτq
    have hτfactor : τ < G.factor * R := hτR.trans_lt h8Rfactor
    have hplusre : ((τ : ℂ)).re = τ := by simp
    have hplusim : ((τ : ℂ)).im = 0 := by simp
    have hplusabs : |((τ : ℂ)).re| = τ := by rw [hplusre, abs_of_nonneg hτ0.le]
    have hplusbounds : -G.factor * R < ((τ : ℂ)).re ∧
        ((τ : ℂ)).re < G.factor * R := by
      rw [hplusre]
      constructor <;> linarith
    have hminusre : (-(τ : ℂ)).re = -τ := by simp
    have hminusim : (-(τ : ℂ)).im = 0 := by simp
    have hminusabs : |(-(τ : ℂ)).re| = τ := by
      rw [hminusre, abs_neg, abs_of_nonneg hτ0.le]
    have hminusbounds : -G.factor * R < (-(τ : ℂ)).re ∧
        (-(τ : ℂ)).re < G.factor * R := by
      rw [hminusre]
      constructor <;> linarith
    exact ⟨neighbor_real_point_mem G upper hq hR hτq hplusabs hplusim hplusbounds,
      neighbor_real_point_mem G upper hq hR hτq hminusabs hminusim hminusbounds⟩
  · intro ε hε s hs
    obtain ⟨hmem, hnorm⟩ := neighbor_detour_geometry G upper hq hR ε hε s hs
    have hrev : 1 - s ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hs.1, hs.2]
    obtain ⟨hmemRev, hnormRev⟩ := neighbor_detour_geometry G upper hq hR ε hε (1 - s) hrev
    have hroute : lateralApex upper * q + (s : ℂ) * ((ε : ℂ) * q - lateralApex upper * q) =
        (ε : ℂ) * q + ((1 - s : ℝ) : ℂ) *
          (lateralApex upper * q - (ε : ℂ) * q) := by
      push_cast
      ring
    refine ⟨hmem, hnorm, ?_, ?_⟩
    · rw [hroute]
      exact hmemRev
    · rw [hroute]
      exact hnormRev

end Hilbert16.AdditiveA
