import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-!
# The side barrier near the vertical direction

The polynomial margin `exp L / L^K` has real part of size `e^f / f^(K+1)`.
Hence the barrier is negative once the own cosine falls below a small
multiple of `f^-(K+1)`, and wherever the barrier is nonnegative the own real
part dominates the later ones with that margin to spare.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

theorem lg_re (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    (L.logarithm i (atHeight σ u s)).re = rl L σ i u s := rfl

theorem abs_lg_im (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    |(L.logarithm i (atHeight σ u s)).im| = |th L σ i u s| := by
  have h : (L.logarithm i (atHeight σ u s)).im = lateralSign σ * th L σ i u s := by
    rw [th, lg, ← mul_assoc, lateralSign_sq, one_mul]
  rw [h, abs_mul, abs_lateralSign, one_mul]

/-- The margin has real part at least `e^f / (5 f^(K+1))`. -/
theorem margin_re_ge (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) (j : Fin m)
    {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hθ : |th (D σ j) σ j u s| ≤ Real.pi / 2) :
    Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (K + 1)) ≤
      (margin (D σ j) j K (atHeight σ u s)).re := by
  have hρ := rl_ge hR hw σ j hs
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR hw σ (le_refl j) hs
  have hf := hR.f_ge j
  have he := hR.err
  have h := margin_re_lower (L := (D σ j).logarithm j (atHeight σ u s)) (K := K)
    (by rw [lg_re]; linarith) (by rw [abs_lg_im]; exact hθ) hK2 hK4
  rw [lg_re] at h
  rw [margin, BandDetermination.scale]
  refine le_trans ?_ h
  set ρ := rl (D σ j) σ j u s
  set f := P.referenceLog j u
  have hρf : ρ ≤ f * (10001 / 10000) := by linarith
  have hpow : ρ ^ (K + 1) ≤ f ^ (K + 1) * (1001 / 1000) := by
    have h1 : ρ ^ (K + 1) ≤ (f * (10001 / 10000)) ^ (K + 1) :=
      Real.rpow_le_rpow (by linarith) hρf (by linarith)
    have h2 : (f * (10001 / 10000)) ^ (K + 1) = f ^ (K + 1) * (10001 / 10000 : ℝ) ^ (K + 1) :=
      Real.mul_rpow (by linarith) (by norm_num)
    have h3 : (10001 / 10000 : ℝ) ^ (K + 1) ≤ (10001 / 10000 : ℝ) ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (10001 / 10000 : ℝ) ^ (5 : ℝ) ≤ 1001 / 1000 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hfK : 0 < f ^ (K + 1) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  have hexp : Real.exp f * (49 / 50) ≤ Real.exp ρ := by
    calc Real.exp f * (49 / 50) ≤ Real.exp f * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (f - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ρ := Real.exp_le_exp.2 hρ1
  have hfK : 0 < f ^ (K + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hρK : 0 < ρ ^ (K + 1) := Real.rpow_pos_of_pos (by linarith) _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hE := Real.exp_pos f
  nlinarith [mul_le_mul_of_nonneg_left hpow (show (0:ℝ) ≤ Real.exp f * 4 by positivity)]

/-- Where the barrier is nonnegative, the own real part carries the buffer. -/
theorem buffer_of_barrier_nonneg (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hθ : |th (D σ j) σ j u s| ≤ Real.pi / 2)
    (hB : 0 ≤ ((D σ j).barrier j w K (atHeight σ u s)).re) :
    w * (∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u s)).re) +
        Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (K + 1)) ≤
      ((D σ j).scale j (atHeight σ u s)).re := by
  have hm := margin_re_ge hR hw σ j hK2 hK4 hs hθ
  rw [barrier_re] at hB
  rw [margin] at hm
  linarith

/-- Near the vertical direction the barrier is negative. -/
theorem barrier_re_neg (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) (j : Fin m)
    {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) (hwt : 0 ≤ w) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hs0 : 0 ≤ s) (hθ : th (D σ j) σ j u s ≤ Real.pi / 2)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ 1 / (32 * P.referenceLog j u ^ (K + 1))) :
    ((D σ j).barrier j w K (atHeight σ u s)).re < 0 := by
  have hθ0 := (later_phase hR hw σ (le_refl j) hs hs0).1
  have hθa : |th (D σ j) σ j u s| ≤ Real.pi / 2 := by rw [abs_of_nonneg hθ0]; exact hθ
  have hm := margin_re_ge hR hw σ j hK2 hK4 hs hθa
  rw [barrier_re]
  rw [margin] at hm
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u s)).re :=
    Finset.sum_nonneg fun i hi =>
      later_re_nonneg hR hw σ (Finset.mem_filter.1 hi).2.le hs hs0 hθ
  have hown : ((D σ j).scale j (atHeight σ u s)).re ≤
      Real.exp (P.referenceLog j u) * (51 / 50) * (1 / (32 * P.referenceLog j u ^ (K + 1))) := by
    rw [scale_re_eq]
    have hρ := (rl_bounds hR hw σ (le_refl j) hs).2
    have hc0 : 0 ≤ Real.cos (th (D σ j) σ j u s) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ
    have he : Real.exp (rl (D σ j) σ j u s) ≤ Real.exp (P.referenceLog j u) * (51 / 50) :=
      calc Real.exp (rl (D σ j) σ j u s) ≤ Real.exp (P.referenceLog j u + H.error.value u) :=
            Real.exp_le_exp.2 hρ
        _ = Real.exp (P.referenceLog j u) * Real.exp (H.error.value u) := Real.exp_add _ _
        _ ≤ Real.exp (P.referenceLog j u) * (51 / 50) :=
            mul_le_mul_of_nonneg_left (exp_err_le hR) (Real.exp_pos _).le
    exact mul_le_mul he hcos hc0 (by positivity)
  have hfK : 0 < P.referenceLog j u ^ (K + 1) :=
    Real.rpow_pos_of_pos (by linarith [hR.f_ge j]) _
  have hE := Real.exp_pos (P.referenceLog j u)
  have key : Real.exp (P.referenceLog j u) * (51 / 50) * (1 / (32 * P.referenceLog j u ^ (K + 1)))
      < Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (K + 1)) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hE hfK]
  nlinarith

end Hilbert16.PackageProofs.RetainedContours
