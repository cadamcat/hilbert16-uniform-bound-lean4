import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.SourceRatios.PolyAffineGrowth
import Hilbert16.PackageProofs.SourceRatios.PrecedingGapBounds
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
/-!
# Polylogarithmic target gaps at bounded slopes

Source: 03-separation.tex:574–616,640–700.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- At a bounded preceding slope the preceding gap is at most a polylogarithmic
multiple of the outer logarithm at any point whose outer logarithm drops by at
most `D + log((1 + r₀)/r₀)`. -/
theorem precedingGap_le_polylog_of_drop {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {p : Fin m} (hp : 0 < p.val) {C0 high D : ℝ} {Pp : ℕ}
    (hC : geometry.constant ≤ C0) (hpoly : geometry.polylogPower ≤ Pp) (hhigh : 0 < high)
    (hD : 0 ≤ D) {ua fz : ℝ} (hua : geometry.commonStart < ua) (hfz : 0 ≤ fz)
    (hg1 : 1 ≤ precedingGapSpeed P p hp ua)
    (hslope : precedingSlope P p hp ua ≤ high)
    (hdrop : P.referenceLog p ua - fz ≤
      D + Real.log ((1 + precedingSlope P p hp ua) / precedingSlope P p hp ua)) :
    precedingGap P p hp ua ≤
      C0 ^ 2 * high * (2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
        2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ))) *
        (1 + Real.log (2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
          2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)))) ^ Pp *
        ((1 + fz) * (1 + Real.log (1 + fz)) ^ Pp) := by
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  have hstart : (geometry.room true p).start < ua := by rw [geometry.common_start]; exact hua
  have hgC := geometry.constant_positive
  have hC0 : 0 < C0 := hgC.trans_le hC
  set fa := P.referenceLog p ua with hfa
  have hfa1 : 1 < fa := geometry.reference_positive true p p ua hstart
  set Λ := P.rate p ua with hΛ
  have hΛpos : 0 < Λ := geometry.rates_positive true p ua hstart
  set g := precedingGap P p hp ua with hg
  set g' := precedingGapSpeed P p hp ua with hg'
  have hg'pos : 0 < g' := by linarith
  -- the gap is at most a multiple of its speed, which is at most `high Λ`
  have hgg' : g ≤ C0 * g' := by
    have hlow := (geometry.real_gap_bounds true p qq p ua hstart hqqp).1
    change g / geometry.constant ≤ g' at hlow
    rw [div_le_iff₀ hgC] at hlow
    nlinarith
  have hg'Λ : g' ≤ high * Λ := by
    have : g' / Λ ≤ high := hslope
    rwa [div_le_iff₀ hΛpos] at this
  -- the rate is polynomial in the outer logarithm
  have hlogfa : Real.log fa ≤ fa := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hΛpoly : Λ ≤ C0 * (1 + fa) ^ (Pp + 1) := by
    have hrate := (geometry.real_rate_bounds true p p ua hstart).2
    have hlog0 := Real.log_nonneg hfa1.le
    calc Λ ≤ geometry.constant * fa * (1 + Real.log fa) ^ geometry.polylogPower := hrate
      _ ≤ C0 * (1 + fa) * (1 + fa) ^ Pp := by
          apply mul_le_mul (mul_le_mul hC (by linarith) (by linarith) hC0.le)
          · calc (1 + Real.log fa) ^ geometry.polylogPower ≤ (1 + fa) ^ geometry.polylogPower :=
                  pow_le_pow_left₀ (by linarith) (by linarith) _
              _ ≤ (1 + fa) ^ Pp := pow_le_pow_right₀ (by linarith) hpoly
          · positivity
          · positivity
      _ = C0 * (1 + fa) ^ (Pp + 1) := by rw [pow_succ]; ring
  -- the drop bounds the outer logarithm at the target
  have hslopepos : 0 < precedingSlope P p hp ua := div_pos hg'pos hΛpos
  have hinv : (1 + precedingSlope P p hp ua) / precedingSlope P p hp ua ≤ 1 + Λ := by
    rw [div_le_iff₀ hslopepos]
    have : precedingSlope P p hp ua = g' / Λ := rfl
    rw [this]
    have heq : (1 + Λ) * (g' / Λ) = g' / Λ + g' := by field_simp
    rw [heq]
    have h1 : 1 ≤ g' / Λ * Λ := by rw [div_mul_cancel₀ _ hΛpos.ne']; exact hg1
    have h2 : Λ ≤ g' * Λ := by nlinarith
    have h3 : g' / Λ * Λ = g' := div_mul_cancel₀ _ hΛpos.ne'
    nlinarith
  have hlogdrop : Real.log ((1 + precedingSlope P p hp ua) / precedingSlope P p hp ua) ≤
      Real.log (1 + C0) + (Pp + 1 : ℝ) * Real.log (1 + fa) := by
    have h1 : 1 + Λ ≤ (1 + C0) * (1 + fa) ^ (Pp + 1) := by
      have : 1 ≤ (1 + fa) ^ (Pp + 1) := one_le_pow₀ (by linarith)
      nlinarith
    calc _ ≤ Real.log (1 + Λ) := Real.log_le_log (by positivity) hinv
      _ ≤ Real.log ((1 + C0) * (1 + fa) ^ (Pp + 1)) := Real.log_le_log (by positivity) h1
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hfa_le := le_two_mul_add_of_le_add_log (x := fa) (y := fz) (E := D + Real.log (1 + C0)) Pp
    (by linarith) (by linarith)
  set E' := 2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
    2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)) with hE'
  have hlogC : 0 ≤ Real.log (1 + C0) := Real.log_nonneg (by linarith)
  have hlogN : 0 ≤ Real.log (2 * (Pp + 1 : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (Pp : ℝ) + 1 := by linarith [(Nat.cast_nonneg Pp : (0 : ℝ) ≤ Pp)]
    linarith)
  have hE'1 : 1 ≤ E' := by
    have : 0 ≤ 2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)) := by positivity
    rw [hE']; linarith
  have h1fa : 1 + fa ≤ E' * (1 + fz) := by
    have : 0 ≤ (E' - 2) * fz := mul_nonneg (by
      have : 0 ≤ 2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)) := by positivity
      rw [hE']; linarith) hfz
    rw [hE'] at this ⊢
    nlinarith
  have hpowfa : (1 + fa) ^ (Pp + 1) ≤ E' ^ (Pp + 1) * (1 + fz) ^ (Pp + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1fa _
  have hrate := (geometry.real_rate_bounds true p p ua hstart).2
  have hlog0 := Real.log_nonneg hfa1.le
  have hΛpl : Λ ≤ C0 * fa * (1 + Real.log fa) ^ Pp :=
    hrate.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC (by linarith))
      (pow_le_pow_right₀ (by linarith) hpoly) (by positivity) (by positivity))
  have hfaE : fa ≤ E' * (1 + fz) := by linarith
  have hlogE : 0 ≤ Real.log E' := Real.log_nonneg hE'1
  have hlogz : 0 ≤ Real.log (1 + fz) := Real.log_nonneg (by linarith)
  have hlogfaE : 1 + Real.log fa ≤ (1 + Real.log E') * (1 + Real.log (1 + fz)) := by
    have h1 : Real.log fa ≤ Real.log (E' * (1 + fz)) := Real.log_le_log (by linarith) hfaE
    rw [Real.log_mul (by linarith) (by linarith)] at h1
    nlinarith
  have hpowlog : (1 + Real.log fa) ^ Pp ≤ (1 + Real.log E') ^ Pp * (1 + Real.log (1 + fz)) ^ Pp := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hlogfaE _
  calc g ≤ C0 * g' := hgg'
    _ ≤ C0 * (high * Λ) := mul_le_mul_of_nonneg_left hg'Λ hC0.le
    _ ≤ C0 * (high * (C0 * fa * (1 + Real.log fa) ^ Pp)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛpl hhigh.le) hC0.le
    _ ≤ C0 * (high * (C0 * (E' * (1 + fz)) *
          ((1 + Real.log E') ^ Pp * (1 + Real.log (1 + fz)) ^ Pp))) := by
        apply mul_le_mul_of_nonneg_left _ hC0.le
        apply mul_le_mul_of_nonneg_left _ hhigh.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfaE hC0.le) hpowlog (by positivity)
          (by positivity)
    _ = _ := by rw [hE']; ring

end Hilbert16.PackageProofs.SourceRatios
