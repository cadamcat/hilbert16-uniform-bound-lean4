import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.MatchingSystems.LinkVariation
import Hilbert16.Rotation.PolynomialVariation
/-!
# The multiplier of a simple periodic witness

Hyperbolicity is stated with an arbitrary periodic witness. A simple witness has the minimal
period, every other witness is a time shift of it with a multiple of that period, and the
divergence integral is additive over periods. Hence the multiplier of the simple witness also
differs from one.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Hilbert16.Rotation Set Filter
open scoped Topology

/-- A return time of a simple periodic curve is a positive multiple of its period. -/
theorem periodic_return_multiple {z : ℝ → Plane} {T T' c : ℝ} (hT : 0 < T)
    (hper : Function.Periodic z T) (hsimple : InjOn z (Ico 0 T)) (hT' : 0 < T')
    (hret : z (c + T') = z c) : ∃ n : ℕ, 0 < n ∧ T' = n * T := by
  set m : ℤ := ⌊T' / T⌋ with hm
  set r : ℝ := T' - m * T with hr
  have hfl := Int.floor_le (T' / T)
  have hlt := Int.lt_floor_add_one (T' / T)
  have hr0 : 0 ≤ r := by
    have : (m : ℝ) * T ≤ T' := by
      have := mul_le_mul_of_nonneg_right hfl hT.le
      rwa [div_mul_cancel₀ _ hT.ne'] at this
    linarith
  have hrT : r < T := by
    have : T' < ((m : ℝ) + 1) * T := by
      have := mul_lt_mul_of_pos_right hlt hT
      rwa [div_mul_cancel₀ _ hT.ne'] at this
    nlinarith
  set q : ℤ := ⌊c / T⌋ with hq
  set c₀ : ℝ := c - q * T with hc₀
  have hc₀0 : 0 ≤ c₀ := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (c / T)) hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith
  have hc₀T : c₀ < T := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (c / T)) hT
    rw [div_mul_cancel₀ _ hT.ne'] at this
    nlinarith
  have hshift : ∀ s, z (c₀ + s) = z (c + s) := by
    intro s
    have := hper.sub_int_mul_eq (x := c + s) q
    rw [← this]
    congr 1
    ring
  have hzr : z (c₀ + r) = z c₀ := by
    have h0 := hshift 0
    rw [add_zero, add_zero] at h0
    rw [hshift, h0]
    have h1 := hper.sub_int_mul_eq (x := c + T') m
    rw [← hret, ← h1]
    congr 1
    ring
  have hr_zero : r = 0 := by
    by_cases hlt' : c₀ + r < T
    · have := hsimple ⟨by linarith, hlt'⟩ ⟨hc₀0, hc₀T⟩ hzr
      linarith
    · exfalso
      have hz' : z (c₀ + r - T) = z c₀ := by rw [hper.sub_eq]; exact hzr
      have := hsimple ⟨by linarith, by linarith⟩ ⟨hc₀0, hc₀T⟩ hz'
      linarith
  have hT'eq : T' = (m : ℝ) * T := by linarith
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m * T := by linarith
    exact_mod_cast (pos_of_mul_pos_left this hT.le)
  refine ⟨m.toNat, by omega, ?_⟩
  rw [hT'eq]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hmpos.le).symm

/-- A simple periodic witness of a hyperbolic orbit has multiplier different from one. -/
theorem multiplier_ne_one_of_simple {V : PolynomialVectorField} {C : Set Plane}
    (hC : IsHyperbolicOrbit V C) {z : ℝ → Plane} {T : ℝ} (hz : IsSolution V z) (hT : 0 < T)
    (hper : Function.Periodic z T) (himage : C = range z) (hsimple : InjOn z (Ico 0 T)) :
    Real.exp (∫ t in (0 : ℝ)..T, divergence V (z t)) ≠ 1 := by
  obtain ⟨w, T', hw, hT', hper', -, himage', hmult⟩ := hC
  have hw0 : w 0 ∈ range z := by rw [← himage, himage']; exact ⟨0, rfl⟩
  obtain ⟨c, hc⟩ := hw0
  have hwz : w = fun t => z (c + t) :=
    Hilbert16.Flows.IsSolution.eq_of_eq (polynomial_contDiff_one V) hw (IsSolution.shift hz c)
      (t₀ := 0) (by simp [hc])
  have hret : z (c + T') = z c := by
    have h1 := hper' 0
    rw [hwz] at h1
    simpa using h1
  obtain ⟨n, hn, hT'eq⟩ := periodic_return_multiple hT hper hsimple hT' hret
  have hcont : Continuous fun t => divergence V (z t) :=
    (continuous_divergence V).comp (Hilbert16.Flows.IsSolution.continuous hz)
  have hcont' : Continuous fun t => divergence V (z (c + t)) :=
    hcont.comp (continuous_const.add continuous_id)
  have hpf : Function.Periodic (fun t => divergence V (z t)) T := fun t => by
    simp only [hper t]
  have hpf' : Function.Periodic (fun t => divergence V (z (c + t))) T := fun t => by
    simp only [← add_assoc, hper (c + t)]
  have hint : ∫ t in (0 : ℝ)..T', divergence V (w t) =
      n * ∫ t in (0 : ℝ)..T, divergence V (z t) := by
    rw [hwz, hT'eq]
    have h1 := hpf'.intervalIntegral_add_zsmul_eq (n : ℤ) 0
      (fun _ _ => hcont'.intervalIntegrable _ _)
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at h1
    rw [h1]
    congr 1
    rw [intervalIntegral.integral_comp_add_left (fun t => divergence V (z t)) c, add_zero]
    have h2 := hpf.intervalIntegral_add_eq c 0
    rw [zero_add] at h2
    exact h2
  intro hone
  apply hmult
  rw [hint, Real.exp_nat_mul, hone, one_pow]

end Hilbert16.MatchingSystems
