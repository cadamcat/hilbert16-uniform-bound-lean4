import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastLinearNormalization
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.FastSubstitution
import Hilbert16.MixedLayers.Pending.LiftMul
import Hilbert16.MixedLayers.Pending.PowAddMonomial
import Hilbert16.MixedLayers.Pending.SliceLiftMul
import Hilbert16.MixedLayers.Pending.SliceVcomp
import Hilbert16.MixedLayers.Pending.VcompC
/-!
# Lifting is a ring homomorphism; slices of substitutions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

theorem cf_C (a : ℂ) (μ : Fin n → ℕ) : cf (MvPowerSeries.C a) μ = if μ = 0 then a else 0 := by
  have := cf_one μ
  rw [← mul_one (MvPowerSeries.C a), cf_C_mul, this]
  split_ifs <;> simp

theorem eq_zero_iff_front_last (ν : Fin (n + 1) → ℕ) :
    ν = 0 ↔ ν (Fin.last n) = 0 ∧ (fun i => ν (Fin.castAdd 1 i)) = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hl, hf⟩
    rw [← append_front_last ν, hf, hl]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

theorem liftF_C (a : ℂ) : liftF (MvPowerSeries.C a : FastSeries n) = MvPowerSeries.C a :=
  ser_ext fun ν => by
    rw [cf_liftF, cf_C, cf_C]
    by_cases hl : ν (Fin.last n) = 0
    · by_cases hf : (fun i => ν (Fin.castAdd 1 i)) = 0
      · have h0 : ν = 0 := (eq_zero_iff_front_last ν).2 ⟨hl, hf⟩
        rw [if_pos hl, if_pos hf, if_pos h0]
      · have h0 : ν ≠ 0 := fun h0 => hf ((eq_zero_iff_front_last ν).1 h0).2
        rw [if_pos hl, if_neg hf, if_neg h0]
    · have h0 : ν ≠ 0 := fun h0 => hl ((eq_zero_iff_front_last ν).1 h0).1
      rw [if_neg hl, if_neg h0]

/-- Lifting fast series to joint series as a ring homomorphism. -/
def liftFHom : FastSeries n →+* FastSeries (n + 1) where
  toFun := liftF
  map_one' := by simpa using liftF_C (n := n) 1
  map_mul' := liftF_mul
  map_zero' := by simpa using liftF_C (n := n) 0
  map_add' := liftF_add

theorem liftFHom_apply (s : FastSeries n) : liftFHom s = liftF s := rfl

theorem liftS_eq_map (f : StateSeries n) : liftS f = PowerSeries.map liftFHom f := by
  ext j : 1
  rw [coeff_liftS, PowerSeries.coeff_map, liftFHom_apply]

theorem liftS_mul (f g : StateSeries n) : liftS (f * g) = liftS f * liftS g := by
  simp only [liftS_eq_map, map_mul]

theorem liftS_add (f g : StateSeries n) : liftS (f + g) = liftS f + liftS g := by
  simp only [liftS_eq_map, map_add]

theorem liftS_sub (f g : StateSeries n) : liftS (f - g) = liftS f - liftS g := by
  simp only [liftS_eq_map, map_sub]

theorem liftS_C (s : FastSeries n) : liftS (PowerSeries.C s) = PowerSeries.C (liftF s) := by
  rw [liftS_eq_map, PowerSeries.map_C, liftFHom_apply]

theorem liftS_X : liftS (PowerSeries.X : StateSeries n) = PowerSeries.X := by
  rw [liftS_eq_map, PowerSeries.map_X]

theorem derivative_liftS (f : StateSeries n) :
    PowerSeries.derivative (liftS f) = liftS (PowerSeries.derivative f) := by
  ext j : 1
  rw [PowerSeries.coeff_derivative, coeff_liftS, coeff_liftS, PowerSeries.coeff_derivative,
    ← liftFHom_apply, ← liftFHom_apply, map_mul]
  congr 1
  simp

theorem vcomp_zero (φ : FastSeries n) : vcomp (0 : StateSeries n) φ = 0 := by
  simpa using vcomp_C (0 : FastSeries n) φ

/-- An agreement of joint series on `fiberSet J M` follows from agreement of the slices. -/
theorem agreeOn_fiberSet_of_slices {J : Set (Fin n → ℕ)} {M : ℕ} {s t : FastSeries (n + 1)}
    (h : ∀ k, k ≤ M → AgreeOn J (slice k s) (slice k t)) : AgreeOn (fiberSet J M) s t := by
  intro ν hν
  have := h _ hν.2 _ hν.1
  rwa [cf_slice, cf_slice, append_front_last] at this

theorem fiberPoly_coeff_zero (T : FastSeries (n + 1)) (k : ℕ) : (fiberPoly T k).coeff 0 = 0 := by
  simp only [fiberPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [if_neg]
  have := (Finset.mem_Icc.mp hl).1
  omega

/-- The fiber-degree `0` slice of a substitution is the substitution of the graph. -/
theorem slice_zero_vcomp_liftS {T : FastSeries (n + 1)} (hT : MvPowerSeries.constantCoeff T = 0)
    (f : StateSeries n) : slice 0 (vcomp (liftS f) T) = vcomp f (slice 0 T) := by
  rw [slice_vcomp_liftS hT, Finset.sum_range_one, pow_zero, Polynomial.coeff_one_zero, mul_one,
    taylorShift_zero]

theorem fiberPoly_one (T : FastSeries (n + 1)) :
    fiberPoly T 1 = Polynomial.monomial 1 (slice 1 T) := by
  simp [fiberPoly]

/-- The fiber-degree `1` slice of a substitution is `f'(φ) T₁`. -/
theorem slice_one_vcomp_liftS {T : FastSeries (n + 1)} (hT : MvPowerSeries.constantCoeff T = 0)
    (f : StateSeries n) :
    slice 1 (vcomp (liftS f) T) = vcomp (PowerSeries.derivative f) (slice 0 T) * slice 1 T := by
  rw [slice_vcomp_liftS hT, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    Polynomial.coeff_one, if_neg one_ne_zero, mul_zero, zero_add, taylorShift_one, fiberPoly_one,
    Polynomial.coeff_monomial, if_pos rfl]

end Hilbert16.MixedLayers
