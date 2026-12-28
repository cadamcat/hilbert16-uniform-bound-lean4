import Mathlib.Algebra.Group.TypeTags.Basic
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

private abbrev toNat_sub := @(existing% Hilbert16.MixedLayers.sep_toNat_sub from Hilbert16.MixedLayers.Pending.MixedSepRooms)

theorem clock_net_powers {α : Type*} [CommGroup α] (L H Z ZH : α) (p q : ℤ) :
    Z ^ p.toNat * (Z * ZH⁻¹) ^ (-q).toNat *
      (L * Z⁻¹) ^ p.toNat * L⁻¹ ^ (-p).toNat *
      (if 0 ≤ q then (H * L⁻¹) ^ q.toNat
        else ((L * Z⁻¹) * (H * ZH⁻¹)⁻¹) ^ (-q).toNat) =
      L ^ (p - q) * H ^ q := by
  have hp := toNat_sub p
  have hp' : (p.toNat : ℤ) = p + ((-p).toNat : ℤ) := by omega
  by_cases hq : 0 ≤ q
  · have hqn : (-q).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    have hqz : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
    simp only [if_pos hq, hqn, pow_zero, mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow, ofMul_inv,
      ofMul_zpow, ← natCast_zsmul]
    rw [hp', hqz]
    module
  · have hqz : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    simp only [if_neg hq]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow, ofMul_inv,
      ofMul_zpow, ← natCast_zsmul]
    rw [hp', hqz]
    module

theorem monomial_net_powers {α : Type*} [CommGroup α] (L H Z ZH : α)
    (c d s u : ℕ) :
    let p : ℤ := (c : ℤ) - d + s - u
    let q : ℤ := (s : ℤ) - u
    Z ^ p.toNat * (Z * ZH⁻¹) ^ (-q).toNat *
      (L * Z⁻¹) ^ p.toNat * L⁻¹ ^ (-p).toNat *
      (if 0 ≤ q then (H * L⁻¹) ^ q.toNat
        else ((L * Z⁻¹) * (H * ZH⁻¹)⁻¹) ^ (-q).toNat) =
      L ^ c * L⁻¹ ^ d * H ^ s * H⁻¹ ^ u := by
  dsimp only
  rw [clock_net_powers]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_pow, ofMul_inv,
    ofMul_zpow, ← natCast_zsmul]
  module

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
