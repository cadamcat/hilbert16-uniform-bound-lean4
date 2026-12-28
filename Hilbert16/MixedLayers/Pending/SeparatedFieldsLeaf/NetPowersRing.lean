import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.NetPowers
namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

theorem monomial_net_powers_ring {R : Type*} [CommRing R]
    (L Li H Hi Z Zi ZH ZHi : R) (hL : L * Li = 1) (hH : H * Hi = 1)
    (hZ : Z * Zi = 1) (hZH : ZH * ZHi = 1) (c d s u : ℕ) :
    let p : ℤ := (c : ℤ) - d + s - u
    let q : ℤ := (s : ℤ) - u
    Z ^ p.toNat * (Z * ZHi) ^ (-q).toNat *
      (L * Zi) ^ p.toNat * Li ^ (-p).toNat *
      (if 0 ≤ q then (H * Li) ^ q.toNat else ((L * Zi) * (ZH * Hi)) ^ (-q).toNat) =
      L ^ c * Li ^ d * H ^ s * Hi ^ u := by
  let l : Rˣ := ⟨L, Li, hL, by simpa only [mul_comm] using hL⟩
  let h : Rˣ := ⟨H, Hi, hH, by simpa only [mul_comm] using hH⟩
  let z : Rˣ := ⟨Z, Zi, hZ, by simpa only [mul_comm] using hZ⟩
  let zh : Rˣ := ⟨ZH, ZHi, hZH, by simpa only [mul_comm] using hZH⟩
  have hu := monomial_net_powers l h z zh c d s u
  dsimp only at hu ⊢
  simp only [mul_inv_rev, inv_inv] at hu
  have hv := congrArg (fun x : Rˣ => (x : R)) hu
  have hlv : (l : R) = L := rfl
  have hliv : ((l⁻¹ : Rˣ) : R) = Li := rfl
  have hhv : (h : R) = H := rfl
  have hhiv : ((h⁻¹ : Rˣ) : R) = Hi := rfl
  have hzv : (z : R) = Z := rfl
  have hziv : ((z⁻¹ : Rˣ) : R) = Zi := rfl
  have hzhv : (zh : R) = ZH := rfl
  have hzhiv : ((zh⁻¹ : Rˣ) : R) = ZHi := rfl
  simpa only [apply_ite, Units.val_mul, Units.val_pow_eq_pow_val,
    hlv, hliv, hhv, hhiv, hzv, hziv, hzhv, hzhiv] using hv

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
