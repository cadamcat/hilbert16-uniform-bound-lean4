import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxAffine
/-! # Vertical jets of a triangular logarithmic expression -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths Hilbert16.OneRateLayers.PathSupply.OnPath

/-- On one vertical interval, an affine sum of exponentials is controlled by
the scale of its first surviving coefficient. This also applies to the
difference of two dependent logarithms with a common leading term.
Source: `02-flags.tex:419–424,493–501,510–547`. -/
theorem affineChart_vertical_jets {m N p : ℕ} {U : Set ℝ} (openU : IsOpen U)
    {K M : ℝ} (Knonneg : 0 ≤ K) (Mnonneg : 0 ≤ M)
    (c : Fin m → ℝ) (lead : Fin m) (zeroBefore : ∀ l, l < lead → c l = 0)
    (f : Fin m → ℝ) (g : Fin m → ℝ → ℂ) (β : ℝ → ℂ)
    (smooth : ∀ l, VSm (g l) U) (βsmooth : VSm β U) (βjets : VJ N M β U)
    (positive : ∀ l, lead ≤ l → 1 ≤ f l) (ordered : ∀ l, lead ≤ l → f l ≤ f lead)
    (jets : ∀ l, lead ≤ l → VJ N (K * f l * plog p (f l)) (g l) U)
    (close : ∀ l, lead ≤ l → ∀ w ∈ U, (g l w).re ≤ f l + 1) :
    VJ N ((coeffMass c * (Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N)) + M) *
        Real.exp (f lead) * plog ((p + 1) * N) (Real.exp (f lead)))
      (fun w => ∑ l, (c l : ℂ) * Complex.exp (g l w) + β w) U := by
  let L : ℝ := Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N)
  let q := (p + 1) * N
  let Z := Real.exp (f lead)
  have Lnonneg : 0 ≤ L := by dsimp [L]; positivity
  have Zlarge : 1 ≤ Z := Real.one_le_exp (zero_le_one.trans (positive lead le_rfl))
  have expSmooth (l : Fin m) : VSm (fun w => Complex.exp (g l w)) U :=
    fun r => Complex.contDiff_exp.comp_contDiffOn (smooth l r)
  have terms (l : Fin m) : VJ N (|c l| * (L * Z * plog q Z))
      (fun w => (c l : ℂ) * Complex.exp (g l w)) U := by
    by_cases earlier : l < lead
    · simpa only [zeroBefore l earlier, Complex.ofReal_zero, zero_mul, abs_zero] using
        (VJ.zero (S := N) U)
    · have h := le_of_not_gt earlier
      have expBound := vexp_term openU Knonneg (positive l h) (jets l h)
        (smooth l) (close l h)
      have scale := Real.exp_le_exp.mpr (ordered l h)
      have poly := plog_mono (Real.one_le_exp (zero_le_one.trans (positive l h))) scale q
      have grow : L * Real.exp (f l) * plog q (Real.exp (f l)) ≤ L * Z * plog q Z :=
        mul_le_mul (mul_le_mul_of_nonneg_left scale Lnonneg) poly
          (plog_nonneg (Real.one_le_exp (zero_le_one.trans (positive l h))) _) (by positivity)
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (expBound.mono grow).const_mul openU (expSmooth l) (c l : ℂ)
  have sumJets := VJ.sum Finset.univ openU (fun l _ => terms l)
    (fun l => (expSmooth l).const_mul (c l : ℂ))
  have βbound : M ≤ M * Z * plog q Z := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * (Z * plog q Z) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le Zlarge (one_le_plog Zlarge _)) Mnonneg
      _ = M * Z * plog q Z := by ring
  apply (sumJets.add openU (βjets.mono βbound)
    (VSm.sum Finset.univ (fun l => (expSmooth l).const_mul (c l : ℂ))) βsmooth).mono
  rw [← Finset.sum_mul]
  have identity : coeffMass c * (L * Z * plog q Z) + M * Z * plog q Z =
      (coeffMass c * L + M) * Z * plog q Z := by ring
  exact identity.le

#print axioms affineChart_vertical_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
