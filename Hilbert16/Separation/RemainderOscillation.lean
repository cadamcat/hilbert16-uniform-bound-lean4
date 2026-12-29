import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.ProxyRemainder
import Hilbert16.Separation.ReciprocalDisks
/-!
The analytic triangular remainder follows its specified real background
with one common vanishing error on the entire domain. Its vertical
oscillation is therefore small even without a disk margin. On admitted
disks, Cauchy's estimate gives a small coefficient of the owning rate.
Source: §3, lines 321–433 and 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Removing the constant term leaves only positive height powers in
the actual finite imaginary Taylor polynomial, at every physical height. -/
theorem norm_realTaylor_sub_reference_le {N : ℕ} {reference : ℝ → ℂ} {u v M : ℝ}
    (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ M) :
    ‖realTaylor N reference u v - reference u‖ ≤
      ∑ h ∈ Finset.range N, |v| ^ (h + 1) * M := by
  have heq : realTaylor N reference u v - reference u =
      ∑ h ∈ Finset.range N,
        (Complex.I * (v : ℂ)) ^ (h + 1) / ((h + 1).factorial : ℂ) *
          realJet (h + 1) reference u := by
    unfold realTaylor
    rw [Finset.sum_range_succ']
    simp [realJet]
  rw [heq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  have hfac : (1 : ℝ) ≤ (h + 1).factorial := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (h + 1))
  have hcoeff : |v| ^ (h + 1) / ((h + 1).factorial : ℝ) ≤ |v| ^ (h + 1) :=
    div_le_self (pow_nonneg (abs_nonneg _) _) hfac
  have hj := hjet (h + 1) (by have := Finset.mem_range.mp hh; omega)
  simpa only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, norm_natCast, one_mul] using
    mul_le_mul hcoeff hj (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem original_start_lt_of_proxy_mem (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (hz : z ∈ B.domain i) : (A.test i).geometry.commonStart < z.re := by
  obtain ⟨sign, hsign⟩ := hz
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
  simpa only [(A.test i).geometry.common_start] using hband.1

/-- One explicit common error absorbs the absolute correction, finite
Taylor residual and all positive-height background Taylor terms. -/
noncomputable def remainderBackgroundError (B : CoupledProxyFamily G) : VanishingModulus where
  value u := (coupledIdentityError B).value u +
    ∑ h ∈ Finset.range R.taylorOrder,
      (A.commonBound * Real.exp (-u)) ^ (h + 1) * A.commonBound
  nonnegative u := add_nonneg ((coupledIdentityError B).nonnegative u)
    (Finset.sum_nonneg fun h _ => mul_nonneg
      (pow_nonneg (mul_nonneg A.commonBound_positive.le (Real.exp_pos _).le) _) A.commonBound_positive.le)
  tends_zero := by
    have hbase : Tendsto (fun u : ℝ => A.commonBound * Real.exp (-u)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A.commonBound
    have hsum : Tendsto (fun u : ℝ => ∑ h ∈ Finset.range R.taylorOrder,
        (A.commonBound * Real.exp (-u)) ^ (h + 1) * A.commonBound) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.range R.taylorOrder) (a := fun _ => (0 : ℝ))
        (fun h _ => by simpa only [zero_pow (Nat.succ_ne_zero _), zero_mul] using
          (hbase.pow (h + 1)).mul_const A.commonBound)
      simpa only [Finset.sum_const_zero] using h
    simpa only [add_zero] using (coupledIdentityError B).tends_zero.add hsum

/-- The actual dependent retained or preceding remainder differs from
its specified REAL background by one common vanishing modulus throughout
the full domain, with no unit-height or left-margin restriction. -/
theorem norm_proxyTriangularRemainder_sub_background_le (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖proxyTriangularRemainder B i r z - ((A.test i).path.referenceBackground z.re r : ℂ)‖ ≤
      (remainderBackgroundError B).value z.re := by
  let reference : ℝ → ℂ := fun w => ((A.test i).path.referenceBackground w r : ℂ)
  have href : (A.backgroundControl i true r r).reference = reference := by
    funext w
    exact A.background_reference i true r r w
  have hjet (a : ℕ) (ha : a ≤ R.taylorOrder) : ‖realJet a reference z.re‖ ≤ A.commonBound := by
    rw [← href]
    exact controlled_background_reference_jet_bound A i true r r (by omega)
      (original_start_lt_of_proxy_mem B hz)
  have htaylor := norm_realTaylor_sub_reference_le (v := z.im) hjet
  have hwidth := (proxy_domain_exponential_width B hz).2
  have htail : (∑ h ∈ Finset.range R.taylorOrder, |z.im| ^ (h + 1) * A.commonBound) ≤
      ∑ h ∈ Finset.range R.taylorOrder,
        (A.commonBound * Real.exp (-z.re)) ^ (h + 1) * A.commonBound :=
    Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hwidth _) A.commonBound_positive.le
  exact (norm_sub_le_norm_sub_add_norm_sub (proxyTriangularRemainder B i r z)
    (realTaylor R.taylorOrder reference z.re z.im) (reference z.re)).trans
      (add_le_add (norm_proxy_dependent_residual_le_error B hindex hr hz) (htaylor.trans htail))

/-- A sufficiently large actual preceding slope puts the whole wider
previous-rate tube within the admitted disk-center height range. -/
theorem preceding_tube_height_le_disk_center_height (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {W : ℝ} {z : ℂ}
    (hstart : (B.narrowing i).geometry.commonStart < z.re)
    (hslope : 64 * W ≤ precedingSlope (A.test i).path p hp z.re)
    (hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) := by
  have hrate := (B.narrowing i).geometry.rates_positive true p z.re (by
    rwa [(B.narrowing i).geometry.common_start])
  have hprevious := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) z.re (by
    rwa [(B.narrowing i).geometry.common_start])
  have h := (le_div_iff₀ hrate).mp hslope
  dsimp only [precedingSlope, precedingGapSpeed] at h
  apply hheight.trans
  apply (div_le_div_iff₀ hprevious (by positivity : 0 < 32 * (A.test i).path.rate p z.re)).mpr
  nlinarith only [h, hrate]

end Hilbert16.Separation
