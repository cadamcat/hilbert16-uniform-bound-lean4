import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffLeading
/-!
# Quadratic background remainder

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- The Taylor polynomial minus its constant and linear terms is quadratic
in the height when all reference jets are bounded. -/
theorem norm_realTaylor_sub_linear_le {N : ℕ} {reference : ℝ → ℂ} {u v M : ℝ}
    (hN : 1 ≤ N) (hv : |v| ≤ 1) (hM : 0 ≤ M)
    (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ M) :
    ‖realTaylor N reference u v - reference u - Complex.I * (v : ℂ) * realJet 1 reference u‖ ≤
      N * M * v ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have heq : realTaylor (n + 1) reference u v - reference u -
      Complex.I * (v : ℂ) * realJet 1 reference u =
      ∑ h ∈ Finset.range n,
        (Complex.I * (v : ℂ)) ^ (h + 2) / ((h + 2).factorial : ℂ) *
          realJet (h + 2) reference u := by
    unfold realTaylor
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [realJet, Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, pow_one, Nat.factorial_one, zero_add,
      Function.iterate_one]
    ring_nf
  rw [heq]
  apply (norm_sum_le _ _).trans
  have hterm : ∀ h ∈ Finset.range n,
      ‖(Complex.I * (v : ℂ)) ^ (h + 2) / ((h + 2).factorial : ℂ) * realJet (h + 2) reference u‖ ≤
        M * v ^ 2 := by
    intro h hh
    have hfac : (1 : ℝ) ≤ (h + 2).factorial := by
      exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (h + 2))
    have hpow : |v| ^ (h + 2) ≤ v ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_of_le_one (abs_nonneg _) hv (by omega)
    have hcoeff : |v| ^ (h + 2) / ((h + 2).factorial : ℝ) ≤ v ^ 2 :=
      (div_le_self (pow_nonneg (abs_nonneg _) _) hfac).trans hpow
    have hj := hjet (h + 2) (by have := Finset.mem_range.mp hh; omega)
    have h1 : ‖(Complex.I * (v : ℂ)) ^ (h + 2) / ((h + 2).factorial : ℂ) *
        realJet (h + 2) reference u‖ =
        |v| ^ (h + 2) / ((h + 2).factorial : ℝ) * ‖realJet (h + 2) reference u‖ := by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, norm_natCast, one_mul]
    rw [h1]
    calc _ ≤ v ^ 2 * M := mul_le_mul hcoeff hj (norm_nonneg _) (sq_nonneg _)
      _ = M * v ^ 2 := by ring
  calc ∑ h ∈ Finset.range n, _ ≤ ∑ _h ∈ Finset.range n, M * v ^ 2 := Finset.sum_le_sum hterm
    _ = n * (M * v ^ 2) := by simp
    _ ≤ ((n + 1 : ℕ) : ℝ) * M * v ^ 2 := by
        push_cast
        have : 0 ≤ M * v ^ 2 := mul_nonneg hM (sq_nonneg _)
        nlinarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual background has its common finite Taylor error on every
original band, with the same specified reference on all determinations. -/
theorem norm_band_background_sub_realTaylor (i : ι) (sign : Bool) (j r : Fin m)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    ‖((A.test i).geometry.determination sign j).background z r -
      realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u r : ℂ)) z.re z.im‖ ≤
      A.commonBound * |z.im| ^ (R.taylorOrder + 1) := by
  let control := A.backgroundControl i sign j r
  have hmem := A.background_domain i sign j r ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hpoint : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have h := control.comparison 0 (Nat.zero_le _) z.re z.im (by
    rwa [hpoint])
  have href : control.reference = fun u => ((A.test i).path.referenceBackground u r : ℂ) := by
    funext u
    exact A.background_reference i sign j r u
  simp only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero] at h
  rw [href, hpoint, A.background_value i sign j r hz] at h
  exact h.trans (mul_le_mul_of_nonneg_right (A.background_bound i sign j r)
    (pow_nonneg (abs_nonneg _) _))

/-- With Taylor order at least one, a band background differs from its real
reference plus the vertical first-order term by a quadratic amount. -/
theorem norm_band_background_quadratic_remainder_le (htaylor : 1 ≤ R.taylorOrder)
    (i : ι) (sign : Bool) (j r : Fin m)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z r -
      ((A.test i).path.referenceBackground z.re r : ℂ) - Complex.I * (z.im : ℂ) *
        ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ ≤
      (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hA := A.commonBound_positive
  let reference : ℝ → ℂ := fun u => ((A.test i).path.referenceBackground u r : ℂ)
  have href : (A.backgroundControl i true r r).reference = reference := by
    funext u
    exact A.background_reference i true r r u
  have hjet (a : ℕ) (ha : a ≤ R.taylorOrder) : ‖realJet a reference z.re‖ ≤ A.commonBound := by
    rw [← href]
    exact controlled_background_reference_jet_bound A i true r r (by omega) hu
  have hjet1 : realJet 1 reference z.re =
      ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ) := by
    have hbg : Differentiable ℝ (fun v => (A.test i).path.referenceBackground v r) :=
      (contDiff_pi.mp (A.test i).path.referenceBackground_smooth r).differentiable (by simp)
    have hd := (hbg z.re).hasDerivAt.ofReal_comp
    simp only [realJet, Function.iterate_one, reference, hd.deriv]
  have htay := norm_realTaylor_sub_linear_le (v := z.im) htaylor hv hA.le hjet
  rw [hjet1] at htay
  have hbg := norm_band_background_sub_realTaylor (A := A) i sign j r hz
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ z.im ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) hv (by omega)
  have hsplit : ((A.test i).geometry.determination sign j).background z r -
      ((A.test i).path.referenceBackground z.re r : ℂ) - Complex.I * (z.im : ℂ) *
        ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ) =
      (((A.test i).geometry.determination sign j).background z r -
        realTaylor R.taylorOrder reference z.re z.im) +
      (realTaylor R.taylorOrder reference z.re z.im - reference z.re - Complex.I * (z.im : ℂ) *
        ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)) := by
    simp only [reference]; ring
  rw [hsplit]
  have h1 : A.commonBound * |z.im| ^ (R.taylorOrder + 1) ≤ A.commonBound * z.im ^ 2 :=
    mul_le_mul_of_nonneg_left hpow hA.le
  calc _ ≤ ‖((A.test i).geometry.determination sign j).background z r -
        realTaylor R.taylorOrder reference z.re z.im‖ +
        ‖realTaylor R.taylorOrder reference z.re z.im - reference z.re - Complex.I * (z.im : ℂ) *
          ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ A.commonBound * z.im ^ 2 + R.taylorOrder * A.commonBound * z.im ^ 2 := add_le_add (hbg.trans h1) htay
    _ = (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := by ring

/-- The real part of a band background is its reference up to a quadratic
amount. -/
theorem abs_band_background_re_sub_reference_le (htaylor : 1 ≤ R.taylorOrder)
    (i : ι) (sign : Bool) (j r : Fin m)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    |(((A.test i).geometry.determination sign j).background z r).re -
      (A.test i).path.referenceBackground z.re r| ≤
      (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := by
  have h := norm_band_background_quadratic_remainder_le htaylor i sign j r hz hv
  have hre := (Complex.abs_re_le_norm _).trans h
  simpa using hre

end Hilbert16.PackageProofs.SourceRatios
