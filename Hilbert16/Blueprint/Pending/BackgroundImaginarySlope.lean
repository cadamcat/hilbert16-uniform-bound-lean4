import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Imaginary slopes of controlled packet backgrounds -/

noncomputable section

namespace Hilbert16.Blueprint

set_option autoImplicit false

private theorem abs_im_realTaylor_le (N : ℕ) (reference : ℝ → ℂ)
    (u v M : ℝ) (hv : |v| ≤ 1) (href : (reference u).im = 0)
    (hjet : ∀ a, a ≤ N → ‖realJet a reference u‖ ≤ M) :
    |(realTaylor N reference u v).im| ≤ 2 * M * |v| := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u
  let tail : Finset ℕ := (Finset.range (N + 1)).filter (fun h => 1 ≤ h)
  have hsplit : realTaylor N reference u v =
      reference u + ∑ h ∈ tail, term h := by
    unfold realTaylor
    have hfilters := Finset.sum_filter_add_sum_filter_not
      (Finset.range (N + 1)) (fun h => 1 ≤ h) term
    have hzero :
        (∑ h ∈ (Finset.range (N + 1)).filter (fun h => ¬ 1 ≤ h), term h) = term 0 := by
      rw [Finset.sum_eq_single 0]
      · intro h hh hne
        have hnot := (Finset.mem_filter.mp hh).2
        exact (hne (by omega)).elim
      · intro h0
        exact False.elim (h0 (by simp))
    have hterm0 : term 0 = reference u := by simp [term, realJet]
    rw [← hfilters, hzero, hterm0]
    exact add_comm _ _
  have hcoeffsum :
      (∑ h ∈ tail, (1 / (h.factorial : ℝ))) ≤ 2 := by
    simpa [tail] using
      (Complex.sum_div_factorial_le (α := ℝ) 1 (N + 1) (by omega))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hjet 0 (Nat.zero_le _))
  have hterm_bound : ∀ h ∈ tail,
      ‖term h‖ ≤ (M * |v|) * (1 / (h.factorial : ℝ)) := by
    intro h hh
    have hhmem := Finset.mem_filter.mp hh
    have hlarge : 1 ≤ h := hhmem.2
    have hsmall : h ≤ N := by
      have := Finset.mem_range.mp hhmem.1
      omega
    have hpow : |v| ^ h ≤ |v| := by
      rw [show h = (h - 1) + 1 by omega, pow_succ]
      calc
        |v| ^ (h - 1) * |v| ≤ 1 * |v| :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg v) hv) (abs_nonneg v)
        _ = |v| := one_mul _
    have hfact : (0 : ℝ) < (h.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos h
    have hjet' := hjet h (by omega)
    have hnorm : ‖term h‖ =
        (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := by
      simp [term, Complex.norm_I]
    rw [hnorm]
    calc
      (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ ≤
          (|v| / (h.factorial : ℝ)) * M := by
        exact mul_le_mul
          (div_le_div_of_nonneg_right hpow (by positivity)) hjet'
          (norm_nonneg _) (div_nonneg (abs_nonneg _) (le_of_lt hfact))
      _ = (M * |v|) * (1 / (h.factorial : ℝ)) := by ring
  have htailsum :
      (∑ h ∈ tail, ‖term h‖) ≤ 2 * M * |v| := by
    calc
      (∑ h ∈ tail, ‖term h‖) ≤
          ∑ h ∈ tail, (M * |v|) * (1 / (h.factorial : ℝ)) :=
        Finset.sum_le_sum (fun h hh => hterm_bound h hh)
      _ = (M * |v|) * ∑ h ∈ tail, (1 / (h.factorial : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ (M * |v|) * 2 :=
        mul_le_mul_of_nonneg_left hcoeffsum (mul_nonneg hM (abs_nonneg _))
      _ = 2 * M * |v| := by ring
  calc
    |(realTaylor N reference u v).im| = |(∑ h ∈ tail, term h).im| := by
      rw [hsplit]
      simp only [Complex.add_im, href, zero_add]
    _ ≤ ‖∑ h ∈ tail, term h‖ := Complex.abs_im_le_norm _
    _ ≤ ∑ h ∈ tail, ‖term h‖ := norm_sum_le _ _
    _ ≤ 2 * M * |v| := htailsum

/-- Use the zero-index room's real ray and the common reference to bound
every band's real jets by the family's common bound. At order zero, the
Taylor comparison then bounds the imaginary part: its constant term is real,
the positive Taylor terms contribute at most twice the bound times the
height, and the remainder contributes at most once that quantity.
Source: 02-flags.tex:352–364;04-calculus.tex:46–70;08-mixed.tex:171–193. -/
theorem ControlledPacketTests.background_imaginary_slope
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (band : Fin m)
    (z : ℂ) (room : z ∈ ((A.test i).geometry.room sign band).domain)
    (height : |z.im| ≤ 1) (l : Fin m) (hf : (A.test i).workingAnchor - R.backstep ≤ z.re) :
    |(((A.test i).geometry.determination sign band).background z l).im| ≤
      3 * A.commonBound * |z.im| := by
  let B := A.backgroundControl i sign band l
  let root : Fin m := ⟨0, by have h := band.isLt; omega⟩
  have hroot := (A.test i).geometry.root_ray root rfl sign z.re (by
    simpa only [(A.test i).geometry.common_start] using room.1)
  have hrootdomain := A.background_domain i sign root l ⟨hroot, by simpa using hf⟩
  have hreference : B.reference = (A.backgroundControl i sign root l).reference := by
    funext u
    rw [A.background_reference i sign band l u, A.background_reference i sign root l u]
  have hjet : ∀ a, a ≤ R.taylorOrder →
      ‖realJet a B.reference z.re‖ ≤ A.commonBound := by
    intro a ha
    rw [hreference]
    exact ((A.backgroundControl i sign root l).real_jet_bound a (by omega) z.re
      ⟨0, by simpa using hrootdomain⟩).trans (A.background_bound i sign root l)
  have href : (B.reference z.re).im = 0 := by
    rw [A.background_reference i sign band l z.re]
    simp
  have hzsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hBdomain : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ B.domain := by
    rw [hzsplit]
    exact A.background_domain i sign band l ⟨room, hf⟩
  have hcomparison := B.comparison 0 (Nat.zero_le _) z.re z.im hBdomain
  have herror : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero, hzsplit] using
      hcomparison
  have hpower : |z.im| ^ (R.taylorOrder + 1) ≤ |z.im| := by
    calc
      |z.im| ^ (R.taylorOrder + 1) = |z.im| ^ R.taylorOrder * |z.im| := by
        rw [pow_succ]
      _ ≤ 1 * |z.im| :=
        mul_le_mul_of_nonneg_right
          (pow_le_one₀ (abs_nonneg z.im) height) (abs_nonneg z.im)
      _ = |z.im| := one_mul _
  have herror' : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      A.commonBound * |z.im| := by
    exact herror.trans ((mul_le_mul_of_nonneg_left hpower B.constant_positive.le).trans
      (mul_le_mul_of_nonneg_right (A.background_bound i sign band l) (abs_nonneg _)))
  have htaylor := abs_im_realTaylor_le R.taylorOrder B.reference z.re z.im
    A.commonBound height href hjet
  have hval := A.background_value i sign band l room
  have him : (B.value z).im =
      (B.value z - realTaylor R.taylorOrder B.reference z.re z.im).im +
        (realTaylor R.taylorOrder B.reference z.re z.im).im := by
    simp
  have hmain : |(B.value z).im| ≤ 3 * A.commonBound * |z.im| := by
    calc
      |(B.value z).im| ≤
        |(B.value z - realTaylor R.taylorOrder B.reference z.re z.im).im| +
          |(realTaylor R.taylorOrder B.reference z.re z.im).im| := by
        rw [him]
        exact abs_add_le _ _
      _ ≤ ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ +
          |(realTaylor R.taylorOrder B.reference z.re z.im).im| :=
        add_le_add (Complex.abs_im_le_norm _) le_rfl
      _ ≤ A.commonBound * |z.im| + 2 * A.commonBound * |z.im| :=
        add_le_add herror' htaylor
      _ = 3 * A.commonBound * |z.im| := by ring
  calc
    |(((A.test i).geometry.determination sign band).background z l).im| =
        |(B.value z).im| := by rw [hval]
    _ ≤ 3 * A.commonBound * |z.im| := hmain

end Hilbert16.Blueprint
