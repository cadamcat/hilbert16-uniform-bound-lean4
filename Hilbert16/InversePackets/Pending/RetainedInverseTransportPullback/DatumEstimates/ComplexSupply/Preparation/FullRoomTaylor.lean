import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackgroundOrder
import Hilbert16.FlagPaths.TaylorPoly
/-! # Lower Taylor orders on bounded-height background domains -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Hilbert16.Blueprint

private theorem boundedHeight_pow (N p q : ℕ) (hq : q ≤ p) (hp : p ≤ N + 1)
    (v height : ℝ) (hv : |v| ≤ height) :
    |v| ^ p ≤ (max 1 height) ^ (N + 1) * |v| ^ q := by
  have hfactor : |v| ^ (p - q) ≤ (max 1 height) ^ (N + 1) :=
    (pow_le_pow_left₀ (abs_nonneg v) (hv.trans (le_max_right _ _)) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  calc
    |v| ^ p = |v| ^ q * |v| ^ (p - q) := by rw [← pow_add]; congr 1; omega
    _ ≤ |v| ^ q * (max 1 height) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left hfactor (pow_nonneg (abs_nonneg _) _)
    _ = _ := mul_comm _ _

private theorem boundedHeight_taylor_tail (N M a : ℕ) (hMN : M ≤ N) (ha : a ≤ M)
    (reference : ℝ → ℂ) (u v height K : ℝ) (hK : 0 < K) (hv : |v| ≤ height)
    (hjet : ∀ r, r ≤ N + 1 → ‖realJet r reference u‖ ≤ K) :
    ‖realJet a (realTaylor N reference u) v - realJet a (realTaylor M reference u) v‖ ≤
      ((N + 1 : ℕ) : ℝ) * K * (max 1 height) ^ (N + 1) * |v| ^ (M + 1 - a) := by
  let term : ℕ → ℂ := fun r =>
    (Complex.I ^ r / (r.factorial : ℂ) * realJet r reference u) *
      ((r.descFactorial a * v ^ (r - a) : ℝ) : ℂ)
  have hdiff : realJet a (realTaylor N reference u) v -
      realJet a (realTaylor M reference u) v =
        ∑ r ∈ Finset.range (N + 1) with M + 1 ≤ r, term r := by
    rw [Hilbert16.FlagPaths.realJet_realTaylor, Hilbert16.FlagPaths.realJet_realTaylor]
    rw [Finset.sum_range_sub_sum_range (show M + 1 ≤ N + 1 by omega)]
  have hterm r (hr : r ∈ (Finset.range (N + 1)).filter (fun r => M + 1 ≤ r)) :
      ‖term r‖ ≤ K * (max 1 height) ^ (N + 1) * |v| ^ (M + 1 - a) := by
    rcases Finset.mem_filter.mp hr with ⟨hrN, hrM⟩
    have hrN' : r ≤ N := by have := Finset.mem_range.mp hrN; omega
    have har : a ≤ r := by omega
    have hdescNat : r.descFactorial a ≤ r.factorial := by
      have hfac := Nat.factorial_mul_descFactorial har
      have hpos : 1 ≤ (r - a).factorial := by exact_mod_cast Nat.factorial_pos (r - a)
      nlinarith
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hcoeff : 1 / (r.factorial : ℝ) * (r.descFactorial a : ℝ) ≤ 1 := by
      have hdesc : (r.descFactorial a : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast hdescNat
      have hdiv : (r.descFactorial a : ℝ) / (r.factorial : ℝ) ≤ 1 :=
        (div_le_iff₀ hfac).2 (by simpa using hdesc)
      calc
        1 / (r.factorial : ℝ) * (r.descFactorial a : ℝ) =
            (r.descFactorial a : ℝ) / (r.factorial : ℝ) := by ring
        _ ≤ 1 := hdiv
    have hpow := boundedHeight_pow N (r - a) (M + 1 - a) (by omega) (by omega) v height hv
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
    have hdesc0 : 0 ≤ (r.descFactorial a : ℝ) := Nat.cast_nonneg _
    calc
      1 / (r.factorial : ℝ) * ‖realJet r reference u‖ *
          (|(r.descFactorial a : ℝ)| * |v| ^ (r - a)) =
          (1 / (r.factorial : ℝ) * (r.descFactorial a : ℝ)) *
            ‖realJet r reference u‖ * |v| ^ (r - a) := by
              rw [abs_of_nonneg hdesc0]; ring
      _ ≤ (1 * K) * |v| ^ (r - a) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcoeff (hjet r (by omega)) (norm_nonneg _) (by positivity))
          (pow_nonneg (abs_nonneg _) _)
      _ ≤ (1 * K) * ((max 1 height) ^ (N + 1) * |v| ^ (M + 1 - a)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  let tail := (Finset.range (N + 1)).filter (fun r => M + 1 ≤ r)
  rw [hdiff]
  calc
    ‖∑ r ∈ Finset.range (N + 1) with M + 1 ≤ r, term r‖ ≤ ∑ r ∈ tail, ‖term r‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ tail, K * (max 1 height) ^ (N + 1) * |v| ^ (M + 1 - a) :=
      Finset.sum_le_sum fun r hr => hterm r hr
    _ ≤ ∑ r ∈ Finset.range (N + 1),
        K * (max 1 height) ^ (N + 1) * |v| ^ (M + 1 - a) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (by intro r hr hnot; positivity)
    _ = _ := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- One positive factor lowers the Taylor order on the entire old domain
when its imaginary heights have the fixed bound `height`.
Source: 04-calculus.tex:46–57,141–158,751–786. -/
def fullRoomTaylorFactor (N : ℕ) (height : ℝ) : ℝ :=
  ((N + 2 : ℕ) : ℝ) * (max 1 height) ^ (N + 1)

/-- The common enlargement also retains every old numerical bound.
Source: 04-calculus.tex:46–57. -/
theorem fullRoomTaylorFactor_one_le (N : ℕ) (height : ℝ) :
    1 ≤ fullRoomTaylorFactor N height := by
  have hN : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 2 by omega)
  have hP : (1 : ℝ) ≤ (max 1 height) ^ (N + 1) := one_le_pow₀ (le_max_left _ _)
  unfold fullRoomTaylorFactor
  simpa only [one_mul] using mul_le_mul hN hP zero_le_one (by positivity)

/-- Lower a background's finite Taylor order on its bounded-height part,
keeping its value, reference and start. The original reference-jet bound
and the bounded-height power estimate control the discarded Taylor tail.
No angular room is removed when it already lies within this height bound.
Source: 04-calculus.tex:46–57,141–158,751–786. -/
def fullRoomBackgroundLower {N M : ℕ} (hMN : M ≤ N) (B : ControlledBackground N)
    (height : ℝ) : ControlledBackground M where
  domain := {z ∈ B.domain | |z.im| < height}
  domain_open := B.domain_open.inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  reference := B.reference
  value := B.value
  smooth := (B.smooth.of_le (by exact_mod_cast (show M + 1 ≤ N + 1 by omega))).mono
    (fun _ hz => hz.1)
  reference_smooth := B.reference_smooth.of_le (by exact_mod_cast (show M + 1 ≤ N + 1 by omega))
  constant := fullRoomTaylorFactor N height * B.constant
  constant_positive := mul_pos (lt_of_lt_of_le zero_lt_one (fullRoomTaylorFactor_one_le _ _))
    B.constant_positive
  comparison := by
    intro a ha u v hz
    have hv : |v| ≤ height := by simpa using hz.2.le
    have htail := boundedHeight_taylor_tail N M a hMN ha B.reference u v height B.constant
      B.constant_positive hv (fun r hr => B.real_jet_bound r hr u ⟨v, hz.1⟩)
    have hpow := boundedHeight_pow N (N + 1 - a) (M + 1 - a) (by omega) (by omega) v height hv
    have hold := (B.comparison a (ha.trans hMN) u v hz.1).trans
      (mul_le_mul_of_nonneg_left hpow B.constant_positive.le)
    calc
      ‖realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v -
          realJet a (realTaylor M B.reference u) v‖ =
          ‖(realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v -
            realJet a (realTaylor N B.reference u) v) +
          (realJet a (realTaylor N B.reference u) v - realJet a (realTaylor M B.reference u) v)‖ := by
            congr 1; ring
      _ ≤
          ‖realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v -
            realJet a (realTaylor N B.reference u) v‖ +
          ‖realJet a (realTaylor N B.reference u) v - realJet a (realTaylor M B.reference u) v‖ :=
        norm_add_le _ _
      _ ≤ B.constant * ((max 1 height) ^ (N + 1) * |v| ^ (M + 1 - a)) +
          ((N + 1 : ℕ) : ℝ) * B.constant * (max 1 height) ^ (N + 1) * |v| ^ (M + 1 - a) :=
        add_le_add hold htail
      _ = fullRoomTaylorFactor N height * B.constant * |v| ^ (M + 1 - a) := by
        simp only [fullRoomTaylorFactor, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
  real_jet_bound := by
    intro a ha u hu
    exact (B.real_jet_bound a (by omega) u (by
      obtain ⟨v, hv⟩ := hu
      exact ⟨v, hv.1⟩)).trans
      (le_mul_of_one_le_left B.constant_positive.le (fullRoomTaylorFactor_one_le _ _))

end Hilbert16.InversePackets.DatumEstimates
