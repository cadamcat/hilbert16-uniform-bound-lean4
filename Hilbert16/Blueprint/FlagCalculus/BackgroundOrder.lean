import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackgroundOrderGoal
import Hilbert16.Blueprint.Pending.BackgroundOrderProjection
import Hilbert16.FlagPaths.TaylorPoly
/-! # Restriction of finite background Taylor controls to lower orders -/

noncomputable section

namespace Hilbert16.Blueprint

private theorem norm_realTaylor_jet_tail_le (N M a : ℕ) (hMN : M ≤ N)
    (ha : a ≤ M) (reference : ℝ → ℂ) (u v K : ℝ) (hK : 0 < K)
    (hv : |v| < 1)
    (hjet : ∀ h, h ≤ N + 1 → ‖realJet h reference u‖ ≤ K) :
    ‖realJet a (realTaylor N reference u) v -
      realJet a (realTaylor M reference u) v‖ ≤
        ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K *
          |v| ^ (M + 1 - a) := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I ^ h / (h.factorial : ℂ) * realJet h reference u) *
      ((h.descFactorial a * v ^ (h - a) : ℝ) : ℂ)
  have hdiff :
      realJet a (realTaylor N reference u) v -
        realJet a (realTaylor M reference u) v =
          ∑ h ∈ Finset.range (N + 1) with M + 1 ≤ h, term h := by
    rw [Hilbert16.FlagPaths.realJet_realTaylor, Hilbert16.FlagPaths.realJet_realTaylor]
    rw [Finset.sum_range_sub_sum_range (show M + 1 ≤ N + 1 by omega)]
  have hterm : ∀ h,
      h ∈ (Finset.range (N + 1)).filter (fun h => M + 1 ≤ h) →
      ‖term h‖ ≤ K * |v| ^ (M + 1 - a) := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hhN, hhM⟩
    have hhN' : h ≤ N := by have := Finset.mem_range.mp hhN; omega
    have hha : a ≤ h := by omega
    have hdescNat : h.descFactorial a ≤ h.factorial := by
      have hfac := Nat.factorial_mul_descFactorial hha
      have hpos : 1 ≤ (h - a).factorial := by exact_mod_cast Nat.factorial_pos (h - a)
      nlinarith
    have hdesc : (h.descFactorial a : ℝ) ≤ (h.factorial : ℝ) := by
      exact_mod_cast hdescNat
    have hfac : (0 : ℝ) < (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
    have hcoeff :
        (1 / (h.factorial : ℝ)) * (h.descFactorial a : ℝ) ≤ 1 := by
      have hdiv : (h.descFactorial a : ℝ) / (h.factorial : ℝ) ≤ 1 :=
        (div_le_iff₀ hfac).2 (by simpa using hdesc)
      calc
        (1 / (h.factorial : ℝ)) * (h.descFactorial a : ℝ) =
            (h.descFactorial a : ℝ) / (h.factorial : ℝ) := by ring
        _ ≤ 1 := hdiv
    have hpow : |v| ^ (h - a) ≤ |v| ^ (M + 1 - a) :=
      pow_le_pow_of_le_one (abs_nonneg v) (le_of_lt hv) (by omega)
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
    have hjet' := hjet h (by omega)
    have hjet0 : 0 ≤ ‖realJet h reference u‖ := norm_nonneg _
    have hpow0 : 0 ≤ |v| ^ (h - a) := pow_nonneg (abs_nonneg _) _
    have hdesc0 : 0 ≤ (h.descFactorial a : ℝ) := Nat.cast_nonneg _
    calc
      1 / (h.factorial : ℝ) * ‖realJet h reference u‖ *
          (|(h.descFactorial a : ℝ)| * |v| ^ (h - a)) =
          ((1 / (h.factorial : ℝ) * (h.descFactorial a : ℝ)) *
            ‖realJet h reference u‖) * |v| ^ (h - a) := by
              rw [abs_of_nonneg hdesc0]
              ring
      _ ≤ (1 * K) * |v| ^ (h - a) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hcoeff hjet' hjet0 (by positivity)) hpow0
      _ ≤ (1 * K) * |v| ^ (M + 1 - a) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = K * |v| ^ (M + 1 - a) := by ring
  have hsmall : K * |v| ^ (M + 1 - a) ≤
      ((N + 1).factorial : ℝ) * K * |v| ^ (M + 1 - a) := by
    have hfact : (1 : ℝ) ≤ ((N + 1).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc
      K * |v| ^ (M + 1 - a) = 1 * (K * |v| ^ (M + 1 - a)) := by ring
      _ ≤ ((N + 1).factorial : ℝ) * (K * |v| ^ (M + 1 - a)) :=
        mul_le_mul_of_nonneg_right hfact (by positivity)
      _ = ((N + 1).factorial : ℝ) * K * |v| ^ (M + 1 - a) := by ring
  let tail := (Finset.range (N + 1)).filter (fun h => M + 1 ≤ h)
  have htailbound : ∀ h ∈ tail,
      ‖term h‖ ≤ ((N + 1).factorial : ℝ) * K * |v| ^ (M + 1 - a) := by
    intro h hh
    exact (hterm h (by simpa [tail] using hh)).trans hsmall
  have htail_subset : tail ⊆ Finset.range (N + 1) := by
    intro h hh
    exact (Finset.mem_filter.mp hh).1
  have hsum_nonneg : ∀ h ∈ Finset.range (N + 1),
      0 ≤ ((N + 1).factorial : ℝ) * K * |v| ^ (M + 1 - a) := by
    intro h hh
    positivity
  rw [hdiff]
  calc
    ‖∑ h ∈ Finset.range (N + 1) with M + 1 ≤ h, term h‖ ≤
        ∑ h ∈ tail, ‖term h‖ := by
          simp only [tail]
          exact norm_sum_le _ _
    _ ≤ ∑ h ∈ tail, ((N + 1).factorial : ℝ) * K *
          |v| ^ (M + 1 - a) := by
        apply Finset.sum_le_sum
        intro h hh
        exact htailbound h hh
    _ ≤ ∑ h ∈ Finset.range (N + 1), ((N + 1).factorial : ℝ) * K *
          |v| ^ (M + 1 - a) :=
        Finset.sum_le_sum_of_subset_of_nonneg htail_subset
          (by intro h hh hnot; exact hsum_nonneg h hh)
    _ = ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K *
          |v| ^ (M + 1 - a) := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem background_order_restriction_proof : BackgroundOrderRestrictionStatement := by
  intro N M hMN B start K hK hjet
  let D : Set ℂ := {z ∈ B.domain | start < z.re ∧ |z.im| < 1}
  have hDopen : IsOpen D := by
    dsimp [D]
    exact B.domain_open.inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  refine ⟨{
    domain := D
    domain_open := hDopen
    reference := B.reference
    value := B.value
    smooth := (B.smooth.of_le (by
      exact_mod_cast (show M + 1 ≤ N + 1 by omega))).mono (by
      intro z hz
      exact hz.1)
    reference_smooth := B.reference_smooth.of_le (by
      exact_mod_cast (show M + 1 ≤ N + 1 by omega))
    constant := B.constant + ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K
    constant_positive := by
      have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      have hfact : (0 : ℝ) < ((N + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (N + 1)
      have hmore : 0 < ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K :=
        mul_pos (mul_pos hN hfact) hK
      linarith [B.constant_positive]
    comparison := ?_
    real_jet_bound := backgroundOrder_projectionBound N M hMN B start K hK
  }, ?_, rfl, rfl, rfl⟩
  · intro a ha u v hz
    have hzold : (u : ℂ) + Complex.I * (v : ℂ) ∈ B.domain := hz.1
    have hstart : start < u := by have := hz.2.1; simpa using this
    have hv : |v| < 1 := by have := hz.2.2; simpa using this
    have hcompare := B.comparison a (by omega) u v hzold
    have htail := norm_realTaylor_jet_tail_le N M a hMN (by omega) B.reference u v K hK hv
      (fun h hh => hjet h hh u hstart)
    have hexp : M + 1 - a ≤ N + 1 - a := by omega
    have hpow : |v| ^ (N + 1 - a) ≤ |v| ^ (M + 1 - a) :=
      pow_le_pow_of_le_one (abs_nonneg v) (le_of_lt hv) hexp
    have hold : ‖realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v -
        realJet a (realTaylor N B.reference u) v‖ ≤ B.constant * |v| ^ (M + 1 - a) :=
      hcompare.trans (mul_le_mul_of_nonneg_left hpow B.constant_positive.le)
    calc
      ‖realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v -
          realJet a (realTaylor M B.reference u) v‖ =
          ‖(realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v -
            realJet a (realTaylor N B.reference u) v) +
            (realJet a (realTaylor N B.reference u) v -
              realJet a (realTaylor M B.reference u) v)‖ := by
              congr 1
              ring
      _ ≤ ‖realJet a (fun w => B.value ((u : ℂ) + Complex.I * w)) v -
            realJet a (realTaylor N B.reference u) v‖ +
          ‖realJet a (realTaylor N B.reference u) v -
            realJet a (realTaylor M B.reference u) v‖ := norm_add_le _ _
      _ ≤ B.constant * |v| ^ (M + 1 - a) +
          (((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K *
            |v| ^ (M + 1 - a)) := add_le_add hold htail
      _ = (B.constant + ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) * K) *
          |v| ^ (M + 1 - a) := by ring
  · ext z
    simp [D]

#print axioms Hilbert16.Blueprint.background_order_restriction_proof

end Hilbert16.Blueprint
