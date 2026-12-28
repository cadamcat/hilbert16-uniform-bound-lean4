import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
/-!
# Derivative bounds for inverse maps

If `g` is an inverse of `f` with `Dg = (Df ∘ g)⁻¹`, and `L⁻¹ Df` stays in the
closed ball of radius `1/2` about the identity, then every derivative of `g`
through a fixed order has a bound by a power of `‖L⁻¹‖ · max_j ‖D^j f‖`, with a
constant depending only on the space and the order. The constant comes from
compactness: the inversion map has bounded derivatives on the closed
`1/2`-ball about the identity.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric ContinuousLinearMap
open scoped Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isInvertible_of_norm_sub_one_lt [CompleteSpace E] {M : E →L[ℝ] E}
    (h : ‖M - 1‖ < 1) : M.IsInvertible := by
  have h' : ‖1 - M‖ < 1 := by rwa [norm_sub_rev]
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (1 - M) h'), ?_⟩
  ext x
  simp [Units.val_oneSub]

theorem isInvertible_of_mem_ball_one [CompleteSpace E] {M : E →L[ℝ] E}
    (h : M ∈ ball (1 : E →L[ℝ] E) 1) : M.IsInvertible :=
  isInvertible_of_norm_sub_one_lt (by rwa [mem_ball, dist_eq_norm] at h)

theorem contDiffOn_inverse_ball [CompleteSpace E] (N : WithTop ℕ∞) :
    ContDiffOn ℝ N (inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (ball (1 : E →L[ℝ] E) 1) := by
  intro M hM
  obtain ⟨e, rfl⟩ := isInvertible_of_mem_ball_one hM
  exact (contDiffAt_map_inverse e).contDiffWithinAt

/-- Uniform bounds for the derivatives of inversion near the identity. -/
theorem inverse_derivative_bounds [FiniteDimensional ℝ E] (K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, i ≤ K → ∀ M ∈ closedBall (1 : E →L[ℝ] E) (1 / 2),
      ‖iteratedFDerivWithin ℝ i inverse (ball (1 : E →L[ℝ] E) 1) M‖ ≤ C := by
  have hsub : closedBall (1 : E →L[ℝ] E) (1 / 2) ⊆ ball (1 : E →L[ℝ] E) 1 :=
    closedBall_subset_ball (by norm_num)
  have hbound : ∀ i : ℕ, ∃ C : ℝ, ∀ M ∈ closedBall (1 : E →L[ℝ] E) (1 / 2),
      ‖iteratedFDerivWithin ℝ i inverse (ball (1 : E →L[ℝ] E) 1) M‖ ≤ C := by
    intro i
    have hcont : ContinuousOn (iteratedFDerivWithin ℝ i
        (inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (ball (1 : E →L[ℝ] E) 1))
        (ball (1 : E →L[ℝ] E) 1) :=
      (contDiffOn_inverse_ball (E := E) (i : WithTop ℕ∞)).continuousOn_iteratedFDerivWithin
        le_rfl isOpen_ball.uniqueDiffOn
    exact (isCompact_closedBall (1 : E →L[ℝ] E) (1 / 2)).exists_bound_of_continuousOn
      (hcont.mono hsub)
  choose C hC using hbound
  refine ⟨1 + ∑ i ∈ Finset.range (K + 1), |C i|, ?_, ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (K + 1), |C i| :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  · intro i hi M hM
    have h1 : |C i| ≤ ∑ j ∈ Finset.range (K + 1), |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    linarith [hC i M hM, le_abs_self (C i)]

/-- The recursively defined constants in the inverse derivative bounds. -/
def inverseKappa (C : ℝ) : ℕ → ℝ
  | 0 => C
  | j + 1 => max (inverseKappa C j) (j ! * C * (j ! * inverseKappa C j) ^ j)

theorem one_le_inverseKappa {C : ℝ} (hC : 1 ≤ C) : ∀ j, 1 ≤ inverseKappa C j
  | 0 => hC
  | j + 1 => le_trans (one_le_inverseKappa hC j) (le_max_left _ _)

theorem inverseKappa_mono {C : ℝ} (j : ℕ) : inverseKappa C j ≤ inverseKappa C (j + 1) :=
  le_max_left _ _

/-- Derivative bounds for an inverse map, by induction on the order using the
composition bound. -/
theorem inverse_iteratedFDeriv_bound [CompleteSpace E] {K : ℕ} (hK : 1 ≤ K) {CΨ : ℝ}
    (hCΨ : 1 ≤ CΨ)
    (hΨ : ∀ i, i ≤ K → ∀ M ∈ closedBall (1 : E →L[ℝ] E) (1 / 2),
      ‖iteratedFDerivWithin ℝ i inverse (ball (1 : E →L[ℝ] E) 1) M‖ ≤ CΨ)
    {f g : E → E} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ K f U) (hg : ContDiffOn ℝ K g V) (hgV : MapsTo g V U)
    (L : E ≃L[ℝ] E) {l Λ : ℝ} (hl : 1 ≤ l) (hΛ : 1 ≤ Λ)
    (hL : ‖(L.symm : E →L[ℝ] E)‖ ≤ l)
    (hfb : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ Λ)
    (hnear : ∀ x ∈ U,
      (L.symm : E →L[ℝ] E) ∘L fderiv ℝ f x ∈ closedBall (1 : E →L[ℝ] E) (1 / 2))
    (hdg : ∀ y ∈ V, fderiv ℝ g y = inverse (fderiv ℝ f (g y))) :
    ∀ m, m ≤ K → ∀ i, 1 ≤ i → i ≤ m → ∀ y ∈ V,
      ‖iteratedFDeriv ℝ i g y‖ ≤ (inverseKappa CΨ m * (l * Λ) ^ m) ^ i := by
  set Q := l * Λ with hQdef
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hl hΛ
  have hl0 : 0 ≤ l := by linarith
  set R : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (compL ℝ E E E).flip (L.symm : E →L[ℝ] E)
  have hR : ∀ B, R B = B ∘L (L.symm : E →L[ℝ] E) := fun B => rfl
  have hRn : ‖R‖ ≤ l := by
    refine opNorm_le_bound _ hl0 fun B => ?_
    rw [hR]
    calc ‖B ∘L (L.symm : E →L[ℝ] E)‖ ≤ ‖B‖ * ‖(L.symm : E →L[ℝ] E)‖ := opNorm_comp_le _ _
      _ ≤ l * ‖B‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  set A : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := compL ℝ E E E (L.symm : E →L[ℝ] E)
  have hA : ∀ M, A M = (L.symm : E →L[ℝ] E) ∘L M := fun M => rfl
  have hAn : ‖A‖ ≤ l := by
    refine opNorm_le_bound _ hl0 fun M => ?_
    rw [hA]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  set N : WithTop ℕ∞ := ((K - 1 : ℕ) : WithTop ℕ∞) with hN
  have hfd : ContDiffOn ℝ N (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by rw [hN]; norm_cast; omega)
  have hgK : ContDiffOn ℝ N g V := hg.of_le (by rw [hN]; norm_cast; omega)
  have hfg : ContDiffOn ℝ N (fderiv ℝ f ∘ g) V := hfd.comp hgK hgV
  set h : E → (E →L[ℝ] E) := fun y => A (fderiv ℝ f (g y)) with hhdef
  have hh : ContDiffOn ℝ N h V := A.contDiff.comp_contDiffOn hfg
  have hhV : MapsTo h V (ball (1 : E →L[ℝ] E) 1) := fun y hy =>
    closedBall_subset_ball (by norm_num) (hnear _ (hgV hy))
  have hΨh : ContDiffOn ℝ N (fun y => inverse (h y)) V :=
    (contDiffOn_inverse_ball N).comp hh hhV
  have heq : EqOn (fderiv ℝ g) (R ∘ fun y => inverse (h y)) V := by
    intro y hy
    rw [hdg y hy]
    show (fderiv ℝ f (g y)).inverse = (A (fderiv ℝ f (g y))).inverse ∘L (L.symm : E →L[ℝ] E)
    rw [hA]
    have hsplit : fderiv ℝ f (g y) =
        (L : E →L[ℝ] E) ∘L ((L.symm : E →L[ℝ] E) ∘L fderiv ℝ f (g y)) := by
      ext v; simp
    conv_lhs => rw [hsplit]
    rw [inverse_equiv_comp]
  intro m
  induction m with
  | zero => intro _ i hi hi'; omega
  | succ j ih =>
    intro hj i hi hij y hy
    have ih' := ih (by omega)
    set a := inverseKappa CΨ j * Q ^ j with hadef
    have hk1 := one_le_inverseKappa hCΨ j
    have hk1' := one_le_inverseKappa hCΨ (j + 1)
    have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ hQ)
    have hmono : a ≤ inverseKappa CΨ (j + 1) * Q ^ (j + 1) :=
      mul_le_mul (inverseKappa_mono j) (pow_le_pow_right₀ hQ (by omega)) (by positivity)
        (by linarith)
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · calc ‖iteratedFDeriv ℝ i g y‖ ≤ a ^ i := ih' i hi (by omega) y hy
        _ ≤ _ := pow_le_pow_left₀ (by linarith) hmono i
    · have hi_eq : i = j + 1 := by omega
      subst hi_eq
      have hD : ∀ l', 1 ≤ l' → l' ≤ j → ‖iteratedFDerivWithin ℝ l' g V y‖ ≤ a ^ l' :=
        fun l' h1 h2 => by
          rw [iteratedFDerivWithin_of_isOpen l' hV hy]; exact ih' l' h1 h2 y hy
      have hCf : ∀ l', l' ≤ j →
          ‖iteratedFDerivWithin ℝ l' (fderiv ℝ f) U (g y)‖ ≤ Λ := fun l' hl' => by
        rw [iteratedFDerivWithin_of_isOpen l' hU (hgV hy), norm_iteratedFDeriv_fderiv]
        exact hfb (l' + 1) (by omega) (by omega) _ (hgV hy)
      set B := (j ! : ℝ) * Q * a with hBdef
      have hfact1 : (1 : ℝ) ≤ j ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
      have hBh : ∀ l', 1 ≤ l' → l' ≤ j →
          ‖iteratedFDerivWithin ℝ l' h V y‖ ≤ B ^ l' := by
        intro l' h1 h2
        have hln : (l' : WithTop ℕ∞) ≤ N := by rw [hN]; norm_cast; omega
        have hcomp := norm_iteratedFDerivWithin_comp_le hfd hgK hln hU.uniqueDiffOn
          hV.uniqueDiffOn hgV hy (fun i hi => hCf i (by omega))
          (fun i hi1 hi2 => hD i hi1 (by omega))
        have hAc := A.norm_iteratedFDerivWithin_comp_left (hfg y hy) hV.uniqueDiffOn hy hln
        have hfl : ((l' ! : ℕ) : ℝ) ≤ (j ! : ℝ) ^ l' := by
          calc ((l' ! : ℕ) : ℝ) ≤ (j ! : ℝ) := by exact_mod_cast Nat.factorial_le h2
            _ ≤ (j ! : ℝ) ^ l' := le_self_pow₀ hfact1 (by omega)
        have hQl : Q ≤ Q ^ l' := le_self_pow₀ hQ (by omega)
        calc ‖iteratedFDerivWithin ℝ l' h V y‖
            = ‖iteratedFDerivWithin ℝ l' (A ∘ (fderiv ℝ f ∘ g)) V y‖ := rfl
          _ ≤ ‖A‖ * ‖iteratedFDerivWithin ℝ l' (fderiv ℝ f ∘ g) V y‖ := hAc
          _ ≤ l * ((l' ! : ℝ) * Λ * a ^ l') :=
              mul_le_mul hAn hcomp (norm_nonneg _) hl0
          _ = (l' ! : ℝ) * Q * a ^ l' := by rw [hQdef]; ring
          _ ≤ (j ! : ℝ) ^ l' * Q ^ l' * a ^ l' := by
              gcongr
          _ = B ^ l' := by rw [hBdef]; ring
      have hjN : (j : WithTop ℕ∞) ≤ N := by rw [hN]; norm_cast; omega
      have hΨb := norm_iteratedFDerivWithin_comp_le (contDiffOn_inverse_ball N) hh hjN
        isOpen_ball.uniqueDiffOn hV.uniqueDiffOn hhV hy
        (fun i hi => hΨ i (by omega) _ (hnear _ (hgV hy))) hBh
      have hX : (j ! : ℝ) * CΨ * ((j ! : ℝ) * inverseKappa CΨ j) ^ j ≤
          inverseKappa CΨ (j + 1) := le_max_right _ _
      have hX0 : 0 ≤ (j ! : ℝ) * CΨ * ((j ! : ℝ) * inverseKappa CΨ j) ^ j := by positivity
      calc ‖iteratedFDeriv ℝ (j + 1) g y‖ = ‖iteratedFDeriv ℝ j (fderiv ℝ g) y‖ :=
            norm_iteratedFDeriv_fderiv.symm
        _ = ‖iteratedFDerivWithin ℝ j (fderiv ℝ g) V y‖ := by
            rw [iteratedFDerivWithin_of_isOpen j hV hy]
        _ = ‖iteratedFDerivWithin ℝ j (R ∘ fun y => inverse (h y)) V y‖ := by
            rw [iteratedFDerivWithin_congr heq hy]
        _ ≤ ‖R‖ * ‖iteratedFDerivWithin ℝ j (fun y => inverse (h y)) V y‖ :=
            R.norm_iteratedFDerivWithin_comp_left (hΨh y hy) hV.uniqueDiffOn hy hjN
        _ ≤ l * ((j ! : ℝ) * CΨ * B ^ j) := mul_le_mul hRn hΨb (norm_nonneg _) hl0
        _ = ((j ! : ℝ) * CΨ * ((j ! : ℝ) * inverseKappa CΨ j) ^ j) *
              (l * (Q ^ j * Q ^ (j * j))) := by
            rw [hBdef, hadef, pow_mul]; ring
        _ ≤ inverseKappa CΨ (j + 1) * (Q * (Q ^ j * Q ^ (j * j))) := by
            have hlQ : l ≤ Q := by rw [hQdef]; exact le_mul_of_one_le_right hl0 hΛ
            exact mul_le_mul hX (mul_le_mul_of_nonneg_right hlQ (by positivity))
              (by positivity) (by linarith)
        _ = inverseKappa CΨ (j + 1) * Q ^ (j * j + j + 1) := by ring
        _ ≤ inverseKappa CΨ (j + 1) ^ (j + 1) * Q ^ ((j + 1) * (j + 1)) :=
            mul_le_mul (le_self_pow₀ hk1' (by omega)) (pow_le_pow_right₀ hQ (by nlinarith))
              (by positivity) (by positivity)
        _ = (inverseKappa CΨ (j + 1) * Q ^ (j + 1)) ^ (j + 1) := by ring

end Hilbert16.EliminationNumerics
