import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.GraphVerticalJetEstimate
import Hilbert16.ImplicitRoots.FaaDiBruno
import Hilbert16.ImplicitSymbols.Jets
/-! # Vertical derivatives with separate payments for the free inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.ImplicitSymbols Hilbert16.ImplicitRoots

private theorem weighted_basis_derivative {d r : ℕ} (f : ComplexSpace d → ℂ)
    {V : Set (ComplexSpace d)} (openV : IsOpen V) (smooth : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    {x : ComplexSpace d} (hx : x ∈ V) (v : Fin r → ComplexSpace d) (K : Fin d → ℝ)
    (K0 : ∀ j, 0 ≤ K j) (size : ∀ i j, ‖v i j‖ ≤ K j) {M : ℝ}
    (paid : ∀ dirs : Fin r → ComplexDerivativeSlot d,
      (∏ i, K (dirs i).1) * ‖complexIndependentJet (List.ofFn dirs) f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ r f x v‖ ≤ ((Fintype.card (ComplexDerivativeSlot d) : ℝ) ^ r) * M := by
  classical
  let coeff (i : Fin r) (s : ComplexDerivativeSlot d) := if s.2 then (v i s.1).im else (v i s.1).re
  have expansion (i : Fin r) : v i = ∑ s : ComplexDerivativeSlot d, coeff i s • jetDir s := by
    funext j
    rw [Fintype.sum_prod_type]
    simp only [coeff, jetDir, Finset.sum_apply, Fintype.sum_bool, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, Bool.false_eq_true, if_false, if_true, Complex.real_smul]
    rw [Finset.sum_eq_single j]
    · simpa [Complex.re_add_im, add_comm]
    · intro l _ different
      simp [Ne.symm different]
    · simp
  let C := iteratedFDeriv ℝ r f x
  have expand : C v = ∑ dirs : Fin r → ComplexDerivativeSlot d,
      (∏ i, coeff i (dirs i)) • C (fun i => jetDir (dirs i)) := by
    have eq := funext expansion
    conv_lhs => rw [eq]
    rw [C.map_sum]
    exact Finset.sum_congr rfl fun dirs _ => C.map_smul_univ _ _
  have oneTerm (dirs : Fin r → ComplexDerivativeSlot d) :
      ‖(∏ i, coeff i (dirs i)) • C (fun i => jetDir (dirs i))‖ ≤ M := by
    rw [norm_smul, norm_prod, iteratedFDeriv_basis_apply_eq_jet f r dirs smooth openV _ hx]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (paid dirs)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [Real.norm_eq_abs]
    rcases dirs i with ⟨j, imaginary⟩
    cases imaginary
    · exact (Complex.abs_re_le_norm (v i j)).trans (size i j)
    · exact (Complex.abs_im_le_norm (v i j)).trans (size i j)
  change ‖C v‖ ≤ _
  rw [expand]
  calc
    _ ≤ ∑ dirs : Fin r → ComplexDerivativeSlot d, ‖(∏ i, coeff i (dirs i)) • C (fun i => jetDir (dirs i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _dirs : Fin r → ComplexDerivativeSlot d, M := Finset.sum_le_sum fun dirs _ => oneTerm dirs
    _ = _ := by simp [Fintype.card_pi_const, Nat.cast_pow, nsmul_eq_mul]

/-- The vertical composition pays a separate input factor for each
actual free direction. A bound on the weighted independent words
therefore controls every Faà di Bruno term even when the sizes of
the different path coordinates are unrelated.
Source: 04-calculus.tex:101–109,407–452,588–605,856–887,943–972. -/
theorem graphVerticalJetNorm_le_weighted {d a : ℕ} {f : ComplexSpace d → ℂ}
    {input : ℝ → ComplexSpace d} {U : Set ℝ} {V : Set (ComplexSpace d)}
    (openU : IsOpen U) (openV : IsOpen V) (map : MapsTo input U V)
    (outer : ContDiffOn ℝ (⊤ : ℕ∞) f V) (inner : ContDiffOn ℝ (⊤ : ℕ∞) input U) {t : ℝ} (ht : t ∈ U)
    (K : Fin d → ℝ) (K0 : ∀ j, 0 ≤ K j) {M : ℝ} (M0 : 0 ≤ M)
    (words : ∀ r ≤ a, ∀ dirs : Fin r → ComplexDerivativeSlot d,
      (∏ i, K (dirs i).1) * ‖complexIndependentJet (List.ofFn dirs) f (input t)‖ ≤ M)
    (curve : ∀ r, 1 ≤ r → r ≤ a → ∀ j, ‖residualCurveJet r input t j‖ ≤ K j) :
    ‖realJet a (f ∘ input) t‖ ≤ (Fintype.card (OrderedFinpartition a) : ℝ) *
      ((max 1 (Fintype.card (ComplexDerivativeSlot d)) : ℝ) ^ a * M) := by
  have expand := iteratedFDeriv_comp_eq_sum openU openV (outer.of_le (by simp))
    (inner.of_le (by simp)) map ht (k := a) (le_rfl : a ≤ a)
  simp only [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv]
  rw [expand]
  let term (p : OrderedFinpartition a) := iteratedFDeriv ℝ p.length f (input t)
    (fun i => iteratedFDeriv ℝ (p.partSize i) input t (fun _ => 1))
  let count : ℝ := Fintype.card (ComplexDerivativeSlot d)
  let bound := (max 1 count) ^ a * M
  change ‖∑ p : OrderedFinpartition a, term p‖ ≤ (Fintype.card (OrderedFinpartition a) : ℝ) * bound
  calc
    _ ≤ ∑ p : OrderedFinpartition a, ‖term p‖ := norm_sum_le _ _
    _ ≤ ∑ _p : OrderedFinpartition a, bound := by
      apply Finset.sum_le_sum
      intro p _
      have each (i : Fin p.length) (j : Fin d) :
          ‖iteratedFDeriv ℝ (p.partSize i) input t (fun _ => 1) j‖ ≤ K j := by
        simpa only [residualCurveJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv] using
          curve (p.partSize i) (p.partSize_pos i) (p.partSize_le i) j
      refine (weighted_basis_derivative f openV outer (map ht) _ K K0 each (words p.length p.length_le)).trans ?_
      have power : count ^ p.length ≤ (max 1 count) ^ a :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) p.length_le)
      exact mul_le_mul_of_nonneg_right power M0
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

#print axioms graphVerticalJetNorm_le_weighted

end Hilbert16.CleanRoom
