import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Scaling the layer variables in a fiber composition
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A monomial under the diagonal substitution `X i ↦ w i * X i`. -/
private theorem layerScale_aeval_monomial {k : ℕ} (w : Fin k → ℂ) (u : Fin k →₀ ℕ) (c : ℂ) :
    MvPolynomial.aeval (fun i => MvPolynomial.C (w i) * MvPolynomial.X i)
        (MvPolynomial.monomial u c) =
      MvPolynomial.monomial u (c * ∏ i, w i ^ u i) := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  simp [Finsupp.prod_fintype, mul_pow, map_prod, Finset.prod_mul_distrib, mul_comm, mul_left_comm]

/-- Coefficients of a diagonally rescaled polynomial are rescaled by the monomial weight. -/
private theorem layerScale_coeff_aeval {k : ℕ} (w : Fin k → ℂ) (f : Fin k → MvPolynomial (Fin k) ℂ)
    (hf : ∀ i, f i = MvPolynomial.C (w i) * MvPolynomial.X i) (R : MvPolynomial (Fin k) ℂ)
    (α : Fin k →₀ ℕ) :
    (MvPolynomial.aeval f R).coeff α = (∏ i, w i ^ α i) * R.coeff α := by
  have hf' : f = fun i => MvPolynomial.C (w i) * MvPolynomial.X i := funext hf
  subst hf'
  induction R using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [layerScale_aeval_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      ring
    · ring
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

/-- The finite Taylor-type polynomial of a diagonally rescaled family is the rescaled polynomial. -/
private theorem layerScale_aeval_finite {k : ℕ} (w : Fin k → ℂ)
    (f : Fin k → MvPolynomial (Fin k) ℂ) (hf : ∀ i, f i = MvPolynomial.C (w i) * MvPolynomial.X i)
    (N : ℕ) (c : (Fin k → ℕ) → ℂ) :
    MvPolynomial.aeval f (finiteFastPolynomial N c) =
      finiteFastPolynomial N (fun ν => (∏ i, w i ^ ν i) * c ν) := by
  have hf' : f = fun i => MvPolynomial.C (w i) * MvPolynomial.X i := funext hf
  subst hf'
  unfold finiteFastPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [layerScale_aeval_monomial]
  congr 1
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  ring

/-- Weight of a multi-index on `Fin (n + 1)` splits into the weight of its first `n` entries. -/
private theorem layerScale_prod_weight {n : ℕ} (d : Fin n → ℂ) (w : Fin (n + 1) → ℂ)
    (hw₁ : ∀ i : Fin n, w (Fin.castAdd 1 i) = d i) (hw₂ : w (Fin.last n) = 1)
    (ν : Fin (n + 1) → ℕ) :
    (∏ i, w i ^ ν i) = fastMonomial d (fun i => ν (Fin.castAdd 1 i)) := by
  rw [Fin.prod_univ_castSucc, hw₂, one_pow, mul_one]
  unfold fastMonomial
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hw₁ i]
  rfl

/-- Derivatives of a constant multiple: `iteratedDeriv` commutes with multiplication by a constant. -/
private theorem layerScale_iteratedDeriv (a : ℂ) (j : ℕ) (G : ℂ → ℂ) (x : ℂ) :
    iteratedDeriv j (fun z => a * G z) x = a * iteratedDeriv j G x := by
  induction j generalizing G with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_const_mul_field']
    exact ih (deriv G)

/-- Substitution commutes with a diagonal rescaling when the substituted variables are matched. -/
private theorem layerScale_subst {k : ℕ} (f g g' : Fin k → MvPolynomial (Fin k) ℂ)
    (h : ∀ i, MvPolynomial.eval₂ MvPolynomial.C g' (f i) = MvPolynomial.aeval f (g i))
    (T : MvPolynomial (Fin k) ℂ) :
    MvPolynomial.eval₂ MvPolynomial.C g' (MvPolynomial.aeval f T) =
      MvPolynomial.aeval f (MvPolynomial.eval₂ MvPolynomial.C g T) := by
  induction T using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.eval₂_mul, hp, h i]

/-- A weight vector on `Fin (n + 1)` that agrees with `d` on the first `n` coordinates and is `1` on the last. -/
private theorem layerScale_exists_weight {n : ℕ} (d : Fin n → ℂ) :
    ∃ w : Fin (n + 1) → ℂ, (∀ i : Fin n, w (Fin.castAdd 1 i) = d i) ∧ w (Fin.last n) = 1 :=
  ⟨fun i => if h : i.val < n then d ⟨i.val, h⟩ else 1, fun _ => by simp, by simp⟩

/-- The diagonal substitution `X i ↦ w i * X i`. -/
private theorem layerScale_exists_sub {n : ℕ} (w : Fin (n + 1) → ℂ) :
    ∃ f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ,
      ∀ i, f i = MvPolynomial.C (w i) * MvPolynomial.X i :=
  ⟨fun i => MvPolynomial.C (w i) * MvPolynomial.X i, fun _ => rfl⟩

/-- The fiber-variable substitution of the fiber composition, rescaled by `f`. -/
private theorem layerScale_compose {n : ℕ} (w : Fin (n + 1) → ℂ)
    (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (hf : ∀ i, f i = MvPolynomial.C (w i) * MvPolynomial.X i)
    (hw₂ : w (Fin.last n) = 1) (P T : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then
          MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else MvPolynomial.aeval f P)
        (MvPolynomial.aeval f T) =
      MvPolynomial.aeval f (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then
          MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else P) T) := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  refine layerScale_subst f _ _ ?_ T
  intro i
  rw [hf i]
  by_cases h : i.val < n
  · simp [h, hf]
  · have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    subst hi
    simp [hw₂]

/- Proof sketch (formal). As for `mixedFiberComposition_fiber_scale` (`FiberScale.lean`), with the algebra map
`σ := MvPolynomial.aeval (fun i => if h : i.val < n then C (d ⟨i, h⟩) * X i else X i)` on `MvPolynomial (Fin (n + 1)) ℂ`,
`n := S.left.count + S.right.count`, `N := m + additiveFastDegree μ`. (i) `coeff s (σ R) = (∏_{i < n} d i ^ s i) * coeff s R`.
(ii) `mixedFiberPolynomial S (fun ν => fastMonomial d ν * φ ν) (fun k ν => fastMonomial d ν * t k ν) N = σ (mixedFiberPolynomial S φ t N)`
(sum of monomials; the scaling factor of a monomial is `fastMonomial d` of its first `n` exponents). (iii) `iteratedDeriv j
(fun v => a * F ν v) 0 = a * iteratedDeriv j (F ν) 0`, so the state Taylor polynomial of the scaled family is `σ` of the old one.
(iv) `σ (eval₂Hom C g T) = eval₂Hom C g' (σ T)`, `g'` substituting `σ P` for the last variable (both sides are algebra maps; compare
on variables). Combine with (i) at `s = Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ => m))`, whose first `n` entries are `μ`. -/
/-- Scaling every layer coefficient by the monomial of a fixed vector `d` scales the fiber composition by the same monomial. -/
theorem mixedFiberComposition_layer_scale (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) (d : Fin (S.left.count + S.right.count) → ℂ) (m : ℕ) (μ : MixedFastIndex S) :
    mixedFiberComposition S (fun ν v => fastMonomial d ν * F ν v) (fun ν => fastMonomial d ν * φ ν)
        (fun k ν => fastMonomial d ν * t k ν) m μ =
      fastMonomial d μ * mixedFiberComposition S F φ t m μ := by
  -- A weight vector on the fast variables and the fiber variable, with `w = d` on the fast part.
  obtain ⟨w, hw₁, hw₂⟩ := layerScale_exists_weight d
  obtain ⟨f, hf⟩ := layerScale_exists_sub w
  have hT : ∀ N, mixedStateTaylorPolynomial S (fun ν z => fastMonomial d ν * F ν z) N =
      MvPolynomial.aeval f (mixedStateTaylorPolynomial S F N) := by
    intro N
    unfold mixedStateTaylorPolynomial
    rw [layerScale_aeval_finite w f hf]
    congr 1
    funext ν
    dsimp only
    rw [layerScale_prod_weight d w hw₁ hw₂ ν, layerScale_iteratedDeriv, mul_div_assoc]
  have hP : ∀ N, mixedFiberPolynomial S (fun ν => fastMonomial d ν * φ ν)
      (fun k ν => fastMonomial d ν * t k ν) N =
      MvPolynomial.aeval f (mixedFiberPolynomial S φ t N) := by
    intro N
    unfold mixedFiberPolynomial
    rw [layerScale_aeval_finite w f hf]
    congr 1
    funext ν
    dsimp only
    rw [layerScale_prod_weight d w hw₁ hw₂ ν]
    split_ifs <;> rfl
  have hα : (∏ i, w i ^ (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m))) i) =
      fastMonomial d μ := by
    rw [layerScale_prod_weight d w hw₁ hw₂]
    congr 1
    funext i
    simp
  unfold mixedFiberComposition
  dsimp only
  rw [hT, hP, layerScale_compose w f hf hw₂, layerScale_coeff_aeval w f hf, hα]

end Hilbert16.MixedLayers
