import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Scaling the layer variables in a state composition
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Substituting `X i ↦ C (w i) * X i` multiplies the coefficient of a monomial by `∏ i, w i ^ t i`. -/
private theorem layer_scale_monomial {m : ℕ} (w : Fin m → ℂ) (t : Fin m →₀ ℕ) (a : ℂ) :
    MvPolynomial.aeval (fun i => MvPolynomial.C (w i) * MvPolynomial.X i)
        (MvPolynomial.monomial t a) =
      MvPolynomial.monomial t ((∏ i, w i ^ t i) * a) := by
  have hprod : (∏ i, w i ^ t i) = t.prod (fun i k => w i ^ k) :=
    (Finsupp.prod_fintype t (fun i k => w i ^ k) fun i => pow_zero _).symm
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq, hprod]
  simp only [Finsupp.prod, mul_pow, ← MvPolynomial.C_pow, Finset.prod_mul_distrib, ← map_prod,
    map_mul]
  ring

/-- Coefficientwise form of `layer_scale_monomial`. -/
private theorem layer_scale_coeff {m : ℕ} (w : Fin m → ℂ) (Q : MvPolynomial (Fin m) ℂ)
    (s : Fin m →₀ ℕ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C (w i) * MvPolynomial.X i) Q).coeff s =
      (∏ i, w i ^ s i) * Q.coeff s := by
  induction Q using MvPolynomial.induction_on' with
  | monomial t a =>
    rw [layer_scale_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      rfl
    · ring
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

/-- Scaling the coefficients of a finite fast polynomial by the monomial of `w` is the same as
substituting `X i ↦ C (w i) * X i`. -/
private theorem layer_scale_finite {k : ℕ} (w : Fin k → ℂ) (N : ℕ) (c : (Fin k → ℕ) → ℂ) :
    finiteFastPolynomial N (fun ν => (∏ i, w i ^ ν i) * c ν) =
      MvPolynomial.aeval (fun i => MvPolynomial.C (w i) * MvPolynomial.X i)
        (finiteFastPolynomial N c) := by
  unfold finiteFastPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [layer_scale_monomial]
  simp

/-- The weight vector `(d 0, …, d (n-1), 1)` evaluates a multi-index on the first `n` entries. -/
private theorem layer_scale_weight {n : ℕ} (d : Fin n → ℂ) (ν : Fin (n + 1) → ℕ) :
    (∏ i, (Fin.snoc (α := fun _ => ℂ) d 1 : Fin (n + 1) → ℂ) i ^ ν i) =
      fastMonomial d (fun i => ν (Fin.castAdd 1 i)) := by
  rw [Fin.prod_univ_castSucc]
  simp [fastMonomial]
  rfl

/-- Scaling the layer coefficients of the state Taylor polynomial by the monomial of `d`
is the substitution `X i ↦ C (w i) * X i` with `w = (d, 1)`. -/
private theorem layer_scale_taylor (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ)
    (d : Fin (S.left.count + S.right.count) → ℂ) (N : ℕ) :
    mixedStateTaylorPolynomial S (fun ν z => fastMonomial d ν * F ν z) N =
      MvPolynomial.aeval
        (fun i => MvPolynomial.C (Fin.snoc (α := fun _ => ℂ) d 1 i) * MvPolynomial.X i)
        (mixedStateTaylorPolynomial S F N) := by
  unfold mixedStateTaylorPolynomial
  dsimp only
  rw [← layer_scale_finite]
  congr 1
  funext ν
  rw [iteratedDeriv_const_mul_field]
  simp only [layer_scale_weight]
  ring

/-- Substitution intertwines the state scaling with the scaling of the last-variable replacement. -/
private theorem layer_scale_subst {n : ℕ} (d : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ)
    (T : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.aeval
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else
          MvPolynomial.aeval (fun j : Fin n => MvPolynomial.C (d j) * MvPolynomial.X j) P)
        (MvPolynomial.aeval
          (fun i : Fin (n + 1) => MvPolynomial.C (Fin.snoc (α := fun _ => ℂ) d 1 i) *
            MvPolynomial.X i) T) =
      MvPolynomial.aeval (fun j : Fin n => MvPolynomial.C (d j) * MvPolynomial.X j)
        (MvPolynomial.aeval
          (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P) T) := by
  have key : (MvPolynomial.aeval
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else
          MvPolynomial.aeval (fun j : Fin n => MvPolynomial.C (d j) * MvPolynomial.X j) P)).comp
        (MvPolynomial.aeval
          (fun i : Fin (n + 1) => MvPolynomial.C (Fin.snoc (α := fun _ => ℂ) d 1 i) *
            MvPolynomial.X i)) =
      (MvPolynomial.aeval (fun j : Fin n => MvPolynomial.C (d j) * MvPolynomial.X j)).comp
        (MvPolynomial.aeval
          (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)) := by
    apply MvPolynomial.algHom_ext
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  exact DFunLike.congr_fun key T

/- Proof sketch (formal). Put `n := S.left.count + S.right.count`, `N := additiveFastDegree μ`, and on
`MvPolynomial (Fin (n + 1)) ℂ` the algebra map `σ := MvPolynomial.aeval (fun i => if h : i.val < n then C (d ⟨i, h⟩) * X i else X i)`,
on `MvPolynomial (Fin n) ℂ` the map `σ₀ := MvPolynomial.aeval (fun i => C (d i) * X i)`. (i) `coeff s (σ₀ R) = (∏ i, d i ^ s i) * coeff s R`
(monomials: `aeval_monomial`, then `MvPolynomial.induction_on` or linearity over `R.support`), and the same for `σ` with the last
variable unscaled. (ii) `finiteFastPolynomial N (fun ν => fastMonomial d ν * φ ν) = σ₀ (finiteFastPolynomial N φ)` (sum of monomials,
`map_sum`, `aeval_monomial`). (iii) `iteratedDeriv j (fun z => a * F ν z) 0 = a * iteratedDeriv j (F ν) 0` (`iteratedDeriv_const_mul`
for fields / `deriv_const_mul_field'`, by induction on `j`), so `mixedStateTaylorPolynomial S (fun ν z => fastMonomial d ν * F ν z) N =
σ (mixedStateTaylorPolynomial S F N)`. (iv) The substitution `X_i ↦ X_i (i < n)`, `X_last ↦ P` intertwines: `σ₀ (eval₂Hom C g T) =
eval₂Hom C g' (σ T)` with `g'` the substitution by `σ₀ P` (compare on variables; `MvPolynomial.hom_ext`/`MvPolynomial.comp_aeval`).
Combine with (i) at `s = Finsupp.equivFunOnFinite.symm μ`. -/
/-- Scaling every layer coefficient by the monomial of a fixed vector `d` scales the state composition by the same monomial. -/
theorem mixedStateComposition_layer_scale (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ)
    (d : Fin (S.left.count + S.right.count) → ℂ) (μ : MixedFastIndex S) :
    mixedStateComposition S (fun ν z => fastMonomial d ν * F ν z) (fun ν => fastMonomial d ν * φ ν) μ =
      fastMonomial d μ * mixedStateComposition S F φ μ := by
  have hP : finiteFastPolynomial (additiveFastDegree μ) (fun ν => fastMonomial d ν * φ ν) =
      MvPolynomial.aeval (fun i => MvPolynomial.C (d i) * MvPolynomial.X i)
        (finiteFastPolynomial (additiveFastDegree μ) φ) :=
    layer_scale_finite d _ φ
  have he : ∀ (g : Fin (S.left.count + S.right.count + 1) →
      MvPolynomial (Fin (S.left.count + S.right.count)) ℂ)
      (x : MvPolynomial (Fin (S.left.count + S.right.count + 1)) ℂ),
      MvPolynomial.eval₂Hom MvPolynomial.C g x = MvPolynomial.aeval g x :=
    fun _ _ => rfl
  unfold mixedStateComposition
  dsimp only
  rw [layer_scale_taylor, hP, he, he, layer_scale_subst, layer_scale_coeff]
  unfold fastMonomial
  rfl

end Hilbert16.MixedLayers
