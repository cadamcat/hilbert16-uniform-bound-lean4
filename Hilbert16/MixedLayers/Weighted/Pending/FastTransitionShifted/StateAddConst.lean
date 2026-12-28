import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# A state composition with a state-independent summand
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem iteratedDeriv_add_const_at_zero_aux (f₀ : ℂ → ℂ) (c₀ : ℂ) (r : ℕ) :
    iteratedDeriv r (fun z => f₀ z + c₀) 0 =
      iteratedDeriv r f₀ 0 + if r = 0 then c₀ else 0 := by
  cases r with
  | zero => simp
  | succ r => simp [iteratedDeriv_succ']

private theorem finiteFastPolynomial_add_aux {n : ℕ} (N : ℕ) (c q : (Fin n → ℕ) → ℂ) :
    finiteFastPolynomial N (fun ν => c ν + q ν) =
      finiteFastPolynomial N c + finiteFastPolynomial N q := by
  unfold finiteFastPolynomial
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [map_add]

private theorem mixedStateTaylorPolynomial_add_const_aux (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (a : MixedFastIndex S → ℂ) (N : ℕ) :
    mixedStateTaylorPolynomial S (fun ν z => F ν z + a ν) N =
      mixedStateTaylorPolynomial S F N +
        finiteFastPolynomial N (fun ν : Fin (S.left.count + S.right.count + 1) → ℕ =>
          if ν (Fin.last (S.left.count + S.right.count)) = 0 then
            a (fun i => ν (Fin.castAdd 1 i)) else 0) := by
  dsimp only [mixedStateTaylorPolynomial]
  rw [← finiteFastPolynomial_add_aux]
  congr 1
  funext ν
  rw [iteratedDeriv_add_const_at_zero_aux, add_div]
  by_cases h : ν (Fin.last (S.left.count + S.right.count)) = 0
  · simp [h]
  · simp [h]

private theorem eval₂_last_monomial_aux {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (ν : Fin (d + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (d + 1) => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i : Fin d => ν (Fin.castAdd 1 i))) c *
        P ^ ν (Fin.last d) := by
  classical
  let f : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin d => ν (Fin.castAdd 1 i))
  let g : Fin (d + 1) → MvPolynomial (Fin d) ℂ :=
    fun i => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin d) : g (Fin.castAdd 1 i) = MvPolynomial.X i := by simp [g]
  have hlast : g (Fin.last d) = P := by simp [g]
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin d, MvPolynomial.X i ^ ν (Fin.castAdd 1 i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin d, MvPolynomial.X i ^ ν (Fin.castAdd 1 i)) *
          P ^ ν (Fin.last d) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.castSucc, hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last d) := by rw [← hmon]

private theorem correction_coeff_aux {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (a : (Fin d → ℕ) → ℂ)
    (μ : Fin d → ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (d + 1) => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P)
        (finiteFastPolynomial (additiveFastDegree μ)
          (fun ν : Fin (d + 1) → ℕ =>
            if ν (Fin.last d) = 0 then a (fun i => ν (Fin.castAdd 1 i)) else 0))).coeff
      (Finsupp.equivFunOnFinite.symm μ) = a μ := by
  classical
  have hle : ∀ i, μ i ≤ additiveFastDegree μ := fun i =>
    Finset.single_le_sum (f := μ) (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
  let ν₀ : Fin (d + 1) → Fin (additiveFastDegree μ + 1) := fun j =>
    if h : j.val < d then ⟨μ ⟨j.val, h⟩, Nat.lt_succ_of_le (hle _)⟩ else ⟨0, Nat.succ_pos _⟩
  have hfast : ∀ i : Fin d, (ν₀ (Fin.castAdd 1 i)).val = μ i := by
    intro i
    simp [ν₀]
  have hlast : (ν₀ (Fin.last d)).val = 0 := by
    simp [ν₀]
  have hsum : ∑ i : Fin (d + 1), (ν₀ i).val = additiveFastDegree μ := by
    rw [Fin.sum_univ_castSucc]
    simp [ν₀, additiveFastDegree]
  unfold finiteFastPolynomial
  rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single ν₀]
  · simp [eval₂_last_monomial_aux, hfast, hlast, MvPolynomial.coeff_monomial]
  · intro b hb hne
    simp only [eval₂_last_monomial_aux]
    by_cases hl : (b (Fin.last d)).val = 0
    · by_cases hf : (fun i : Fin d => (b (Fin.castAdd 1 i)).val) = μ
      · exfalso
        apply hne
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · apply Fin.ext
          rw [hlast]
          exact hl
        · apply Fin.ext
          show (b (Fin.castAdd 1 i)).val = (ν₀ (Fin.castAdd 1 i)).val
          rw [hfast]
          exact congrFun hf i
      · have hne' : Finsupp.equivFunOnFinite.symm (fun i : Fin d => (b (Fin.castAdd 1 i)).val) ≠
            Finsupp.equivFunOnFinite.symm μ := by
          intro h
          apply hf
          funext i
          simpa using congrArg (fun m : Fin d →₀ ℕ => m i) h
        simp [hl, MvPolynomial.coeff_monomial, hne']
    · simp [hl]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ν₀, hsum.le⟩) h

/- Proof sketch (formal). Put `N := additiveFastDegree μ`. The derivatives satisfy `iteratedDeriv 0 (fun z => F ν z + a ν) 0 =
F ν 0 + a ν` and `iteratedDeriv j (fun z => F ν z + a ν) = iteratedDeriv j (F ν)` for `j ≥ 1` (`deriv_add_const`,
`iteratedDeriv_succ'`). Hence `mixedStateTaylorPolynomial S (fun ν z => F ν z + a ν) N = mixedStateTaylorPolynomial S F N + Q`
with `Q := ∑_{ν, deg ν ≤ N} monomial (ν, 0) (a ν)` (split `finiteFastPolynomial` termwise, `Finset.sum_add_distrib`; the
coefficient is unchanged unless the last exponent is `0`). The substitution `eval₂Hom` is additive and maps the monomial of
`(ν, 0)` to the monomial `X^ν` in the first `n` variables, so the coefficient of `Q`'s image at `μ` (with `deg μ = N`) is `a μ`
(`MvPolynomial.coeff_sum`, `coeff_monomial`). -/
/-- Adding a state-independent array to a state family adds that array to the state composition. -/
theorem mixedStateComposition_add_const (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (a φ : MixedFastIndex S → ℂ)
    (μ : MixedFastIndex S) :
    mixedStateComposition S (fun ν z => F ν z + a ν) φ μ = mixedStateComposition S F φ μ + a μ := by
  dsimp only [mixedStateComposition]
  rw [mixedStateTaylorPolynomial_add_const_aux, map_add, MvPolynomial.coeff_add,
    correction_coeff_aux]

end Hilbert16.MixedLayers
