import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Scaling the fiber variable in a fiber composition
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Coefficients of a finite total-degree polynomial: the given array below the degree cutoff,
zero above it. -/
private theorem finiteFastPolynomial_coeff_scale {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℂ)
    (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [if_pos hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private theorem fiberScale_append_last {n : ℕ} (μ : Fin n → ℕ) (m : ℕ) :
    Fin.append μ (fun _ : Fin 1 => m) (Fin.last n) = m := by
  rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right]

/-- Scaling the last variable of a polynomial in `n + 1` variables by `κ`, fixing the others. -/
private def lastVarScale {n : ℕ} (κ : ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval fun i =>
    if i = Fin.last n then MvPolynomial.C κ * MvPolynomial.X i else MvPolynomial.X i

private theorem lastVarScale_X {n : ℕ} (κ : ℂ) (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    lastVarScale κ (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [lastVarScale, hj]

private theorem lastVarScale_monomial {n : ℕ} (κ : ℂ) (u : Fin (n + 1) →₀ ℕ) (a : ℂ) :
    lastVarScale κ (MvPolynomial.monomial u a) =
      MvPolynomial.monomial u (κ ^ u (Fin.last n) * a) := by
  have hfac (i : Fin (n + 1)) (k : ℕ) :
      (if i = Fin.last n then MvPolynomial.C κ * MvPolynomial.X i else MvPolynomial.X i :
        MvPolynomial (Fin (n + 1)) ℂ) ^ k =
        MvPolynomial.C (if i = Fin.last n then κ ^ k else 1) * MvPolynomial.X i ^ k := by
    split_ifs with h
    · rw [mul_pow, ← map_pow]
    · simp
  have hscal : (∏ i ∈ u.support, (if i = Fin.last n then κ ^ u i else 1)) =
      κ ^ u (Fin.last n) := by
    rw [Finset.prod_ite_eq']
    by_cases h : Fin.last n ∈ u.support
    · simp [h]
    · rw [if_neg h, Finsupp.notMem_support_iff.mp h, pow_zero]
  have hprod : u.prod (fun i k => (if i = Fin.last n then MvPolynomial.C κ * MvPolynomial.X i
      else MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ k) =
      MvPolynomial.C (κ ^ u (Fin.last n)) *
        u.prod (fun i k => (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ k) := by
    unfold Finsupp.prod
    simp only [hfac]
    rw [Finset.prod_mul_distrib, ← hscal, map_prod]
  unfold lastVarScale
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq, hprod,
    map_mul]
  ring

private theorem coeff_lastVarScale {n : ℕ} (κ : ℂ) (R : MvPolynomial (Fin (n + 1)) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) :
    (lastVarScale κ R).coeff ν = κ ^ ν (Fin.last n) * R.coeff ν := by
  induction R using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [lastVarScale_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : u = ν
    · subst h
      simp
    · simp [h]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

private theorem lastVarScale_eval₂Hom {n : ℕ} (κ : ℂ)
    (g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (T : MvPolynomial (Fin (n + 1)) ℂ) :
    lastVarScale κ (MvPolynomial.eval₂Hom MvPolynomial.C g T) =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => lastVarScale κ (g i)) T := by
  let φ : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (n + 1)) ℂ :=
    (lastVarScale κ).toRingHom
  have hC : φ.comp MvPolynomial.C = MvPolynomial.C :=
    RingHom.ext fun c => by simp [φ, lastVarScale, MvPolynomial.algebraMap_eq]
  have h := MvPolynomial.comp_eval₂Hom (MvPolynomial.C) g φ
  rw [hC] at h
  exact DFunLike.congr_fun h T

private theorem coeff_eval₂Hom_lastVarScale {n : ℕ} (κ : ℂ)
    (g g' : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (hg : ∀ i, lastVarScale κ (g i) = g' i) (T : MvPolynomial (Fin (n + 1)) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C g' T).coeff ν =
      κ ^ ν (Fin.last n) * (MvPolynomial.eval₂Hom MvPolynomial.C g T).coeff ν := by
  have hfun : (fun i => lastVarScale κ (g i)) = g' := funext hg
  have h1 : lastVarScale κ (MvPolynomial.eval₂Hom MvPolynomial.C g T) =
      MvPolynomial.eval₂Hom MvPolynomial.C g' T := by
    rw [lastVarScale_eval₂Hom, hfun]
  rw [← h1, coeff_lastVarScale]

private theorem coeff_fiberComposition_lastVarScale {n : ℕ} (κ : ℂ)
    (P P' : MvPolynomial (Fin (n + 1)) ℂ) (hP : lastVarScale κ P = P')
    (T : MvPolynomial (Fin (n + 1)) ℂ) (ν : Fin (n + 1) →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
      if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else P') T).coeff ν =
      κ ^ ν (Fin.last n) * (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else P) T).coeff ν := by
  refine coeff_eval₂Hom_lastVarScale κ _ _ ?_ T ν
  intro i
  by_cases h : i.val < n
  · rw [dif_pos h, dif_pos h]
    apply lastVarScale_X
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_last] at hv
    omega
  · rw [dif_neg h, dif_neg h, hP]

private theorem lastVarScale_mixedFiberPolynomial (S : MixedSpec) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) (κ : ℂ) (N : ℕ) :
    lastVarScale κ (mixedFiberPolynomial S φ t N) =
      mixedFiberPolynomial S φ (fun k ν => κ ^ k * t k ν) N := by
  ext ν
  rw [coeff_lastVarScale]
  unfold mixedFiberPolynomial
  rw [finiteFastPolynomial_coeff_scale, finiteFastPolynomial_coeff_scale]
  by_cases hdeg : ∑ i, ν i ≤ N
  · rw [if_pos hdeg, if_pos hdeg]
    by_cases hm : ν (Fin.last (S.left.count + S.right.count)) = 0
    · simp [hm]
    · simp [hm]
  · rw [if_neg hdeg, if_neg hdeg, mul_zero]

/- Proof sketch (formal). Put `N := m + additiveFastDegree μ` and `σ := MvPolynomial.aeval (fun i => if i = Fin.last _ then
C κ * X i else X i)` on `MvPolynomial (Fin (n + 1)) ℂ` (`n = S.left.count + S.right.count`). (i) `σ (X^ν) = κ^{ν last} X^ν`, hence
`coeff α (σ R) = κ ^ α last * coeff α R` for every polynomial `R` (`MvPolynomial.induction_on`, or `coeff` of `aeval` on monomials).
(ii) `mixedFiberPolynomial S φ (fun k ν => κ ^ k * t k ν) N = σ (mixedFiberPolynomial S φ t N)`: both are sums of monomials over the
same index set; the `φ` entries have last exponent `0`. (iii) `σ` fixes the variables `X ⟨i, _⟩` with `i < n`, so
`σ (eval₂Hom C (X_i / P) T) = eval₂Hom C (X_i / σ P) T` for the Taylor polynomial `T` (`MvPolynomial.eval₂Hom` composed with a ring
hom; `MvPolynomial.aeval_eval₂Hom`-type lemmas or induction on `T`). Combine at `α = Fin.append μ (fun _ => m)`, whose last entry
is `m`. Alternatively use `mixedFiberComposition_eq_cf` (`Hilbert16.MixedLayers.Pending.FiberCompositionSeries`) and the same
scaling on power series. -/
/-- Scaling the fiber coefficients `t_k ↦ κ^k t_k` scales the fiber composition at fiber order `m` by `κ^m`. -/
theorem mixedFiberComposition_fiber_scale (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) (κ : ℂ) (m : ℕ) (μ : MixedFastIndex S) :
    mixedFiberComposition S F φ (fun k ν => κ ^ k * t k ν) m μ = κ ^ m * mixedFiberComposition S F φ t m μ := by
  unfold mixedFiberComposition
  dsimp only
  rw [coeff_fiberComposition_lastVarScale κ _ _
    (lastVarScale_mixedFiberPolynomial S φ t κ (m + additiveFastDegree μ))]
  have hlast : (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m)) :
      Fin (S.left.count + S.right.count + 1) →₀ ℕ) (Fin.last (S.left.count + S.right.count)) = m := by
    rw [Finsupp.coe_equivFunOnFinite_symm]
    exact fiberScale_append_last μ m
  rw [hlast]

end Hilbert16.MixedLayers
