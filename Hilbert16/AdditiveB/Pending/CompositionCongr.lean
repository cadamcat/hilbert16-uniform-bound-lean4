import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The composition coefficient of a degree uses only lower coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Let `N := additiveFastDegree μ`. Expand `F = ∑_{|α| ≤ N} c_α Y^α` and substitute
the last variable by `T = ∑_{|ν| ≤ N} t_ν Y^ν`, whose constant term is `t 0 x = 0`. A monomial
`c_α Y_fast^{α_f} T^{α_last}` contributes to the coefficient of `Y^μ` a sum of products
`c_α · t_{ν₁} ⋯ t_{ν_k}` (`k = α_last`) with `α_f + ν₁ + ⋯ + ν_k = μ` and every `|νⱼ| ≥ 1`.
If some `|νⱼ| ≥ N` then `α_f = 0`, `k = 1`, and `c_α = 0` by `hpure`. Otherwise all
`|νⱼ| < N` and `hlow` replaces `t` by `t'`. Formally: show
`coeff μ' (eval₂ … F) = coeff μ' (eval₂ … F')` by writing
`T = T_low + T_top` with `T_top` the part of degree `≥ N` (for `t` and `t'`), noting
`T_low` agrees, and that `T_top` only enters through `c_α` with `α` pure-last of degree one
(degree count with `MvPolynomial.coeff_mul`, `totalDegree`), which vanish. -/

/-- Coefficients of a finite fast polynomial: the given array at total degree
at most the cutoff, zero above it. -/
private theorem finiteFastPolynomial_coeff_aux {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℂ)
    (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m = if (∑ i, m i) ≤ N then c (fun i => m i) else 0 := by
  classical
  let Sf : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ Sf, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [ite_eq_left hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ Sf := by
      simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and]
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
  · rw [ite_eq_right hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [Sf] using hμ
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

/-- The variable map that keeps the first `n` variables and substitutes `T`
for the last variable. -/
private def lastVariableSubst {n : ℕ} (T : MvPolynomial (Fin n) ℂ) :
    Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
  if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T

/-- Restriction of a multi-index to the first `n` variables. -/
private def restrictLast {n : ℕ} (ν : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => ν (Fin.castAdd 1 i))

private theorem restrictLast_apply {n : ℕ} (ν : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    restrictLast ν i = ν (Fin.castAdd 1 i) := rfl

/-- Powers of two polynomials whose coefficients agree strictly below total
degree `N` have coefficients that agree strictly below total degree `N`:
every antidiagonal summand of a degree-`< N` index has degree `< N`. -/
private theorem coeff_pow_agree {n : ℕ} (T T' : MvPolynomial (Fin n) ℂ) (N : ℕ)
    (h : ∀ b : Fin n →₀ ℕ, (∑ i, b i) < N → T.coeff b = T'.coeff b) :
    ∀ (k : ℕ) (a : Fin n →₀ ℕ), (∑ i, a i) < N → (T ^ k).coeff a = (T' ^ k).coeff a := by
  intro k
  induction k with
  | zero =>
      intro a _
      simp [MvPolynomial.coeff_one]
  | succ k ih =>
      intro a ha
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hpadd : p.1 + p.2 = a := Finset.mem_antidiagonal.mp hp
      have hsum : (∑ i : Fin n, a i) = (∑ i : Fin n, p.1 i) + (∑ i : Fin n, p.2 i) := by
        conv_lhs => rw [← hpadd]
        simp [Finsupp.add_apply, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, p.1 i) < N := by omega
      have h2 : (∑ i : Fin n, p.2 i) < N := by omega
      rw [ih p.1 h1, h p.2 h2]

/-- The substitution of `T` for the last variable sends a monomial of the
extended ring to the monomial restricted to the first `n` variables times a
power of `T`. -/
private theorem eval₂_lastSubst_monomial_aux {n : ℕ} (T : MvPolynomial (Fin n) ℂ)
    {ν : Fin (n + 1) →₀ ℕ} {c : ℂ} :
    MvPolynomial.eval₂Hom MvPolynomial.C (lastVariableSubst T) (MvPolynomial.monomial ν c)
      = MvPolynomial.monomial (restrictLast ν) c * T ^ ν (Fin.last n) := by
  classical
  have hcast : ∀ i : Fin n, Fin.castAdd 1 i = Fin.castSucc i := fun _ => rfl
  have hrestrict : ∀ i : Fin n, ν (Fin.castSucc i) = restrictLast ν i := fun i =>
    (congrArg ν (hcast i)).trans (restrictLast_apply ν i)
  have hmon : MvPolynomial.monomial (restrictLast ν) c
      = MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ restrictLast ν i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype (restrictLast ν)
      (fun i e => MvPolynomial.X i ^ e) (fun _ => by simp)]
  have hsub1 : ∀ j : Fin n, lastVariableSubst T (Fin.castSucc j) = MvPolynomial.X j := by
    intro j
    simp only [lastVariableSubst]
    rw [dite_eq_left (show (Fin.castSucc j).val < n from j.isLt)]
    exact congrArg MvPolynomial.X (Fin.ext rfl)
  have hsub2 : lastVariableSubst T (Fin.last n) = T := by
    simp only [lastVariableSubst]
    rw [dite_eq_right (by simp : ¬((Fin.last n).val < n))]
  have hsplit : (∏ i : Fin (n + 1), lastVariableSubst T i ^ ν i)
      = (∏ j : Fin n, MvPolynomial.X j ^ restrictLast ν j) * T ^ ν (Fin.last n) := by
    rw [Fin.prod_univ_castSucc, hsub2]
    simp only [hsub1, hrestrict]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C (lastVariableSubst T) (MvPolynomial.monomial ν c)
        = MvPolynomial.C c * (ν.prod fun i k => lastVariableSubst T i ^ k) :=
      MvPolynomial.eval₂Hom_monomial MvPolynomial.C (lastVariableSubst T) ν c
    _ = MvPolynomial.C c * ∏ i : Fin (n + 1), lastVariableSubst T i ^ ν i := by
      rw [Finsupp.prod_fintype ν (fun i k => lastVariableSubst T i ^ k) (fun _ => by simp)]
    _ = MvPolynomial.monomial (restrictLast ν) c * T ^ ν (Fin.last n) := by
      rw [hsplit, hmon, mul_assoc]

/-- The coefficient at `m` of one substituted monomial agrees for `T` and
`T'`: if the restricted index is below `m` the remaining index has total
degree `< N`, where `T` and `T'` agree; otherwise the restricted index is
zero and the monomial of `F` is pure-last, so its coefficient vanishes. -/
private theorem coeff_monomial_lastSubst_agree {n : ℕ} (T T' : MvPolynomial (Fin n) ℂ)
    (N : ℕ) (m : Fin n →₀ ℕ) (ν : Fin (n + 1) →₀ ℕ) (c : ℂ)
    (hc : (∑ i : Fin n, ν (Fin.castAdd 1 i)) = 0 → c = 0)
    (hT : ∀ b : Fin n →₀ ℕ, (∑ i, b i) < N → T.coeff b = T'.coeff b)
    (hm : (∑ i, m i) = N) :
    (MvPolynomial.monomial (restrictLast ν) c * T ^ ν (Fin.last n)).coeff m
      = (MvPolynomial.monomial (restrictLast ν) c * T' ^ ν (Fin.last n)).coeff m := by
  classical
  rw [MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  by_cases hf : restrictLast ν ≤ m
  · rw [ite_eq_left hf, ite_eq_left hf]
    by_cases hdeg : (∑ i : Fin n, (m - restrictLast ν) i) < N
    · rw [coeff_pow_agree T T' N hT (ν (Fin.last n)) (m - restrictLast ν) hdeg]
    · have hpt : ∀ i : Fin n, (m - restrictLast ν) i + restrictLast ν i = m i := fun i =>
        tsub_add_cancel_of_le (Finsupp.le_def.mp hf i)
      have hadd : (∑ i : Fin n, (m - restrictLast ν) i) + (∑ i : Fin n, restrictLast ν i)
          = (∑ i : Fin n, m i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hpt i)
      have hz : (∑ i : Fin n, restrictLast ν i) = 0 := by omega
      have hp : (∑ i : Fin n, ν (Fin.castAdd 1 i)) = 0 := by
        rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => (restrictLast_apply ν i).symm)]
        exact hz
      rw [hc hp, zero_mul, zero_mul]
  · rw [ite_eq_right hf, ite_eq_right hf]

/-- The coefficient of the substitution of `T` for the last variable depends
only on the coefficients of `T` of total degree below `N = ∑ m`, away from
the pure-last monomials of `F`, whose coefficients vanish. -/
private theorem eval₂_lastSubst_coeff_congr_aux {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (T T' : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) (N : ℕ)
    (hpure : ∀ ν : Fin (n + 1) →₀ ℕ, (∑ i : Fin n, ν (Fin.castAdd 1 i)) = 0 → F.coeff ν = 0)
    (hT : ∀ b : Fin n →₀ ℕ, (∑ i, b i) < N → T.coeff b = T'.coeff b)
    (hm : (∑ i, m i) = N) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (lastVariableSubst T) F).coeff m
      = (MvPolynomial.eval₂Hom MvPolynomial.C (lastVariableSubst T') F).coeff m := by
  classical
  rw [MvPolynomial.as_sum F, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl (fun ν hν => ?_)
  rw [eval₂_lastSubst_monomial_aux T, eval₂_lastSubst_monomial_aux T']
  exact coeff_monomial_lastSubst_agree T T' N m ν (F.coeff ν) (hpure ν) hT hm

/-- The composed coefficient of `μ` depends only on coefficients of smaller total fast degree,
when the transformation has no constant term and the pure state increments of the field
vanish. Source: `06-additive.tex:252–256,268–272,373–379`. -/
theorem additiveBCompositionCoefficient_congr (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (t t' : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S)
    (x : AdditiveBPoint S)
    (hpure : ∀ α : Fin (S.left.count + S.right.count + 1) → ℕ,
      (∀ i, α (Fin.castAdd 1 i) = 0) → additiveBFieldTaylor G S upper q R x α = 0)
    (h0 : t 0 x = 0) (h0' : t' 0 x = 0)
    (hlow : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → t ν x = t' ν x) :
    additiveBCompositionCoefficient G S upper q R t μ x =
      additiveBCompositionCoefficient G S upper q R t' μ x := by
  classical
  have hunfold : ∀ u : AdditiveResidualCoefficients S,
      additiveBCompositionCoefficient G S upper q R u μ x =
        (MvPolynomial.eval₂Hom MvPolynomial.C
            (fun i : Fin (S.left.count + S.right.count + 1) =>
              if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
              else finiteFastPolynomial (additiveFastDegree μ) (fun ν => u ν x))
            (finiteFastPolynomial (additiveFastDegree μ)
              (additiveBFieldTaylor G S upper q R x))).coeff
          (Finsupp.equivFunOnFinite.symm μ) := fun u => rfl
  rw [hunfold t, hunfold t']
  have hT : ∀ b : Fin (S.left.count + S.right.count) →₀ ℕ,
      (∑ i, b i) < additiveFastDegree μ →
      (finiteFastPolynomial (additiveFastDegree μ) (fun ν => t ν x)).coeff b
        = (finiteFastPolynomial (additiveFastDegree μ) (fun ν => t' ν x)).coeff b := by
    intro b hb
    rw [finiteFastPolynomial_coeff_aux, finiteFastPolynomial_coeff_aux]
    rw [ite_eq_left (le_of_lt hb), ite_eq_left (le_of_lt hb)]
    exact hlow (fun i => b i) hb
  have hpureF : ∀ ν : Fin (S.left.count + S.right.count + 1) →₀ ℕ,
      (∑ i : Fin (S.left.count + S.right.count), ν (Fin.castAdd 1 i)) = 0 →
      (finiteFastPolynomial (additiveFastDegree μ)
        (additiveBFieldTaylor G S upper q R x)).coeff ν = 0 := by
    intro ν hν
    rw [finiteFastPolynomial_coeff_aux]
    by_cases hle : (∑ i, ν i) ≤ additiveFastDegree μ
    · rw [ite_eq_left hle]
      refine hpure (fun i => ν i) (fun i => ?_)
      have h0i : ν (Fin.castAdd 1 i) = 0 := by
        have hle1 : ν (Fin.castAdd 1 i) ≤ ∑ j : Fin (S.left.count + S.right.count),
            ν (Fin.castAdd 1 j) :=
          Finset.single_le_sum (f := fun j : Fin (S.left.count + S.right.count) =>
            ν (Fin.castAdd 1 j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact h0i
    · rw [ite_eq_right hle]
  exact eval₂_lastSubst_coeff_congr_aux
    (finiteFastPolynomial (additiveFastDegree μ) (additiveBFieldTaylor G S upper q R x))
    (finiteFastPolynomial (additiveFastDegree μ) (fun ν => t ν x))
    (finiteFastPolynomial (additiveFastDegree μ) (fun ν => t' ν x))
    (Finsupp.equivFunOnFinite.symm μ) (additiveFastDegree μ) hpureF hT
    (by simp [additiveFastDegree])

end Hilbert16.AdditiveB
