import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
/-! # Expansion of a power of a sum by logarithmic choices -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The multinomial expansion of `(A + ∑_v c_v)^e` by a choice `γ` of a summand for each factor:
`none` picks `A`, `some v` picks `c_v`.

Proof sketch: `(A + ∑ v, c v) ^ e = ∏ t : Fin e, ∑ o : Option (Fin m), o.elim A c`
(`Fintype.sum_option`, `Finset.prod_const`, `Finset.card_fin`); `Finset.prod_univ_sum` (with
`Fintype.piFinset_univ`) turns it into `∑ γ, ∏ t, (γ t).elim A c`. For each `γ` split the product
by `Finset.prod_filter_mul_prod_filter_not` with the predicate `γ t = none`: on the filter each
factor is `A` (`Finset.prod_const`, its card is `logChoiceUnitCount γ`, `PrefixShifts.lean:2494`)
and `(γ t).elim 1 c = 1`; off it `(γ t).elim A c = (γ t).elim 1 c`.
Source: `06-additive.tex:1173–1196`. -/
theorem pow_add_sum_eq_sum_logChoice (A : ℂ) (c : Fin m → ℂ) (e : ℕ) :
    (A + ∑ v, c v) ^ e =
      ∑ γ : Fin e → Option (Fin m), A ^ logChoiceUnitCount γ * ∏ t, (γ t).elim 1 c := by
  have hfac : A + ∑ v, c v = ∑ o : Option (Fin m), o.elim A c := by
    simp [Fintype.sum_option]
  have hpt : ∀ x : Option (Fin m),
      x.elim A c = (if x = none then A else 1) * x.elim 1 c := by
    intro x
    cases x <;> simp
  have hterm : ∀ γ : Fin e → Option (Fin m),
      ∏ t, (γ t).elim A c = A ^ logChoiceUnitCount γ * ∏ t, (γ t).elim 1 c := by
    intro γ
    rw [Finset.prod_congr rfl (fun t _ => hpt (γ t)), Finset.prod_mul_distrib,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  calc (A + ∑ v, c v) ^ e = ∏ _t : Fin e, (A + ∑ v, c v) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∏ _t : Fin e, ∑ o : Option (Fin m), o.elim A c := by rw [hfac]
    _ = ∑ γ : Fin e → Option (Fin m), ∏ t, (γ t).elim A c := by
        simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ γ : Fin e → Option (Fin m), A ^ logChoiceUnitCount γ * ∏ t, (γ t).elim 1 c :=
        Finset.sum_congr rfl (fun γ _ => hterm γ)

end Hilbert16.AdditiveA
