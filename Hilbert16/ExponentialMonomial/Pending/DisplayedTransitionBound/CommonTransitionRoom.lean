import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermsLabelTerms
import Hilbert16.ExponentialMonomial.Pending.RestrictedTaylorValues
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientTruncateValue
import Hilbert16.ExponentialMonomial.Pending.TaylorExpansionRaisedCutoff
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialValue
import Hilbert16.ExponentialMonomial.Pending.TaylorPrefixExpansionRegroup
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
/-!
# Raised-cutoff expansion for displayed Taylor terms
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      ring

theorem TaylorRoom.monomial_value_local
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) {μ : Space m} (hμ : ∀ l, l < band → μ l = 0)
    (x : ComplexSpace (n + k)) :
    (TaylorTerm.monomial μ : TaylorTerm m band.val).value (S.valuation x) =
      S.room.monomialValue μ x := by
  have hsum : (∑ l ∈ Finset.univ.filter (fun l : Fin m => band.val ≤ l.val), (μ l : ℂ) *
        Complex.exp ((C.logarithm sign band l).value (S.room.logarithm l) x)) =
      ∑ i, (μ i : ℂ) *
        Complex.exp ((C.logarithm sign band i).value (S.room.logarithm i) x) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro l _ hl
    have hlt : l < band := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
      exact hl
    rw [hμ l hlt]
    simp
  simp only [TaylorTerm.value, TaylorTerm.monomial, List.map_nil, List.prod_nil, mul_one,
    one_mul, Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, Complex.exp_zero,
    TaylorRoom.valuation, CurrentRoom.monomialValue, hsum]

private theorem TaylorRoom.restrictTerms_domain_subset_local
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (subterms : List (TaylorTerm m band.val))
    (hfac : termFactors subterms ⊆ termFactors terms) :
    S.domain ⊆ (S.restrictTerms subterms hfac).domain := by
  intro x hx
  have hx' := (TaylorRoom.mem_domain S x).mp hx
  exact (TaylorRoom.mem_domain (S.restrictTerms subterms hfac) x).mpr
    ⟨hx'.1, fun f => hx'.2 ⟨f.1, hfac f.2⟩⟩

private theorem TaylorRoom.restrictTerms_value_local
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (subterms : List (TaylorTerm m band.val))
    (hfac : termFactors subterms ⊆ termFactors terms) (x : ComplexSpace (n + k)) :
    (S.restrictTerms subterms hfac).value x =
      (subterms.map fun τ => τ.value (S.valuation x)).sum := by
  set R' := S.restrictTerms subterms hfac
  have hterm : ∀ τ ∈ subterms,
      TaylorTerm.value (R'.valuation x) τ = TaylorTerm.value (S.valuation x) τ := by
    intro τ hτ
    have hfactor : ∀ f ∈ τ.factors,
        (R'.valuation x).factor f = (S.valuation x).factor f := by
      intro f hf
      have hf' : f ∈ termFactors subterms := mem_termFactors hτ hf
      simp [R', TaylorRoom.valuation, TaylorRoom.factorValue,
        TaylorRoom.restrictTerms, hf', hfac hf']
    have hmap : τ.factors.map (R'.valuation x).factor =
        τ.factors.map (S.valuation x).factor :=
      List.map_congr_left fun f hf => hfactor f hf
    simp only [TaylorTerm.value, hmap]
    rfl
  calc R'.value x
      = TaylorSeries.value (R'.valuation x) 0 (subterms.map fun τ => (0, τ)) :=
        TaylorRoom.value_eq_seriesValue R' x
    _ = (subterms.map fun τ => TaylorTerm.value (R'.valuation x) τ).sum := by
        simp [TaylorSeries.value, TaylorSeries.weight, Function.comp_def]
    _ = (subterms.map fun τ => TaylorTerm.value (S.valuation x) τ).sum :=
        congrArg List.sum (List.map_congr_left fun τ hτ => hterm τ hτ)

theorem TaylorRoom.subterms_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (subterms : List (TaylorTerm m band.val))
    (hfac : termFactors subterms ⊆ termFactors terms) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (subterms.map fun τ => τ.value (S.valuation x)).sum) S.domain := by
  have hfun : (fun x => (subterms.map fun τ => τ.value (S.valuation x)).sum) =
      (S.restrictTerms subterms hfac).value := by
    funext x
    exact (TaylorRoom.restrictTerms_value_local S subterms hfac x).symm
  rw [hfun]
  exact (S.restrictTerms subterms hfac).smooth.mono
    (TaylorRoom.restrictTerms_domain_subset_local S subterms hfac)

private theorem truncate_idem {d : ℕ} (M : ℝ) (x : TaylorSeries m d) :
    TaylorSeries.truncate M (TaylorSeries.truncate M x) = TaylorSeries.truncate M x := by
  unfold TaylorSeries.truncate
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  simp

private theorem value_flatMap_local {d : ℕ} {α : Type*}
    (v : TermValuation m d) (Z : ℂ) (xs : List α) (f : α → TaylorSeries m d) :
    TaylorSeries.value v Z (xs.flatMap f) =
      (xs.map fun a => TaylorSeries.value v Z (f a)).sum := by
  induction xs with
  | nil => simp [TaylorSeries.value]
  | cons a xs ih =>
      rw [List.flatMap_cons, TaylorSeries.value_append, List.map_cons,
        List.sum_cons, ih]

/-- Evaluating `BandExpansion.expandTerm` at cutoff `M` with core children up to `T`
(where `M + coreKidShift C sign d hd τ ≤ T`) agrees with truncating at `M` the shifted
product of `baseTerm τ`, `factorProduct K τ`, and `positiveExpansion F K T τ`.
Source: 04-calculus.tex:292–303,315–346. -/
theorem BandExpansion.expandTerm_value_eq_raised
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (τ : TaylorTerm m d) (M T : ℝ)
    (hT : M + coreKidShift C sign d hd τ ≤ T)
    (v : TermValuation m (d + 1)) (Z : ℂ) :
    let K := coreChildren C sign d hd T
    TaylorSeries.value v Z (BandExpansion.expandTerm F K hd M τ) =
      TaylorSeries.value v Z
        (TaylorSeries.truncate M
          (TaylorSeries.shift (τ.rate ⟨d, hd⟩)
            (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
              (TaylorSeries.mul (BandExpansion.factorProduct K τ)
                (BandExpansion.positiveExpansion F K T τ))))) := by
  intro K
  have hcoeff :
      TaylorSeries.CoefficientsEqBelow v M
        (BandExpansion.expandTerm F K hd M τ)
        (TaylorSeries.shift (τ.rate ⟨d, hd⟩)
          (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
            (TaylorSeries.mul (BandExpansion.factorProduct K τ)
              (BandExpansion.positiveExpansion F K T τ)))) := by
    intro c hc
    have hraise := BandExpansion.expandTerm_coefficient_eq_raised
      (F := F) C sign hd τ M T c hT hc v
    simpa [K, TaylorSeries.coefficientValue, TaylorSeries.coeffAt_shift] using hraise
  have hval := TaylorSeries.CoefficientsEqBelow.truncate_value v Z M _ _ hcoeff
  have hidem :
      TaylorSeries.truncate M (BandExpansion.expandTerm F K hd M τ) =
        BandExpansion.expandTerm F K hd M τ := by
    unfold BandExpansion.expandTerm
    exact truncate_idem M _
  rw [hidem] at hval
  exact hval

/-- The formal `prefixExpansion` value decomposes as a sum over `displayedTerms C γ sign j α`
of the truncated shifted products at each term's raised cutoff `M + coreKidShift`.
Source: 04-calculus.tex:292–303,315–346. -/
theorem prefixExpansion_value_eq_displayedTerms_raised
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ)
    (v : TermValuation m (j.val + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (prefixExpansion (F := F) C γ sign j α M) =
      ((displayedTerms C γ sign j α).map fun τ =>
        let T := M + coreKidShift C sign j.val j.isLt τ
        let K := coreChildren C sign j.val j.isLt T
        TaylorSeries.value v Z
          (TaylorSeries.truncate M
            (TaylorSeries.shift (τ.rate j)
              (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
                (TaylorSeries.mul (BandExpansion.factorProduct K τ)
                  (BandExpansion.positiveExpansion F K T τ)))))).sum := by
  unfold prefixExpansion
  rw [value_flatMap_local]
  have hterms : prefixTerms C γ sign j α = displayedTerms C γ sign j α := by
    unfold prefixTerms
    exact (displayedTerms_eq_labelTerms C γ sign j α).symm
  rw [hterms]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro τ _
  exact BandExpansion.expandTerm_value_eq_raised C sign j.isLt τ M
    (M + coreKidShift C sign j.val j.isLt τ) le_rfl v Z

end Hilbert16.ExponentialMonomial
