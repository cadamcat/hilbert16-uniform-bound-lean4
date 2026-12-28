import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.RestrictedTaylorValues
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Nonroot displayed jets in an enclosing Taylor room -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Restricting the factor list keeps the enclosing valuation's domain. -/
private theorem TaylorRoom.restrictTerms_domain_subset {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (subterms : List (TaylorTerm m band.val))
    (hfac : termFactors subterms ⊆ termFactors terms) :
    S.domain ⊆ (S.restrictTerms subterms hfac).domain := by
  intro x hx
  have hx' := (TaylorRoom.mem_domain S x).mp hx
  exact (TaylorRoom.mem_domain (S.restrictTerms subterms hfac) x).mpr
    ⟨hx'.1, fun f => hx'.2 ⟨f.1, hfac f.2⟩⟩

/-- Restricting the factor list realizes the smaller sum in the enclosing
room's own valuation. The factor values agree on the retained factors and
the backgrounds and scales are unchanged. -/
private theorem TaylorRoom.restrictTerms_value {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (subterms : List (TaylorTerm m band.val))
    (hfac : termFactors subterms ⊆ termFactors terms) :
    ∀ x : ComplexSpace (n + k),
      (S.restrictTerms subterms hfac).value x =
        (subterms.map fun τ => τ.value (S.valuation x)).sum := by
  intro x
  set R' := S.restrictTerms subterms hfac with hR'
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
    have hbg : (R'.valuation x).background = (S.valuation x).background := rfl
    have hscale : (R'.valuation x).scale = (S.valuation x).scale := rfl
    simp only [TaylorTerm.value, hmap, hbg, hscale]
  calc R'.value x
      = TaylorSeries.value (R'.valuation x) 0 (subterms.map fun τ => (0, τ)) :=
        TaylorRoom.value_eq_seriesValue R' x
    _ = (subterms.map fun τ => TaylorTerm.value (R'.valuation x) τ).sum := by
        simp [TaylorSeries.value, TaylorSeries.weight, Function.comp_def]
    _ = (subterms.map fun τ => TaylorTerm.value (S.valuation x) τ).sum := by
        congr 1
        exact List.map_congr_left fun τ hτ => hterm τ hτ

/-- A single monomial term evaluated in an enclosing room's valuation is the
room's own monomial value, provided the earlier exponents vanish. -/
private theorem TaylorRoom.monomial_value {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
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

/-- A nonroot nonterminal displayed label uses an enclosing room's valuation
for every derivative word. Split labelAgrees. On the path use R.room as the
bandMonomial representative and currentTaylorRoom_value; its factor list is
empty. Off the path use R.restrictTerms and restrictTerms_spec. Transport the
actual jet by liftedEvaluation_jet_eq_rep_of_eq and the original raw_lift.
Source: 04-calculus.tex:101–109,315–346. -/
theorem displayedNonroot_jets_eq_commonTaylorValues {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (band : Fin m) (hpos : band.val ≠ 0) (α : Space band.val)
    (terms : List (TaylorTerm m band.val)) (S : TaylorRoom C sign band terms)
    (hfac : termFactors (displayedTerms C γ sign band α) ⊆ termFactors terms)
    (hlift : S.room.lift = E.lift sign band) {z : ℂ}
    (hz : z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).domain
      sign ⟨band.castSucc, α⟩) (hx : T.input z ∈ S.domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
      sign ⟨band.castSucc, α⟩).jet word z =
        complexIndependentJet word (fun x : ComplexSpace (n + k) =>
          ((displayedTerms C γ sign band α).map fun τ => τ.value (S.valuation x)).sum)
          (T.input z) := by
  classical
  have hm : (⟨band.castSucc, α⟩ : PacketLabel m).1.val ≠ m := ne_of_lt band.isLt
  have hrawlift : ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
      sign ⟨band.castSucc, α⟩).lift = E.lift sign band :=
    (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw_lift sign band α
  have hxroom : T.input z ∈ S.room.domain := (S.mem_domain (T.input z)).mp hx |>.1
  by_cases hagree : labelAgrees γ (⟨band.castSucc, α⟩ : PacketLabel m)
  · -- on the exponent path: the raw is the tail band monomial
    have hterms : displayedTerms C γ sign band α =
        [TaylorTerm.monomial (tailExponent γ band)] := by
      simp [displayedTerms, hpos, hagree]
    have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨band.castSucc, α⟩ =
        bandMonomial C sign band (tailExponent γ band) :=
      displayedRaw_of_tail F C γ scaleCoeff scaleRep sign
        (⟨band.castSucc, α⟩ : PacketLabel m) hpos hm hagree
    have hjet := liftedEvaluation_jet_eq_rep_of_eq hraw
      ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
        sign ⟨band.castSucc, α⟩) hz S.room (hlift.trans hrawlift.symm) hxroom word
    rw [hjet]
    have hfun : (fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ sign band α).map fun τ => τ.value (S.valuation x)).sum) =
        fun x => (bandMonomial C sign band (tailExponent γ band)).value S.room x := by
      funext x
      rw [hterms]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact TaylorRoom.monomial_value S (tailExponent_earlier γ band) x
    rw [hfun]
    rfl
  · -- off the path: the raw is the off-path Taylor raw
    have hterms : displayedTerms C γ sign band α =
        labelTerms C γ sign band.val (Nat.le_of_lt_succ band.castSucc.isLt) α := by
      simp [displayedTerms, hpos, hagree]
    have hraw : (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨band.castSucc, α⟩ =
        taylorLifted C sign band
          (labelTerms C γ sign band.val (Nat.le_of_lt_succ band.castSucc.isLt) α) :=
      displayedRaw_of_offPath F C γ scaleCoeff scaleRep sign
        (⟨band.castSucc, α⟩ : PacketLabel m) hpos hm hagree
    have hfac' : termFactors
          (labelTerms C γ sign band.val (Nat.le_of_lt_succ band.castSucc.isLt) α) ⊆
        termFactors terms := by
      simpa only [hterms] using hfac
    have hdom : T.input z ∈
        (S.restrictTerms
          (labelTerms C γ sign band.val (Nat.le_of_lt_succ band.castSucc.isLt) α)
          hfac').domain :=
      TaylorRoom.restrictTerms_domain_subset S _ hfac' hx
    have hval : ∀ x : ComplexSpace (n + k),
        (S.restrictTerms
          (labelTerms C γ sign band.val (Nat.le_of_lt_succ band.castSucc.isLt) α)
          hfac').value x =
          ((labelTerms C γ sign band.val (Nat.le_of_lt_succ band.castSucc.isLt) α).map
            fun τ => τ.value (S.valuation x)).sum :=
      TaylorRoom.restrictTerms_value S _ hfac'
    have hjet := liftedEvaluation_jet_eq_rep_of_eq hraw
      ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
        sign ⟨band.castSucc, α⟩) hz _
      ((show (S.restrictTerms
          (labelTerms C γ sign band.val (Nat.le_of_lt_succ band.castSucc.isLt) α)
          hfac').room.lift = S.room.lift from rfl).trans (hlift.trans hrawlift.symm))
      hdom word
    rw [hjet]
    have hfun : (fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ sign band α).map fun τ => τ.value (S.valuation x)).sum) =
        fun x => (S.restrictTerms
          (labelTerms C γ sign band.val (Nat.le_of_lt_succ band.castSucc.isLt) α)
          hfac').value x := by
      funext x
      rw [hterms]
      exact (hval x).symm
    rw [hfun]
    rfl

end Hilbert16.ExponentialMonomial
