import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryAlgebra
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductSeriesTail
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Fixed power boundary estimates with a reserved parent factor count -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The common count of nonzero original power boundaries pays all their
cutoff errors, while reserving the raw factor cost of an outer parent term.
The finite threshold and constant precede every power and family member. -/
theorem nonterminalPowerBoundaries_of_factor_count
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (X : TaylorSeries m (t.band.val + 1)) (hpos : TaylorSeries.Positive X)
    (hpoly : TaylorSeries.ScaleProducts F X)
    (hX : TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) X)
    (M : ℝ) (Nparent Ntotal : ℕ)
    (hcount : ∀ r : ℕ, ∀ p ∈ TaylorSeries.mul (TaylorSeries.powTrunc M X r) X,
      p.2.coeff ≠ 0 → Nparent + p.2.factors.length ≤ Ntotal)
    (eta epsilon etaW : ℝ) (heta : 0 < eta) (heps : 0 < epsilon) (hW : 0 < etaW)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
          (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        ∀ r : ℕ, SubJetBound (fun x =>
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.powTrunc M X r) *
            TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) X -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.powTrunc M X (r + 1)))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (Ntotal : ℝ) * eta + (Nparent : ℝ) * eta - epsilon - etaW) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  let J := TaylorSeries.taylorDegree M X
  let P := fun r => TaylorSeries.mul (TaylorSeries.powTrunc M X r) X
  have hp : ∀ r, TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) (P r) := fun r =>
    (TaylorSeries.factorsWithin_basic _).2.2.2.1 _ _
      ((TaylorSeries.factorsWithin_exponential _ X hX).1 M r) hX
  have hex : ∀ r : Fin J, ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
          (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (P r.val) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.truncate M (P r.val)))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (Ntotal : ℝ) * eta + (Nparent : ℝ) * eta - epsilon - etaW) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
    intro r
    have htail := nonterminalScaleProductSeries_cutoff_of_factor_cost C γ scaleCoeff scaleRep h_src A E B
      K hG t ht hnext (P r.val) ((hpoly.powTrunc M r.val).mul hpoly) (hp r.val)
      M eta ((Ntotal : ℝ) * eta - (Nparent : ℝ) * eta) epsilon etaW heta heps hW
      (by
        intro p hpr hpM hpc
        have hc : (Nparent : ℝ) + (p.2.factors.length : ℝ) ≤ Ntotal := by
          exact_mod_cast hcount r.val p hpr hpc
        have hm := mul_le_mul_of_nonneg_right hc heta.le
        nlinarith) hside
    have heq : M - ((Ntotal : ℝ) * eta - (Nparent : ℝ) * eta) - epsilon - etaW =
        M - (Ntotal : ℝ) * eta + (Nparent : ℝ) * eta - epsilon - etaW := by ring
    rw [heq] at htail
    exact htail
  choose Hs Ds hDs hHs htail using hex
  let H : RateThreshold m := ⟨(List.finRange J).flatMap fun r => (Hs r).comparisons⟩
  let D := ∑ r : Fin J, Ds r
  have hD : 0 ≤ D := Finset.sum_nonneg (fun r _ => hDs r)
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    obtain ⟨r, _, he⟩ := List.mem_flatMap.mp he
    exact hHs r e he
  · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hDset r
    by_cases hrJ : r < J
    · let q : Fin J := ⟨r, hrJ⟩
      have hrq : (Hs q).Ready (A.test idx).path z.re := by
        intro e he
        exact hr e (List.mem_flatMap.mpr ⟨q, List.mem_finRange q, he⟩)
      have hh := htail q idx word hw z hz hb hrq s hs hxs terms S hS hxS hDset
      have hle : Ds q ≤ D := Finset.single_le_sum (fun r _ => hDs r) (Finset.mem_univ q)
      have heq : (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (P q.val) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.truncate M (P q.val))) =
          fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.powTrunc M X r) *
            TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) X -
            TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.powTrunc M X (r + 1)) := by
        funext x
        simp only [P, q, TaylorSeries.value_mul, TaylorSeries.powTrunc, TaylorSeries.mulTrunc]
      rw [heq] at hh
      exact hh.mono (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _))
    · have hnil := TaylorSeries.powTrunc_eq_nil_of_degree_le M X hpos r (by omega)
      have hnil' := TaylorSeries.powTrunc_eq_nil_of_degree_le M X hpos (r + 1) (by omega)
      simpa [hnil, hnil', TaylorSeries.value] using
        (subJetBound_const (0 : ℂ) ((A.test idx).input z) word).mono
          (show ‖(0 : ℂ)‖ ≤ D * Real.exp _ by simpa using mul_nonneg hD (Real.exp_nonneg _))

end Hilbert16.ExponentialMonomial
