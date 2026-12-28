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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductSeriesTail
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Uniform finite series bounds from strict exponent spare -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A finite list with strictly positive exponent spare has one positive
spare for every nonzero coefficient, retaining every original occurrence. -/
theorem TaylorSeries.exists_factor_cost_spare {m d : ℕ} (P : TaylorSeries m d) (eta : ℝ)
    (hcost : ∀ p ∈ P, p.2.coeff ≠ 0 → (p.2.factors.length : ℝ) * eta < p.1) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ p ∈ P, p.2.coeff ≠ 0 →
      (p.2.factors.length : ℝ) * eta + 2 * epsilon ≤ p.1 := by
  induction P with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons p P ih =>
      obtain ⟨eps, heps, htail⟩ := ih (fun q hq => hcost q (List.mem_cons_of_mem p hq))
      by_cases hc : p.2.coeff = 0
      · refine ⟨eps, heps, ?_⟩
        intro q hq hqc
        rcases List.mem_cons.mp hq with rfl | hq
        · exact False.elim (hqc hc)
        · exact htail q hq hqc
      · let delta := (p.1 - (p.2.factors.length : ℝ) * eta) / 4
        have hdelta : 0 < delta := by
          have hh := hcost p List.mem_cons_self hc
          dsimp [delta]
          linarith
        refine ⟨min eps delta, lt_min heps hdelta, ?_⟩
        intro q hq hqc
        rcases List.mem_cons.mp hq with rfl | hq
        · have hh := min_le_right eps delta
          dsimp [delta] at hh hdelta
          linarith
        · have hh := htail q hq hqc
          have hle := min_le_left eps delta
          linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Positive exponent spare absorbs both coefficient-scale and weight jet
losses, giving one bounded value series in every matching common room. -/
theorem nonterminalScaleProductSeries_uniform_of_strict_cost
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (P : TaylorSeries m (t.band.val + 1)) (hpos : TaylorSeries.Positive P)
    (hpoly : TaylorSeries.ScaleProducts F P)
    (hP : TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) P)
    (eta : ℝ) (heta : 0 < eta)
    (hcost : ∀ p ∈ P, p.2.coeff ≠ 0 → (p.2.factors.length : ℝ) * eta < p.1)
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
        SubJetBound (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P)
          ((A.test idx).input z) word D := by
  obtain ⟨epsilon, heps, hspare⟩ := TaylorSeries.exists_factor_cost_spare P eta hcost
  have hnil : TaylorSeries.truncate 0 P = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have hh := hpos p hp
    simp only [decide_eq_true_eq]
    linarith
  have htail := nonterminalScaleProductSeries_cutoff_of_factor_cost C γ scaleCoeff scaleRep h_src A E B
    K hG t ht hnext P hpoly hP 0 eta (-2 * epsilon) epsilon epsilon heta heps heps
    (by intro p hp _ hpc; have hh := hspare p hp hpc; linarith) hside
  have heq : (0 : ℝ) - -2 * epsilon - epsilon - epsilon = 0 := by ring
  simpa only [hnil, TaylorSeries.value, List.map_nil, List.sum_nil, sub_zero,
    heq, neg_zero, zero_mul, Real.exp_zero, mul_one] using htail

end Hilbert16.ExponentialMonomial
