import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.AttainedFactorCutoff
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerOccurrenceData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RetainedDeepBackgroundSeeds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TermComplexity
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Original source counts for scalar background multiplication boundaries -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original nonzero parent occurrence is already counted by the
same source request that contains its transition children. -/
theorem displayedSource_parent_factor_count_le
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) :
    (τ.factors.length : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives := by
  exact (displayedTerm_factor_count_le F C γ t.sign t.band t.prefixValues τ hτ hc).trans
    (displayedTermConst_le_request F C γ
      (displayedSourceChildRequest_parent_mem F C γ scaleCoeff R t ht) hword)

/-- Every scalar background power boundary at the cutoff adjusted by an
actual factor occurrence together with its parent factors has at most one raw factor beyond
the fixed source request count. A least positive seed is selected from the actual finite
series, then repeated inside an original retained source coefficient. -/
theorem backgroundPowerBoundary_factor_count_le_source
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) (β : ℝ) (ρ : TaylorTerm m (t.band.val + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ)
    (l : Fin m) (hl : τ.background l ≠ 0) (c : ℂ) :
    let X := TaylorSeries.smul c (BandExpansion.backgroundIncrement
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) l)
    let M := max 0 t.budget + 1 - τ.rate t.band - β
    ∀ N : ℕ, ∀ p ∈ TaylorSeries.mul (TaylorSeries.powTrunc M X N) X,
      (τ.factors.length : ℝ) + (p.2.factors.length : ℝ) ≤ displayedRequestConst F C γ
        (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1 := by
  intro X M
  have hXcount : ∀ p ∈ X, p.2.factors.length = 1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    simp [TaylorTerm.smul, TaylorTerm.factor]
  intro N p hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  have hqcount := TaylorSeries.powTrunc_factor_count X M 1 hXcount N q hq
  have hscount := hXcount s hs
  have hcount : (q.2.mul s.2).factors.length = N + 1 := by
    simp only [TaylorTerm.mul, List.length_append, hqcount, hscount, Nat.mul_one]
  simp only [hcount, Nat.cast_add, Nat.cast_one]
  by_cases hN0 : N = 0
  · subst N
    have hn := displayedSource_parent_factor_count_le C γ scaleCoeff R t ht hword τ hτ hc
    norm_num only [Nat.cast_zero, zero_add, add_zero]
    linarith
  have hN : 1 ≤ N := by omega
  have hXne : X ≠ [] := List.ne_nil_of_mem hs
  obtain ⟨u, hu, hLo⟩ := TaylorSeries.exists_attained_lowerBound X hXne
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  have haPos : 0 < a := of_decide_eq_true (List.mem_filter.mp ha).2
  have haK := Finset.mem_toList.mp (List.mem_filter.mp ha).1
  have hlower := TaylorSeries.powTrunc_lowerBound_of_seed M X a hLo N q hq
  have hupper := TaylorSeries.powTrunc_mem_lt M X N (by omega) q hq
  have hret : β + (N : ℝ) * a + τ.rate t.band < max 0 t.budget + 1 := by
    dsimp [M] at hupper
    linarith
  have hpaid := retainedDeepBackgroundSeed_side_margin C γ scaleCoeff scaleRep h_src A E B
    0 t ht hnext hword τ hτ hc β a haPos N hN hret ρ hρ l hl haK
  have hcountSource := hpaid.1
  linarith

end Hilbert16.ExponentialMonomial
