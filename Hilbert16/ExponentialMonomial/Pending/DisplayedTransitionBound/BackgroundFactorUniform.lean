import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.BackgroundIncrementUniformJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundExponentialJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CountedBackgroundExponential
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Bounded original background factors with their actual errors -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Actual and formal scalar background factors are uniformly bounded,
with the original cutoff error retaining the same reserved parent cost.
Zero background powers give constant one exactly. -/
theorem backgroundFactor_uniform_of_source_count
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m t.band.val) (M : ℝ) (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (t.band.val + 1)),
      (a, σ) ∈ BandExpansion.positiveExpansion F
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (eta : ℝ) (heta : 0 < eta)
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (hdepth : M ≤ max 0 t.budget + displayedTransitionDepth C γ t)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (l : Fin m) (epsilon : ℝ) (heps : 0 < epsilon)
    (hgap : epsilon < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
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
        deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        let f := fun x => Complex.exp ((τ.background l : ℂ) * backgroundRoomIncrement hnext l s S.room x)
        let g := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.backgroundFactor kids M τ l)
        SubJetBound f ((A.test idx).input z) word D ∧
        SubJetBound g ((A.test idx).input z) word D ∧
        SubJetBound (fun x => f x - g x) ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  by_cases hl : τ.background l = 0
  · refine ⟨⟨[]⟩, 1, le_rfl, ?_, ?_⟩
    · simp
    · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD f g
      have hf : f = fun _ => 1 := by funext x; simp [f, hl]
      have hg : g = fun _ => 1 := by
        funext x
        simp [g, BandExpansion.backgroundFactor, hl, TaylorSeries.value_one]
      rw [hf, hg]
      refine ⟨by simpa using subJetBound_const (1 : ℂ) ((A.test idx).input z) word,
        by simpa using subJetBound_const (1 : ℂ) ((A.test idx).input z) word, ?_⟩
      simpa using (subJetBound_const (0 : ℂ) ((A.test idx).input z) word).mono
        (show ‖(0 : ℂ)‖ ≤ 1 * Real.exp _ by simpa using Real.exp_nonneg _)
  obtain ⟨Ha, De, hDe, hHa, herr⟩ := backgroundExponential_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound eta heta hM hdepth hside
    l hl epsilon heps hgap
  obtain ⟨Da, hDa, hactual⟩ := backgroundRoomExponential_uniform_jets B (τ.background l : ℂ)
  obtain ⟨_, _, hinc⟩ := backgroundRoomIncrement_uniform_jets B.toUniformPacketBounds
  let D := max 1 (Da + De)
  have hDal : Da ≤ D := (by linarith : Da ≤ Da + De).trans (le_max_right _ _)
  have hDel : De ≤ D := (by linarith : De ≤ Da + De).trans (le_max_right _ _)
  refine ⟨Ha, D, le_max_left _ _, hHa, ?_⟩
  intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD f g
  have hu : 0 ≤ (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re :=
    fringe_diagonal_real_nonneg idx t.sign t.band hz
  have he1 : Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
      (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  have he : SubJetBound (fun x => f x - g x) ((A.test idx).input z) word
      (De * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
        (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
    simpa only [g, f, BandExpansion.backgroundFactor, if_neg hl] using
      herr idx word hw z hz hb hr s hs hxs terms S hS hxS hD
  have ha := hactual idx t.sign t.band hnext l word (h_src.2.2.1 hw) z hz hb.2 s S.room hs hS hxs
    (((S.mem_domain _).mp hxS).1)
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
  have hi := (hinc idx t.sign t.band hnext l s S.room z hs hS hxs
    (((S.mem_domain _).mp hxS).1) hz hb.2).1
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    (contDiffOn_const.mul (hi.mono fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)).cexp
  have hfactor : TaylorSeries.FactorsWithin
      (deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues))
      (BandExpansion.backgroundFactor kids M τ l) := by
    intro p hp v hv
    exact Finset.mem_union_left _ (BandExpansion.backgroundFactor_factorsWithin kids M τ l p hp v hv)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U :=
    nonterminalDeepSeries_smooth hnext kids _ _ hfactor s S hD
  have hd := subJetBound_sub hU hf (hf.sub hg) hxU ha
    (he.mono (mul_le_of_le_one_right hDe he1))
  have hid : (fun x => f x - (f x - g x)) = g := by funext x; ring
  rw [hid] at hd
  exact ⟨ha.mono hDal, hd.mono (le_max_right _ _),
    he.mono (mul_le_mul_of_nonneg_right hDel (Real.exp_nonneg _))⟩

end Hilbert16.ExponentialMonomial
