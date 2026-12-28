import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.BackgroundIncrementUniformJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFactorCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CountedPowerBoundaries
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundIncrementUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundPolynomial
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryAlgebra
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialValue
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Scalar background exponentials at a common source count -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Actual scalar background exponentials are approximated at the original
positive cutoff using the same raw allowance as the root rate factor.
The parent factor cost remains reserved, and the analytic Taylor order
changes constants only. -/
theorem backgroundExponential_uniform_of_source_count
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
    (l : Fin m) (hl : τ.background l ≠ 0)
    (epsilon : ℝ) (heps : 0 < epsilon)
    (hgap : epsilon < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let X := TaylorSeries.smul (τ.background l : ℂ) (BandExpansion.backgroundIncrement kids l)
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
          deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
          let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
          SubJetBound (fun x => Complex.exp ((τ.background l : ℂ) * backgroundRoomIncrement hnext l s S.room x) -
            TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.expTrunc M X))
            ((A.test idx).input z) word
            (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) * u)) := by
  intro kids X
  let alpha := M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon
  have hcost : 0 ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
    have hp : (τ.factors.length : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hparent
    apply mul_nonneg _ heta.le
    linarith [show (0 : ℝ) ≤ (N0 : ℝ) from Nat.cast_nonneg N0]
  have hM0 : 0 < M := hcost.trans_lt hM
  let Dset := deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues)
  have hX : TaylorSeries.FactorsWithin Dset X := by
    apply (TaylorSeries.factorsWithin_basic _).2.2.1
    intro p hp f hf
    exact Finset.mem_union_left _ (BandExpansion.backgroundIncrement_factorsWithin kids l p hp f hf)
  have hpos : TaylorSeries.Positive X :=
    TaylorSeries.positive_smul _ (BandExpansion.backgroundIncrement_positive kids l)
  obtain ⟨Ht, Dt, hDt, hHt, htaylor⟩ := nonterminalPowerBoundaries_of_factor_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext X hpos
    ((BandExpansion.backgroundIncrement_scaleProducts kids l).smul _) hX M
    τ.factors.length (2 * N0 + 1)
    (BandExpansion.background_boundary_factor_count_le F kids M τ N0 hparent hbound l hl hM0)
    eta (epsilon / 8) (epsilon / 8) heta (by linarith) (by linarith) hside
  obtain ⟨Hp, Dp, hDp, hHp, hpoly⟩ := backgroundExponential_deepPolynomial_uniformOrder
    C γ scaleCoeff scaleRep h_src A E B (τ.background l : ℂ)
  obtain ⟨N, Da, hN, _, hDa, happrox⟩ := hpoly alpha (TaylorSeries.taylorDegree M X + 1)
  obtain ⟨D0, hD0, hincjets⟩ := deepBackgroundIncrement_uniform_value_jets
    C γ scaleCoeff scaleRep h_src A E B
  obtain ⟨_, _, hactual⟩ := backgroundRoomIncrement_uniform_jets B.toUniformPacketBounds
  let r := R.derivatives.sup List.length
  let Av := ‖(τ.background l : ℂ)‖ * D0
  have hAv : 0 ≤ Av := mul_nonneg (norm_nonneg (τ.background l : ℂ)) (zero_le_one.trans hD0)
  let Cp := ∑ n ∈ Finset.range N, ‖((n.factorial : ℂ)⁻¹)‖ * powerBoundaryConst r Av n
  have hCp : 0 ≤ Cp := Finset.sum_nonneg fun n _ =>
    mul_nonneg (norm_nonneg _) (powerBoundaryConst_nonneg r hAv n)
  let H : RateThreshold m := ⟨Hp.comparisons ++ Ht.comparisons⟩
  refine ⟨H, Dp + Da + Cp * Dt, by positivity, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHp e he
    · exact hHt e he
  · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD u
    have hrp : Hp.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrt : Ht.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hsub : TaylorSeries.FactorsWithin (termFactors terms)
        (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a)) := by
      intro p hp f hf
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      simp only [TaylorTerm.factor, List.mem_singleton] at hf
      subst f
      have hak := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
      apply hD
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨l, Finset.mem_univ l, Finset.mem_image.mpr ⟨a, hak, rfl⟩⟩)
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    let f := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) X
    let g := fun q x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.powTrunc M X q)
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := nonterminalDeepSeries_smooth hnext kids _ X hX s S hD
    have hg : ∀ q, ContDiffOn ℝ (⊤ : ℕ∞) (g q) U := fun q =>
      nonterminalDeepSeries_smooth hnext kids _ _
        ((TaylorSeries.factorsWithin_exponential _ X hX).1 M q) s S hD
    have hg0 : g 0 = fun _ => 1 := by funext x; simp [g, TaylorSeries.powTrunc, TaylorSeries.value_one]
    have hbase := (hincjets t ht hnext idx word hw z hz hb s hs hxs terms S hS hxS l hsub).2
    have hfj : SubJetBound f ((A.test idx).input z) word Av := by
      have hh := subJetBound_scalar_mul hU
        (BandExpansion.backgroundIncrement_room_smooth hnext s S kids l hsub) hxU (τ.background l : ℂ) hbase
      simpa only [f, X, Av, TaylorSeries.value_smul] using hh
    have hbd : ∀ q, SubJetBound (fun x => g q x * f x - g (q + 1) x)
        ((A.test idx).input z) word (Dt * Real.exp (-alpha * u)) := by
      intro q
      refine (htaylor idx word hw z hz hb hrt s hs hxs terms S hS hxS hD q).mono ?_
      apply mul_le_mul_of_nonneg_left _ hDt
      apply Real.exp_le_exp.mpr
      have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
      dsimp [alpha]
      push_cast
      nlinarith
    have hjp := subJetBound_exponentialTaylor_of_boundary g hU hf hg hg0 hxU (Finset.le_sup hw)
      hAv (mul_nonneg hDt (Real.exp_nonneg _)) hfj hbd N
    have heq : (fun x => exponentialTaylor N (f x) -
        ∑ q ∈ Finset.range N, ((q.factorial : ℂ)⁻¹) * g q x) =
        fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.exponentialPolynomial N X) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.expTrunc M X) := by
      funext x
      rw [TaylorSeries.exponentialPolynomial_value, TaylorSeries.expTrunc_value_padded _ _ M X hpos N hN]
    rw [heq] at hjp
    have hpol := happrox t ht hnext idx word hw z hz hb hrp s hs hxs terms S hS hxS l hsub
    let P := TaylorSeries.exponentialPolynomial N X
    have hPs := nonterminalDeepSeries_smooth hnext kids _ P
      (TaylorSeries.exponentialPolynomial_factorsWithin _ X hX N) s S hD
    have hTs := nonterminalDeepSeries_smooth hnext kids _ (TaylorSeries.expTrunc M X)
      ((TaylorSeries.factorsWithin_exponential _ X hX).2.2 M) s S hD
    have hi := (hactual idx t.sign t.band hnext l s S.room z hs hS hxs
      (((S.mem_domain _).mp hxS).1) hz hb.2).1
    have hes : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => Complex.exp ((τ.background l : ℂ) * backgroundRoomIncrement hnext l s S.room x)) U :=
      (contDiffOn_const.mul (hi.mono fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)).cexp
    have hh := subJetBound_add hU (hes.sub hPs) (hPs.sub hTs) hxU hpol hjp
    have hcancel : (fun x => Complex.exp ((τ.background l : ℂ) * backgroundRoomIncrement hnext l s S.room x) -
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P +
        (TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.expTrunc M X))) =
        fun x => Complex.exp ((τ.background l : ℂ) * backgroundRoomIncrement hnext l s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.expTrunc M X) := by
      funext x
      ring
    rw [hcancel] at hh
    refine hh.mono ?_
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hexp : Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) * u) ≤
        Real.exp (-alpha * u) := by
      apply Real.exp_le_exp.mpr
      dsimp [alpha]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hexp hDp
    change _ ≤ (Dp + Da + Cp * Dt) * Real.exp (-alpha * u)
    nlinarith

end Hilbert16.ExponentialMonomial
