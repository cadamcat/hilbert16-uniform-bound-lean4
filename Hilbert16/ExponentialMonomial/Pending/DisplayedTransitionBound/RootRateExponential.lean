import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CountedPowerBoundaries
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PolynomialArgumentError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PolynomialPerturbation
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveExponentialTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryAlgebra
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgumentUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateErrorUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateFactorCount
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual root rate exponential at the original positive cutoff -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The root later-rate exponential is approximated by its original finite
series at the same paid source count as the descending rate differences.
The parent raw factor allowance remains reserved. A higher analytic Taylor
order changes constants only; all members and matching rooms share them. -/
theorem rootRateExponential_uniform_of_source_count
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
    (epsilon : ℝ) (heps : 0 < epsilon)
    (hgap : epsilon < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta) :
    let Kd := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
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
        deepChildFactorSet Kd (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x => Complex.exp
          (positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (TaylorSeries.expTrunc M (BandExpansion.rootRateArgument F Kd M τ)))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro Kd
  let X := BandExpansion.rootRateArgument F Kd M τ
  let G := M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta
  let alpha := G - epsilon
  have halpha : 0 ≤ alpha := by dsimp [alpha, G]; linarith
  have hcost : 0 ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
    have hp : (τ.factors.length : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hparent
    apply mul_nonneg _ heta.le
    linarith [show (0 : ℝ) ≤ (N0 : ℝ) from Nat.cast_nonneg N0]
  have hM0 : 0 < M := hcost.trans_lt hM
  have hX := BandExpansion.rootRateArgument_factorsWithin_deep F Kd M τ
    (displayedTerms C γ t.sign t.band t.prefixValues)
  have hpos := BandExpansion.rootRateArgument_positive F Kd M τ
  obtain ⟨Hv, Av, hAv, hHv, hvalue⟩ := rootRateArgument_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound eta heta hM hside
  obtain ⟨He, De, hDe, hHe, herror⟩ := rootRateArgument_error_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound eta heta hM hdepth hside
    (epsilon / 2) (by linarith) (by dsimp [G] at *; linarith)
  obtain ⟨Hb, Db, hDb, hHb, hboundary⟩ := nonterminalPowerBoundaries_of_factor_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext X hpos
    (BandExpansion.rootRateArgument_scaleProducts F Kd M τ) hX M τ.factors.length (2 * N0 + 1)
    (BandExpansion.rootRate_boundary_factor_count_le F Kd M τ N0 hparent hbound hM0)
    eta (epsilon / 8) (epsilon / 8) heta (by linarith) (by linarith) hside
  obtain ⟨Ht, hHt, hactual⟩ := positiveRoomMultiplier_taylor_uniformOrder
    A E B t.sign t.band (BandExpansion.rateOnlyTerm τ)
  obtain ⟨N, Dt, hN, _, hDt, htaylor⟩ := hactual alpha (TaylorSeries.taylorDegree M X + 1)
  let r := R.derivatives.sup List.length
  let Cp := ∑ a ∈ Finset.range N, ‖((a.factorial : ℂ)⁻¹)‖ * powerPerturbationConst r (Av + De) a
  let Cb := ∑ a ∈ Finset.range N, ‖((a.factorial : ℂ)⁻¹)‖ * powerBoundaryConst r Av a
  have hCp : 0 ≤ Cp := Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
    (powerPerturbationConst_nonneg r (add_nonneg hAv hDe) a)
  have hCb : 0 ≤ Cb := Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
    (powerBoundaryConst_nonneg r hAv a)
  let D := Dt + Cp * De + Cb * Db
  let H : RateThreshold m := ⟨(Hv.comparisons ++ He.comparisons) ++ (Hb.comparisons ++ Ht.comparisons)⟩
  refine ⟨H, D, by dsimp [D]; positivity, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHv e he
      · exact hHe e he
    · rcases List.mem_append.mp he with he | he
      · exact hHb e he
      · exact hHt e he
  · intro idx word hw z hz hb hr s hs hxs terms S hSlift hxS hD
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hrv : Hv.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_append_left _ he))
    have hre : He.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_append_right _ he))
    have hrb : Hb.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_right _ (List.mem_append_left _ he))
    have hrt : Ht.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_right _ (List.mem_append_right _ he))
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    let f := positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room
    let g := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) X
    let p := fun a x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.powTrunc M X a)
    let L := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.expTrunc M X)
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
      (positiveRoomExponent_smooth hnext (BandExpansion.rateOnlyTerm τ) s S.room).mono
        (fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := nonterminalDeepSeries_smooth hnext Kd _ X hX s S hD
    have hp : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (p a) U := fun a =>
      nonterminalDeepSeries_smooth hnext Kd _ _
        ((TaylorSeries.factorsWithin_exponential _ X hX).1 M a) s S hD
    have hL : ContDiffOn ℝ (⊤ : ℕ∞) L U := nonterminalDeepSeries_smooth hnext Kd _ _
      ((TaylorSeries.factorsWithin_exponential _ X hX).2.2 M) s S hD
    have hp0 : p 0 = fun _ => 1 := by funext x; simp [p, TaylorSeries.powTrunc, TaylorSeries.value_one]
    have herr : SubJetBound (fun x => f x - g x) ((A.test idx).input z) word
        (De * Real.exp (-alpha * u)) := by
      refine (herror idx word hw z hz hb hre s hs hxs terms S hSlift hxS hD).mono ?_
      apply mul_le_mul_of_nonneg_left _ hDe
      apply Real.exp_le_exp.mpr
      dsimp [alpha, G]
      nlinarith
    have hbd : ∀ a, SubJetBound (fun x => p a x * g x - p (a + 1) x)
        ((A.test idx).input z) word (Db * Real.exp (-alpha * u)) := by
      intro a
      refine (hboundary idx word hw z hz hb hrb s hs hxs terms S hSlift hxS hD a).mono ?_
      apply mul_le_mul_of_nonneg_left _ hDb
      apply Real.exp_le_exp.mpr
      dsimp [alpha, G]
      push_cast
      nlinarith
    have he1 : Real.exp (-alpha * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpoly := subJetBound_exponentialTaylor_cutoff_of_argument_error p hU hf hg hp hp0 hxU
      (Finset.le_sup hw) hAv hDe (mul_nonneg hDe (Real.exp_nonneg _))
      (mul_nonneg hDb (Real.exp_nonneg _)) (mul_le_of_le_one_right hDe he1)
      (hvalue idx word hw z hz hb hrv s hs hxs terms S hSlift hxS hD) herr hbd N
    have heq : (fun x => exponentialTaylor N (f x) -
        ∑ a ∈ Finset.range N, ((a.factorial : ℂ)⁻¹) * p a x) =
        fun x => exponentialTaylor N (f x) - L x := by
      funext x
      rw [show L x = ∑ a ∈ Finset.range N, ((a.factorial : ℂ)⁻¹) * p a x from
        TaylorSeries.expTrunc_value_padded (S.valuation x) (s.scaleValue t.band x) M X hpos N hN]
    rw [heq] at hpoly
    have htjet := htaylor hnext idx z hz hb.2 hrt s hs hxs S.room hSlift
      (((S.mem_domain _).mp hxS).1) word (h_src.2.2.1 hw)
    have hh := subJetBound_add hU (hf.cexp.sub (exponentialTaylor_smooth hf N))
      ((exponentialTaylor_smooth hf N).sub hL) hxU htjet hpoly
    have hcancel : (fun x => (Complex.exp (f x) - exponentialTaylor N (f x)) +
        (exponentialTaylor N (f x) - L x)) = fun x => Complex.exp (f x) - L x := by funext x; ring
    rw [hcancel] at hh
    exact hh.mono (le_of_eq (by dsimp [D, Cp, Cb]; ring))

end Hilbert16.ExponentialMonomial
