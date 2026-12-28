import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateArgumentUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateFactorCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CountedPowerBoundaries
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PolynomialPerturbation
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateCutoffStep
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateDifferenceTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleJetUniform
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Uniform dependent rate steps above the paid coefficient loss -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One common threshold and constant turn an argument approximation into
a dependent rate approximation. The same paid source count bounds both
formal arguments and all original power boundaries. A high analytic Taylor
order changes only constants and never the side requirement. -/
theorem activeRateDifference_step_uniform_of_argument_error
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
    (l : Fin m) (hl : BandExpansion.ActiveRate F τ l) (hfree : l ∉ Set.range F.freeNode)
    (eta : ℝ) (heta : 0 < eta)
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (alpha epsilon etaW etaS De : ℝ) (halpha : 0 ≤ alpha)
    (heps : 0 < epsilon) (hW : 0 < etaW) (hS : 0 < etaS) (hDe : 0 ≤ De)
    (hpaid : alpha ≤ M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon - etaW) :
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
        let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
        SubJetBound (fun x => s.translationExponent S.room l x -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rateArgument F Kd M l))
          ((A.test idx).input z) word (De * Real.exp (-alpha * u)) →
        SubJetBound (fun x => s.scaleValue l x - S.room.scaleValue l x -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rateDifference F Kd M l))
          ((A.test idx).input z) word (D * Real.exp (-(alpha - etaS) * u)) := by
  intro Kd
  let X := BandExpansion.rateArgument F Kd M l
  obtain ⟨Ha, Av, hAv, hHa, harg⟩ := activeRateArgument_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound l hl hfree eta heta hM hside
  have hcount := BandExpansion.activeRate_boundary_factor_count_le F Kd M τ N0 hbound hparent l hl hfree
  obtain ⟨Hb, Db, hDb, hHb, hboundary⟩ := nonterminalPowerBoundaries_of_factor_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext X
    (BandExpansion.rateArgument_positive F Kd M l)
    (BandExpansion.rateArgument_scaleProducts F Kd M l hl.later_than_band)
    (BandExpansion.rateArgument_factorsWithin_deep F Kd M l _)
    M τ.factors.length (2 * N0 + 1) hcount eta epsilon etaW heta heps hW hside
  have hjl : t.band < l := hl.later_than_band
  obtain ⟨Ht, hHt, hactual⟩ := rateDifference_taylor_uniformOrder A E B t.sign t.band l hjl hfree
  obtain ⟨N, Dt, hN, _, hDt, htaylor⟩ := hactual alpha (TaylorSeries.taylorDegree M X + 1)
  obtain ⟨Hs, Ds, hDs, hHs, hscale⟩ := currentRoom_scale_fringe_subJetBound A E B etaS hS
  let r := R.derivatives.sup List.length
  let Cp := ∑ a ∈ Finset.range N, ‖((a.factorial : ℂ)⁻¹)‖ * powerPerturbationConst r (Av + De) a
  let Cb := ∑ a ∈ Finset.range N, ‖((a.factorial : ℂ)⁻¹)‖ * powerBoundaryConst r Av a
  have hCp : 0 ≤ Cp := Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
    (powerPerturbationConst_nonneg r (add_nonneg hAv hDe) a)
  have hCb : 0 ≤ Cb := Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
    (powerBoundaryConst_nonneg r hAv a)
  have hDs0 : 0 ≤ Ds := zero_le_one.trans hDs
  let D := Dt + (2 : ℝ) ^ r * Ds * (Cp * De + Cb * Db)
  let H : RateThreshold m := ⟨(Ha.comparisons ++ Hb.comparisons) ++ (Ht.comparisons ++ Hs.comparisons)⟩
  refine ⟨H, D, by dsimp [D]; positivity, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHa e he
      · exact hHb e he
    · rcases List.mem_append.mp he with he | he
      · exact hHt e he
      · exact hHs e he
  · intro idx word hw z hz hb hr s hs hxs terms S hSlift hxS hD u herr
    have hra : Ha.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_append_left _ he))
    have hrb : Hb.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_append_right _ he))
    have hrt : Ht.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_right _ (List.mem_append_left _ he))
    have hrs : Hs.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_right _ (List.mem_append_right _ he))
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have he1 : Real.exp (-alpha * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have ha := harg idx word hw z hz hb hra s hs hxs terms S hSlift hxS hD
    have hbd : ∀ a : ℕ, SubJetBound (fun x =>
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.powTrunc M X a) *
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) X -
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.powTrunc M X (a + 1)))
        ((A.test idx).input z) word (Db * Real.exp (-alpha * u)) := by
      intro a
      refine (hboundary idx word hw z hz hb hrb s hs hxs terms S hSlift hxS hD a).mono ?_
      apply mul_le_mul_of_nonneg_left _ hDb
      apply Real.exp_le_exp.mpr
      have hc : alpha ≤ M - ((2 * N0 + 1 : ℕ) : ℝ) * eta +
          (τ.factors.length : ℝ) * eta - epsilon - etaW := by
        push_cast
        nlinarith [hpaid]
      nlinarith [mul_le_mul_of_nonneg_right hc hu]
    let next : Fin m := ⟨t.band.val + 1, hnext⟩
    have hjN : t.band ≤ next := by rw [Fin.le_def]; dsimp [next]; omega
    have hNl : next ≤ l := hjl
    have hzN := (SourceAlgebra.fringe_subset_next_belowSide (A.test idx).geometry hnext hz).1
    have hsjet := hscale idx t.sign t.band word (h_src.2.2.1 hw) z hz hb.2 hrs
      next hjN hzN S.room hSlift (((S.mem_domain _).mp hxS).1) l hNl
    have htjet := htaylor hnext idx z hz hb.2 hrt s hs hxs S.room hSlift
      (((S.mem_domain _).mp hxS).1) word (h_src.2.2.1 hw)
    have hstep := rateDifference_cutoff_subJetBound_step hnext Kd
      (displayedTerms C γ t.sign t.band t.prefixValues) M l hjl hfree s S hD ⟨hxs, hxS⟩
      (Finset.le_sup hw) N hN Av De (De * Real.exp (-alpha * u)) (Db * Real.exp (-alpha * u))
      (Ds * Real.exp (etaS * u)) (Dt * Real.exp (-alpha * u)) hAv hDe
      (by positivity) (by positivity) (mul_le_of_le_one_right hDe he1) ha herr hbd hsjet htjet
    refine hstep.mono ?_
    change Dt * Real.exp (-alpha * u) + (2 : ℝ) ^ r * (Ds * Real.exp (etaS * u)) *
      (Cp * (De * Real.exp (-alpha * u)) + Cb * (Db * Real.exp (-alpha * u))) ≤ _
    have he : Real.exp (-alpha * u) ≤ Real.exp (-(alpha - etaS) * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp : Real.exp (etaS * u) * Real.exp (-alpha * u) =
        Real.exp (-(alpha - etaS) * u) := by rw [← Real.exp_add]; congr 1; ring
    calc
      _ = Dt * Real.exp (-alpha * u) + (2 : ℝ) ^ r * Ds * (Cp * De + Cb * Db) *
          (Real.exp (etaS * u) * Real.exp (-alpha * u)) := by ring
      _ ≤ D * Real.exp (-(alpha - etaS) * u) := by
        rw [hexp]
        dsimp [D]
        nlinarith [mul_le_mul_of_nonneg_left he hDt]

end Hilbert16.ExponentialMonomial
