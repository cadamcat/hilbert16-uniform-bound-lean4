import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LayerPlanLaws
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.RawBoundsTransport
/-! # Raw bounds that retain a specified source precision

Combining the scale, growth, transition and source estimates raises
the constant and concatenates the thresholds. The resulting raw
bounds keep the precision of the chosen source decomposition.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:42–77,455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

open private eventuallyInThreshold_and from Hilbert16.OneRateLayers.Pending.RawBoundsPlanned

/-- Assemble the raw estimates with their exact transition cuts and source precision. -/
theorem exists_rawPacketBounds_planned_atLabelRates {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain)
    (tr : ∀ t ∈ R.transitions, PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget)
    (hscale : EventuallyInThreshold T fun _ H =>
      (∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i sign (j : Fin m) (h : 0 < j.val) z,
        z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hgrowth : EventuallyInThreshold T fun K H =>
      (∀ i sign (j : Fin m) (α : Space j.val),
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re +
              K * (T.test i).path.enteringExceptional j) ∧
      (∀ i sign (j : Fin m) (α : Space j.val),
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i a, (T.test i).geometry.commonStart < a →
        (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), H.Ready (T.test i).path u) →
        ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), RawSafeColumn (E i) H K u)
    (htransition : EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ R.transitions), ∃ U : UniformTransition T E t H K, U.truncation = tr t ht)
    (precision : ℝ) (rate : Bool × PacketLabel m → ℝ)
    (hsources : EventuallyInThreshold T fun K H =>
      ∃ source : RawSourceBounds T E H K norm, source.sourcePrecision = precision ∧
        ∀ i sign j α hα word hw direction q,
          let s := (source.sources i sign j α hα word hw direction).source q
          rate (sign, ⟨j.castSucc, α⟩) ≤ s.precision ∧ rate (sign, ⟨j.castSucc, α⟩) ≤ s.costLower)
    (Q : ℝ → RateThreshold m → Prop) (hQ : EventuallyInThreshold T Q) :
    ∃ B : RawPacketBounds T E, (∀ t ht, (B.transition t ht).truncation = tr t ht) ∧
      B.sourcePrecision = precision ∧ Q B.constant B.threshold ∧
      ∀ i sign j α hα word hw direction q,
        let s := (B.sources i sign j α hα word hw direction).source q
        rate (sign, ⟨j.castSucc, α⟩) ≤ s.precision ∧ rate (sign, ⟨j.castSucc, α⟩) ≤ s.costLower := by
  -- Combine the five eventual statements into one, at a single constant and single threshold.
  have h1 := eventuallyInThreshold_and T hscale hgrowth
  have h2 := eventuallyInThreshold_and T htransition hsources
  have h3 := eventuallyInThreshold_and T h1 h2
  have hall := eventuallyInThreshold_and T h3 hQ
  obtain ⟨K₀, H₀, hH₀, hAll⟩ := hall
  -- Raise the constant so that it is positive; the threshold is kept.
  let K : ℝ := max 1 K₀
  have hKge : K₀ ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hHsub : ∀ e ∈ H₀.comparisons, e ∈ H₀.comparisons := fun _ he => he
  obtain ⟨⟨⟨hscaleK, hgrowthK⟩, ⟨htransK, hsrcK⟩⟩, hQK⟩ := hAll K H₀ hKge hHsub
  obtain ⟨S, hprecision, hmeasured⟩ := hsrcK
  -- Every retained comparison is a comparison of the family's threshold.
  have hdiv : ∀ i e, e ∈ H₀.comparisons →
      Tendsto (e.1.eval (T.test i).path) atTop atTop := by
    intro i e he
    obtain ⟨t, ht, hte⟩ := hH₀ e he
    rw [hte]
    exact T.comparisons_diverge i t ht
  refine
    ⟨{ constant := K
       constant_positive := hKpos
       threshold := H₀
       threshold_expressions := hH₀
       comparisons_diverge := hdiv
       scale_large := hscaleK.1
       scale_large_entering := hscaleK.2
       raw_growth := hgrowthK.1
       side_growth := hgrowthK.2.1
       raw_safe := hgrowthK.2.2
       transition := fun t ht => (htransK t ht).choose
       normalization := norm
       sourceCount := S.sourceCount
       sourcePrecision := S.sourcePrecision
       sourcePrecision_positive := S.sourcePrecision_positive
       sources := S.sources
       source_cutoff := S.source_cutoff
       source_count := S.source_count
       source_precision := S.source_precision
       source_prefactor := S.source_prefactor
       source_cost_lower := S.source_cost_lower
       sourceLossEvent := S.sourceLossEvent }, ?_, hprecision, hQK, hmeasured⟩
  · intro t ht
    simpa using (htransK t ht).choose_spec

/-- Assemble the raw estimates using the same precision at each label. -/
theorem exists_rawPacketBounds_planned_with_precision {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain)
    (tr : ∀ t ∈ R.transitions, PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget)
    (hscale : EventuallyInThreshold T fun _ H =>
      (∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i sign (j : Fin m) (h : 0 < j.val) z,
        z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hgrowth : EventuallyInThreshold T fun K H =>
      (∀ i sign (j : Fin m) (α : Space j.val),
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re +
              K * (T.test i).path.enteringExceptional j) ∧
      (∀ i sign (j : Fin m) (α : Space j.val),
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i a, (T.test i).geometry.commonStart < a →
        (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), H.Ready (T.test i).path u) →
        ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), RawSafeColumn (E i) H K u)
    (htransition : EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ R.transitions), ∃ U : UniformTransition T E t H K, U.truncation = tr t ht)
    (precision : ℝ)
    (hsources : EventuallyInThreshold T fun K H =>
      ∃ source : RawSourceBounds T E H K norm, source.sourcePrecision = precision)
    (Q : ℝ → RateThreshold m → Prop) (hQ : EventuallyInThreshold T Q) :
    ∃ B : RawPacketBounds T E, (∀ t ht, (B.transition t ht).truncation = tr t ht) ∧
      B.sourcePrecision = precision ∧ Q B.constant B.threshold := by
  have sources : EventuallyInThreshold T (fun K H =>
      ∃ source : RawSourceBounds T E H K norm, source.sourcePrecision = precision ∧
        ∀ i sign j α hα word hw direction q,
          let s := (source.sources i sign j α hα word hw direction).source q
          precision ≤ s.precision ∧ precision ≤ s.costLower) := by
    apply eventuallyInThreshold_mono hsources
    rintro _ _ ⟨source, eq⟩
    refine ⟨source, eq, fun i sign j α hα word hw direction q => ?_⟩
    rw [← eq]
    exact ⟨source.source_precision i sign j α hα word hw direction q,
      source.source_cost_lower i sign j α hα word hw direction q⟩
  obtain ⟨B, cuts, hrate, paid, _⟩ := exists_rawPacketBounds_planned_atLabelRates T E norm tr
    hscale hgrowth htransition precision (fun _ => precision) sources Q hQ
  exact ⟨B, cuts, hrate, paid⟩

open private requestedMainLabel_unweaken rawSafeColumn_unweaken uniformTransition_unweaken
  formulaEvaluation_ofSubset
  formulaEvaluation_unweaken sourceDecomposition_unweaken lossDomain_unweaken
  from Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.RawBoundsTransport

/-- At identical column demands, transporting the raw bounds preserves their source precision. -/
theorem rawPacketBounds_unweaken_atLabelRates
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {Q P : PacketRequest m n k b} {ι : Type}
    (h : Q.Refines P) (htaylor : Q.taylorOrder = P.taylorOrder)
    (hlabels : Q.labels = P.labels) (hwords : Q.derivatives = P.derivatives)
    (htransitions : Q.transitions = P.transitions)
    (hnormalizations : Q.normalizations = P.normalizations)
    (hinterval : Q.safeIntervalLength = P.safeIntervalLength)
    (hcollar : Q.collarWindowConstant = P.collarWindowConstant)
    (hback : Q.backstep = P.backstep)
    (huses : Q.domainUses = P.domainUses)
    (T : ControlledPacketTests F b P ι)
    (E : ∀ i, PacketEvaluation core (T.test i))
    (bounds : RawPacketBounds (T.weaken h htaylor) (fun i => (E i).weaken h))
    (rate : Bool × PacketLabel m → ℝ)
    (measured : ∀ i sign j α hα word hw direction q,
      let s := (bounds.sources i sign j α hα word hw direction).source q
      rate (sign, ⟨j.castSucc, α⟩) ≤ s.precision ∧ rate (sign, ⟨j.castSucc, α⟩) ≤ s.costLower) :
    ∃ result : RawPacketBounds T E,
      result.constant = bounds.constant ∧ result.threshold = bounds.threshold ∧
        result.sourcePrecision = bounds.sourcePrecision ∧
        (bounds.EveryColumn → result.EveryColumn) ∧
        (∀ t (ht : t ∈ P.transitions), (result.transition t ht).truncation =
          (bounds.transition t (by rw [htransitions]; exact ht)).truncation) ∧
        ∀ i sign j α hα word hw direction q,
          let s := (result.sources i sign j α hα word hw direction).source q
          rate (sign, ⟨j.castSucc, α⟩) ≤ s.precision ∧ rate (sign, ⟨j.castSucc, α⟩) ≤ s.costLower := by
  have hR : ∀ i, ((T.weaken h htaylor).test i).geometry.room = (T.test i).geometry.room :=
    fun i => funext fun sign => funext fun j => (T.test i).weaken_room_of_backstep h hback sign j
  have hbackstep : P.backstep ≤ Q.backstep := hback.ge
  have hLab : ∀ {sign : Bool} {α : PacketLabel m},
      P.RequestedMainLabel sign α → Q.RequestedMainLabel sign α :=
    fun asked => requestedMainLabel_unweaken hlabels huses asked
  have hDer : ∀ w, w ∈ P.derivatives → w ∈ Q.derivatives := fun w hw => by
    rw [hwords]; exact hw
  have hTrn : ∀ t, t ∈ P.transitions → t ∈ Q.transitions := fun t ht => by
    rw [htransitions]; exact ht
  have hNrm : ∀ r, r ∈ P.normalizations → r ∈ Q.normalizations := fun r hr => by
    rw [hnormalizations]; exact hr
  refine ⟨{ constant := bounds.constant
            constant_positive := bounds.constant_positive
            threshold := bounds.threshold
            threshold_expressions := bounds.threshold_expressions
            comparisons_diverge := bounds.comparisons_diverge
            scale_large := fun i sign j z hz hr =>
              bounds.scale_large i sign j z (by rw [hR i]; exact hz) hr
            scale_large_entering := fun i sign j hj z hcz hdz hr =>
              bounds.scale_large_entering i sign j hj z (by rw [hR i]; exact hcz)
                (by rw [hR i]; exact hdz) hr
            raw_growth := fun i sign j α hα word hw z hz admitted hH =>
              bounds.raw_growth i sign j α (hLab hα) word (hDer _ hw) z
                (by rw [hR i]; exact hz) admitted hH
            side_growth := fun i sign j α hα word hw z hz admitted hH =>
              bounds.side_growth i sign j α (hLab hα) word (hDer _ hw) z
                (by rw [hR i]; exact hz) admitted hH
            raw_safe := fun i a ha hready => by
              have hready' : ∀ u ∈ Set.Icc a (a + Q.safeIntervalLength),
                  bounds.threshold.Ready (T.test i).path u := by
                rw [hinterval]; exact hready
              obtain ⟨u, hu, hS⟩ := bounds.raw_safe i a
                (by
                  change ((T.test i).weaken h).geometry.commonStart < a
                  rw [(T.test i).weaken_commonStart_of_backstep h hback]; exact ha) hready'
              exact ⟨u, by rw [← hinterval]; exact hu,
                rawSafeColumn_unweaken (T := T.test i) (E := E i) h hlabels huses hwords hcollar hback hS⟩
            transition := fun t ht =>
              uniformTransition_unweaken (A := T) (E := E) h htaylor hwords hback
                (bounds.transition t (hTrn _ ht))
            normalization := fun i sign r hr =>
              formulaEvaluation_ofSubset (formulaEvaluation_unweaken (E := E i) h hback
                (bounds.normalization i sign r (hNrm _ hr))) (fun z hz => by rw [hR i]; exact hz)
            sourceCount := bounds.sourceCount
            sourcePrecision := bounds.sourcePrecision
            sourcePrecision_positive := bounds.sourcePrecision_positive
            sources := fun i sign j α hα word hw direction =>
              sourceDecomposition_unweaken (E := E i) h hback hlabels huses
                (bounds.sources i sign j α (hLab hα) word (hDer _ hw) direction)
            source_cutoff := fun i sign j α hα word hw direction q =>
              bounds.source_cutoff i sign j α (hLab hα) word (hDer _ hw) direction q
            source_count := fun i sign j α hα word hw direction =>
              bounds.source_count i sign j α (hLab hα) word (hDer _ hw) direction
            source_precision := fun i sign j α hα word hw direction q =>
              bounds.source_precision i sign j α (hLab hα) word (hDer _ hw) direction q
            source_prefactor := fun i sign j α hα word hw direction q =>
              bounds.source_prefactor i sign j α (hLab hα) word (hDer _ hw) direction q
            source_cost_lower := fun i sign j α hα word hw direction q =>
              bounds.source_cost_lower i sign j α (hLab hα) word (hDer _ hw) direction q
            sourceLossEvent := by
              intro epsilon hepsilon
              obtain ⟨K₀, H₀, hH₀, htail⟩ := bounds.sourceLossEvent epsilon hepsilon
              refine ⟨K₀, H₀, hH₀, ?_⟩
              intro K H hK hH
              obtain ⟨hK0, hnum⟩ := htail K H hK hH
              refine ⟨hK0, ?_⟩
              intro hbase
              have N := hnum hbase
              exact {
                cost_large := fun i sign j α hα word hw direction q z hz hr hv =>
                  N.cost_large i sign j α (hLab hα) word (hDer _ hw) direction q z (by first | (rw [hR i]; exact hz) | exact hz) hr hv
                raw_loss := fun i sign j α hα word hw direction q z hz hr hv sign' α' hmem
                    word' hword' hzE =>
                  N.raw_loss i sign j α (hLab hα) word (hDer _ hw) direction q z (by first | (rw [hR i]; exact hz) | exact hz) hr hv
                    sign' α' (hLab hmem) word' (hDer _ hword')
                    ((congrArg (fun D => z ∈ D) (lossDomain_unweaken (E i) h hback sign' α')).mpr hzE)
                rule_loss := fun i sign j α hα word hw direction q z hz hr hv c r hr' hd hl cos hc
                    hmech word' hword' =>
                  N.rule_loss i sign j α (hLab hα) word (hDer _ hw) direction q z (by first | (rw [hR i]; exact hz) | exact hz) hr hv
                    c r hr' hd hl cos hc hmech word' (hDer _ hword')
                normalization_loss := fun i sign j α hα word hw direction q z hz hr hv r hr'
                    hrb word' hword' =>
                  N.normalization_loss i sign j α (hLab hα) word (hDer _ hw) direction q z
                    (by first | (rw [hR i]; exact hz) | exact hz) hr hv r (hNrm _ hr') hrb word' (hDer _ hword')
                scale_loss := fun i sign j α hα word hw direction q z hz hr hv sign' j' l hjl hz' =>
                  N.scale_loss i sign j α (hLab hα) word (hDer _ hw) direction q z (by first | (rw [hR i]; exact hz) | exact hz) hr hv
                    sign' j' l hjl (by first | (rw [hR i]; exact hz') | exact hz') } }, rfl, rfl, rfl, ?_,
    fun _ _ => rfl,
    fun i sign j α hα word hw direction q => measured i sign j α (hLab hα) word (hDer _ hw) direction q⟩
  intro hB
  unfold RawPacketBounds.EveryColumn at hB ⊢
  intro i u hu hr
  exact rawSafeColumn_unweaken (T := T.test i) (E := E i) h hlabels huses hwords hcollar hback
    (hB i u hu hr)

/-- At identical column demands, the common source precision is preserved. -/
theorem rawPacketBounds_unweaken_truncation_with_precision
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {Q P : PacketRequest m n k b} {ι : Type}
    (h : Q.Refines P) (htaylor : Q.taylorOrder = P.taylorOrder)
    (hlabels : Q.labels = P.labels) (hwords : Q.derivatives = P.derivatives)
    (htransitions : Q.transitions = P.transitions)
    (hnormalizations : Q.normalizations = P.normalizations)
    (hinterval : Q.safeIntervalLength = P.safeIntervalLength)
    (hcollar : Q.collarWindowConstant = P.collarWindowConstant)
    (hback : Q.backstep = P.backstep)
    (huses : Q.domainUses = P.domainUses)
    (T : ControlledPacketTests F b P ι)
    (E : ∀ i, PacketEvaluation core (T.test i))
    (bounds : RawPacketBounds (T.weaken h htaylor) (fun i => (E i).weaken h)) :
    ∃ result : RawPacketBounds T E,
      result.constant = bounds.constant ∧ result.threshold = bounds.threshold ∧
        result.sourcePrecision = bounds.sourcePrecision ∧
        (bounds.EveryColumn → result.EveryColumn) ∧
        ∀ t (ht : t ∈ P.transitions), (result.transition t ht).truncation =
          (bounds.transition t (by rw [htransitions]; exact ht)).truncation := by
  obtain ⟨B, hconstant, hthreshold, hprecision, every, cuts, _⟩ :=
    rawPacketBounds_unweaken_atLabelRates h htaylor hlabels hwords htransitions hnormalizations
      hinterval hcollar hback huses T E bounds (fun _ => bounds.sourcePrecision)
      (fun i sign j α hα word hw direction q =>
        ⟨bounds.source_precision i sign j α hα word hw direction q,
          bounds.source_cost_lower i sign j α hα word hw direction q⟩)
  exact ⟨B, hconstant, hthreshold, hprecision, every, cuts⟩

#print axioms exists_rawPacketBounds_planned_atLabelRates
#print axioms rawPacketBounds_unweaken_atLabelRates
#print axioms exists_rawPacketBounds_planned_with_precision
#print axioms rawPacketBounds_unweaken_truncation_with_precision

end Hilbert16.OneRateLayers
