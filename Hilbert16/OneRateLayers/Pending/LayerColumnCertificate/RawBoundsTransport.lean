import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
/-! # Transport of raw bounds across identical finite column demands -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- Weakening the requested demands at the same backstep leaves the domain of an atom
unchanged. -/
private theorem packetAtom_domain_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (a : PacketAtom C) :
    a.domain (E.weaken h) = a.domain E := by
  cases a with
  | background sign j l =>
    show ((T.weaken h).geometry.room sign j).domain = (T.geometry.room sign j).domain
    rw [T.weaken_room_of_backstep h hB]
  | logarithm sign j l =>
    show ((T.weaken h).geometry.room sign j).domain = (T.geometry.room sign j).domain
    rw [T.weaken_room_of_backstep h hB]
  | _ => rfl

/-- Weakening the requested demands leaves the lift of an atom's evaluation unchanged. -/
private theorem packetAtom_evaluation_lift_unweaken {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O) (a : PacketAtom C) :
    (a.evaluation (E.weaken h)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

/-- Weakening the requested demands at the same backstep leaves the region of a source mechanism
unchanged. -/
private theorem sourceMechanism_region_weaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {j : Fin m} (E : PacketEvaluation C T) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (sign : Bool) (μ : SourceMechanism C j) :
    μ.region (E.weaken h) sign = μ.region E sign := by
  cases μ with
  | join i _ =>
    show ((T.weaken h).geometry.room sign i).collar = (T.geometry.room sign i).collar
    rw [T.weaken_room_of_backstep h hB]
  | cutoff => rfl

/-- Weakening the requested demands leaves the baseline cost of a source mechanism unchanged. -/
private theorem sourceMechanism_baseline_weaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {j : Fin m} (h : R.Refines O) (sign : Bool)
    (μ : SourceMechanism C j) (z : ℂ) :
    μ.baseline sign (T.weaken h) z = μ.baseline sign T z := by
  cases μ <;> rfl

/-- A formula evaluation on a weakened family is a formula evaluation on the original one. -/
private def formulaEvaluation_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (h : R.Refines O) (hB : R.backstep = O.backstep) (FE : FormulaEvaluation (E.weaken h) f D) :
    FormulaEvaluation E f D where
  atom_domains := fun a ha => by
    have hD := FE.atom_domains a ha
    rwa [packetAtom_domain_unweaken E h hB] at hD
  jet := FE.jet
  local_formula := fun z hz => by
    simpa only [packetAtom_evaluation_lift_unweaken, PacketTest.weaken_input] using
      FE.local_formula z hz

/-- Weakening the requested demands at the same backstep leaves every loss domain unchanged. -/
private theorem lossDomain_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (sign : Bool) (α : PacketLabel m) :
    (E.weaken h).lossDomain sign α = E.lossDomain sign α := by
  unfold PacketEvaluation.lossDomain
  split_ifs with hα
  · rw [T.weaken_room_of_backstep h hB]
    rfl
  · rfl

/-- A formula evaluation restricts to any smaller domain with the same jets. -/
private def formulaEvaluation_ofSubset {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O : PacketRequest m n k b}
    {T : PacketTest F n b O} {E : PacketEvaluation C T} {f : PacketFormula C} {D D' : Set ℂ}
    (FE : FormulaEvaluation E f D) (hD : D' ⊆ D) : FormulaEvaluation E f D' where
  atom_domains := fun a ha => hD.trans (FE.atom_domains a ha)
  jet := FE.jet
  local_formula := fun z hz => FE.local_formula z (hD hz)

/-- A source term on a weakened family is a source term on the original one. -/
private def packetSource_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (h : R.Refines O) (hB : R.backstep = O.backstep)
    (x : PacketSource (E.weaken h) sign j H) :
    PacketSource E sign j H where
  mechanism := x.mechanism
  value := x.value
  support := by
    have hs := x.support
    rwa [sourceMechanism_region_weaken E h hB] at hs
  cost := x.cost
  costLower := x.costLower
  costLower_positive := x.costLower_positive
  cost_comparison := fun z hz hr hv => by
    have hc := x.cost_comparison z (by first | (rw [T.weaken_room_of_backstep h hB]; exact hz) | exact hz) hr hv
    rwa [sourceMechanism_baseline_weaken] at hc
  cost_positive := fun z hz hr hv => x.cost_positive z (by first | (rw [T.weaken_room_of_backstep h hB]; exact hz) | exact hz) hr hv
  prefactor := x.prefactor
  prefactor_positive := x.prefactor_positive
  precision := x.precision
  precision_positive := x.precision_positive
  estimate := fun z hz hr => x.estimate z (by first | (rw [T.weaken_room_of_backstep h hB]; exact hz) | exact hz) hr

/-- With the same demands and a backstep no longer, the source regions of a test lie in those of
its weakening. -/
private theorem sourceRegion_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (h : R.Refines O) (hback : O.backstep ≤ R.backstep)
    (hlabels : R.labels = O.labels) (huses : R.domainUses = O.domainUses)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {a : PacketAtom C} :
    T.sourceRegion H sign j a ⊆ (T.weaken h).sourceRegion H sign j a := by
  intro z hz
  have hB := le_antisymm h.2.2.2.2.2.2.2.2.2.2.1 hback
  have own : ∀ s j r, T.ownerRegion s j r ⊆ (T.weaken h).ownerRegion s j r := by
    intro s j r
    cases r <;> simp only [PacketTest.ownerRegion, T.weaken_room_of_backstep h hB] <;> exact Set.Subset.rfl
  refine ⟨⟨own _ _ _ hz.1.1, ?_, hz.1.2.2⟩, ?_⟩
  · have h1 := hz.1.2.1
    show T.workingAnchor - R.backstep ≤ z.re
    linarith
  · have hd := hz.2
    cases a
    case raw sign α =>
      change T.MainDemandAt O sign α z at hd
      change (T.weaken h).MainDemandAt R sign α z
      have hold := PacketTest.mainDemandAt_mono own hd
      unfold PacketTest.MainDemandAt at hold ⊢
      rw [hlabels, huses]
      exact hold
    case backgroundRaw l sign α =>
      change T.BackgroundDemandAt O l sign α z at hd
      change (T.weaken h).BackgroundDemandAt R l sign α z
      have hold := PacketTest.backgroundDemandAt_mono own hd
      unfold PacketTest.BackgroundDemandAt at hold ⊢
      rw [huses]
      exact hold
    all_goals trivial

/-- A defect decomposition on a weakened family is one on the original family. -/
private def sourceDecomposition_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom C} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m} (h : R.Refines O)
    (hB : R.backstep = O.backstep)
    (hlabels : R.labels = O.labels) (huses : R.domainUses = O.domainUses)
    (x : SourceDecomposition (E.weaken h) sign j a word direction H) :
    SourceDecomposition E sign j a word direction H where
  count := x.count
  source := fun q => packetSource_unweaken h hB (x.source q)
  atom_domain := fun z hz => by
    have hD := x.atom_domain (sourceRegion_unweaken h hB.ge hlabels huses hz)
    rwa [packetAtom_domain_unweaken E h hB] at hD
  exact_sum := fun z hz => by
    have he := x.exact_sum z (sourceRegion_unweaken h hB.ge hlabels huses hz)
    cases a <;> exact he
  root_count := x.root_count

/-- A uniform transition on a weakened family is one on the original family. -/
private def uniformTransition_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b O ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hwords : R.derivatives = O.derivatives) (hB : R.backstep = O.backstep)
    (U : UniformTransition (A.weaken h htaylor) (fun i => (E i).weaken h) t H K) :
    UniformTransition A E t H K :=
  have hback : O.backstep ≤ R.backstep := hB.ge
  have hsub : ∀ i, (A.test i).admittedRegion H t.sign t.band .fringe ⊆
      ((A.weaken h htaylor).test i).admittedRegion H t.sign t.band .fringe := fun i =>
    PacketTest.admittedRegion_mono (by
      change (A.test i).ownerRegion t.sign t.band .fringe ⊆
        ((A.test i).weaken h).ownerRegion t.sign t.band .fringe
      simp only [PacketTest.ownerRegion, (A.test i).weaken_room_of_backstep h hB]
      exact Set.Subset.rfl)
      (by show (A.test i).workingAnchor - R.backstep ≤ (A.test i).workingAnchor - O.backstep
          linarith)
      (fun _ h => h)
  { truncation := U.truncation
    truncation_terms := U.truncation_terms
    evaluation := fun i => formulaEvaluation_unweaken h hB ((U.evaluation i).restrict (hsub i))
    estimate := fun i word hword z hz =>
      U.estimate i word (by rw [hwords]; exact hword) z (hsub i hz) }

/-- Two requests with the same labels and uses request the same main labels. -/
private theorem requestedMainLabel_unweaken {m n k : ℕ} {b : Space n} {R O : PacketRequest m n k b}
    (hlabels : R.labels = O.labels) (huses : R.domainUses = O.domainUses) {sign : Bool}
    {α : PacketLabel m} (asked : O.RequestedMainLabel sign α) : R.RequestedMainLabel sign α := by
  unfold PacketRequest.RequestedMainLabel at asked ⊢
  rw [hlabels, huses]
  exact asked

/-- Every admissible column of a weakened family is a safe column of the original family. -/
private theorem rawSafeColumn_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ}
    (h : R.Refines O) (hlabels : R.labels = O.labels) (huses : R.domainUses = O.domainUses)
    (hwords : R.derivatives = O.derivatives)
    (hcollar : R.collarWindowConstant = O.collarWindowConstant) (hB : R.backstep = O.backstep)
    (S : RawSafeColumn (E.weaken h) H K u) : RawSafeColumn E H K u where
  growth := fun sign j α hα word hw z hz admitted hzu hr =>
    S.growth sign j α (requestedMainLabel_unweaken hlabels huses hα) word (by rw [hwords]; exact hw) z
      (by rw [T.weaken_room_of_backstep h hB]; exact hz) admitted hzu hr
  entering := fun sign j hj α hα hs word hw z hcz hdz admitted hr hwin =>
    S.entering sign j hj α (requestedMainLabel_unweaken hlabels huses hα) hs word (by rw [hwords]; exact hw)
      z (by rw [T.weaken_room_of_backstep h hB]; exact hcz)
        (by rw [T.weaken_room_of_backstep h hB]; exact hdz) admitted hr (by rw [hcollar]; exact hwin)

/-- Raw bounds on a weakened family transport back when all finite demands and both
column controls agree, and the original backstep is no longer than the weakened one so that
its windows lie in the weakened windows. Copy the constant, threshold and numeric source data, and transport every numerical loss event. Rebuild
formula evaluations, transitions, source terms and decompositions with the same jets and values;
weakening preserves the input, path, geometry and evaluation data literally. The six equalities
transport membership proofs and the safe-interval and entering-window premises. Every-column
safety then uses the same two fields of RawSafeColumn at the unchanged threshold and constant. The transitions keep
their truncations.
Source: `03-separation.tex:91–112,159–204`; `04-calculus.tex:34–39,90–127`. -/
theorem rawPacketBounds_unweaken_truncation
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
        (bounds.EveryColumn → result.EveryColumn) ∧
        ∀ t (ht : t ∈ P.transitions), (result.transition t ht).truncation =
          (bounds.transition t (by rw [htransitions]; exact ht)).truncation := by
  have hR : ∀ i, ((T.weaken h htaylor).test i).geometry.room = (T.test i).geometry.room :=
    fun i => funext fun sign => funext fun j => (T.test i).weaken_room_of_backstep h hback sign j
  have hbackstep : P.backstep ≤ Q.backstep := hback.ge
  have hLab : ∀ {sign : Bool} {α : PacketLabel m}, P.RequestedMainLabel sign α → Q.RequestedMainLabel sign α :=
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
                    sign' j' l hjl (by first | (rw [hR i]; exact hz') | exact hz') } }, rfl, rfl, ?_,
    fun _ _ => rfl⟩
  intro hB
  unfold RawPacketBounds.EveryColumn at hB ⊢
  intro i u hu hr
  exact rawSafeColumn_unweaken (T := T.test i) (E := E i) h hlabels huses hwords hcollar hback
    (hB i u hu hr)

/-- Raw bounds on a weakened family transport back when all finite demands and both column controls agree.
Source: `03-separation.tex:91–112,159–204`; `04-calculus.tex:34–39,90–127`. -/
theorem rawPacketBounds_unweaken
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
        (bounds.EveryColumn → result.EveryColumn) := by
  obtain ⟨result, constant, threshold, every, -⟩ := rawPacketBounds_unweaken_truncation h htaylor hlabels hwords
    htransitions hnormalizations hinterval hcollar hback huses T E bounds
  exact ⟨result, constant, threshold, every⟩

end Hilbert16.OneRateLayers
