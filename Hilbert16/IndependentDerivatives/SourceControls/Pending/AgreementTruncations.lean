import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Pending.BoundsTransfer
import Hilbert16.PreparedSourceFactors.Data
import Hilbert16.PreparedSourceFactors.Pending.BoundsAgreement.FormulaCopy
import Hilbert16.PreparedSourceFactors.Pending.BoundsAgreement.SourceCopy
/-! # Transition truncations retained by agreeing bounds

Source: 04-calculus.tex:95–109,245–313,315–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PreparedSourceFactors.BoundsAgreement

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A main demand of the smaller request, on a weakening of the same test, is one of the larger
request. Source: 03-separation.tex:91–147 and 04-calculus.tex:34–39,95–109. -/
private theorem mainDemandAt_transfer {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep) (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses) {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken hW).MainDemandAt W sign α z) : (T.weaken hS).MainDemandAt S sign α z := by
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
  · exact Or.inl ⟨j, p, hα, hlabels hl, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩
  · obtain ⟨hb,hs,hl,ho,hz⟩ := hrest
    exact Or.inr ⟨v, huses v hv, hb, hs, hl, ho, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩

private theorem mainLossDemandAt_transfer {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken hW).MainLossDemandAt W sign α z) :
    (T.weaken hS).MainLossDemandAt S sign α z := by
  rcases hd with hd | ⟨ht, hl⟩
  · exact Or.inl (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hd)
  · exact Or.inr ⟨ht, hlabels hl⟩

private theorem backgroundDemandAt_transfer {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses) {l : Fin m} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (hd : (T.weaken hW).BackgroundDemandAt W l sign α z) :
    (T.weaken hS).BackgroundDemandAt S l sign α z := by
  obtain ⟨v, hv, hs, hb, hl, ho, hz⟩ := hd
  exact ⟨v, huses v hv, hs, hb, hl, ho, T.ownerRegion_weaken_mono hW hS hback _ _ _ hz⟩

/-- The window of the smaller request lies in that of the larger one when its backstep is no
larger. Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
private theorem inWindow_transfer {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    {H : RateThreshold m} {u : ℝ} (hw : (T.weaken hW).InWindow H u) :
    (T.weaken hS).InWindow H u :=
  ⟨(sub_le_sub_left hback T.workingAnchor).trans hw.1, hw.2⟩

private theorem admittedRegion_transfer {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O} (hback : W.backstep ≤ S.backstep)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {r : PacketRegion} :
    (T.weaken hW).admittedRegion H sign j r ⊆ (T.weaken hS).admittedRegion H sign j r :=
  fun _ hz => ⟨T.ownerRegion_weaken_mono hW hS hback _ _ _ hz.1, inWindow_transfer (hS := hS) (hW := hW) hback hz.2⟩

private theorem sourceRegion_transfer {Q : PacketCore Tag F n b} {S W O : PacketRequest m n k b}
    {T : PacketTest F n b O} {hS : S.Refines O} {hW : W.Refines O}
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (hback : W.backstep ≤ S.backstep) {H : RateThreshold m} {sign : Bool} {j : Fin m}
    {a : PacketAtom Q} :
    (T.weaken hW).sourceRegion H sign j a ⊆ (T.weaken hS).sourceRegion H sign j a := by
  intro z hz
  refine ⟨admittedRegion_transfer (hS := hS) (hW := hW) hback hz.1, ?_⟩
  have hd := hz.2
  cases a with
  | raw sign α => exact mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hd
  | backgroundRaw l sign α => exact backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hd
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial
/-- Agreement transports full differentiated bounds and the literal
truncations of all requested transitions in one selection.
Source: 04-calculus.tex:95–109,245–313,315–354,407–452. -/
theorem agreementBoundsWithTruncations_exists {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (hS : S.Refines O) (hW : W.Refines O)
    (htS : S.taylorOrder = O.taylorOrder) (htW : W.taylorOrder = O.taylorOrder)
    (hlabels : W.labels ⊆ S.labels) (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (htrans : ∀ t ∈ W.transitions, t ∈ S.transitions)
    (hderiv : W.derivatives ⊆ S.derivatives)
    (hnorm : W.normalizations ⊆ S.normalizations)
    (hsafe : S.safeIntervalLength ≤ W.safeIntervalLength)
    (hcollar : W.collarWindowConstant ≤ S.collarWindowConstant)
    (hB : W.backstep = S.backstep)
    (E₁ : ∀ i, PacketEvaluation Q ((A.test i).weaken hS))
    (E₂ : ∀ i, PacketEvaluation Q ((A.test i).weaken hW))
    (hagree : ∀ i, EvaluationAgreement (E₁ i) (E₂ i))
    (B : DifferentiatedPacketBounds (A.weaken hS htS) E₁) :
    ∃ B₂ : DifferentiatedPacketBounds (A.weaken hW htW) E₂,
      PreparedBoundsOutput B B₂ ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ W.transitions),
        (B₂.transition t ht).truncation = (B.transition t (htrans t ht)).truncation := by
  have hback : W.backstep ≤ S.backstep := hB.le
  have hgeomW : ∀ i, ((A.test i).weaken hW).geometry = ((A.test i).weaken hS).geometry :=
    fun i => weaken_geometry_eq_of_backstep (A.test i) hS hW hB
  have hgeomF : ∀ i, ((A.weaken hW htW).test i).geometry = ((A.weaken hS htS).test i).geometry :=
    hgeomW
  classical
  let U : UniformPacketBounds (A.weaken hW htW) E₂ :=
    { constant := B.constant
      constant_positive := B.constant_positive
      threshold := B.threshold
      threshold_expressions := by
        simpa [ControlledPacketTests.weaken] using B.threshold_expressions
      comparisons_diverge := by
        intro i e he
        simpa [ControlledPacketTests.weaken, PacketTest.weaken] using
          B.comparisons_diverge i e he
      coverage := by
        intro i z hwin
        have hc := B.coverage i z (inWindow_transfer (hS := hS) (hW := hW) hback hwin)
        refine ⟨fun sign α hd => ?_, fun v hv l hl ho hz => ?_⟩
        · have h := hc.1 sign α (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hd)
          rw [← (hagree i).domain] at h
          exact h
        · have h := hc.2 v (huses v hv) l hl ho ((A.test i).ownerRegion_weaken_mono hW hS hback _ _ _ hz)
          rw [← (hagree i).backgroundRawDomain] at h
          exact h
      raw_growth := by
        intro i sign j α word hword z hz
        have hbound := B.raw_growth i sign j α word (hderiv hword) z
          ⟨admittedRegion_transfer (hS := hS) (hW := hW) hback hz.1, mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hz.2⟩
        rw [rawJetAt (hagree i) sign ⟨j.castSucc, α⟩ word z]
        exact hbound
      side_growth := by
        intro i sign j α word hword z hz hdem
        have hbound := B.side_growth i sign j α word (hderiv hword) z
          (admittedRegion_transfer (hS := hS) (hW := hW) hback hz) (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hdem)
        rw [rawJetAt (hagree i) sign ⟨j.castSucc, α⟩ word z]
        exact hbound
      background_raw_growth := by
        intro i sign j α l hlabel word hword z hz hwin hdem
        have hbound := B.background_raw_growth i sign j α l
          (transferRequestedBackgroundLabel huses hlabel) word (hderiv hword) z (by rw [hgeomF i] at hz; exact hz)
          (inWindow_transfer (hS := hS) (hW := hW) hback hwin) (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem)
        rw [backgroundRawJetAt (hagree i) l sign ⟨j.castSucc, α⟩ word z]
        exact hbound
      background_raw_side := by
        intro i sign j α l hlabel word hword z hz hwin hdem
        have hbound := B.background_raw_side i sign j α l
          (transferRequestedBackgroundLabel huses hlabel) word (hderiv hword) z (by rw [hgeomF i] at hz; exact hz)
          (inWindow_transfer (hS := hS) (hW := hW) hback hwin) (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem)
        rw [backgroundRawJetAt (hagree i) l sign ⟨j.castSucc, α⟩ word z]
        exact hbound
      background_jets := by
        obtain ⟨K, hK⟩ := B.background_jets
        refine ⟨K, ?_⟩
        intro i sign j l word hword z hz hready
        have hzS : z ∈ (((A.weaken hS htS).test i).geometry.room sign j).belowSide := by
          simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hz
        have hreadyS : B.threshold.Ready ((A.weaken hS htS).test i).path z.re := by
          simpa [ControlledPacketTests.weaken, PacketTest.weaken] using hready
        rw [backgroundJetAt (hagree i) sign j l word z]
        exact hK i sign j l word (hderiv hword) z hzS hreadyS
      safe_columns := by
        intro i a ha hready
        have hreadyS : ∀ u ∈ Set.Icc a (a + S.safeIntervalLength),
            B.threshold.Ready ((A.weaken hS htS).test i).path u := by
          intro u hu
          apply hready u
          refine ⟨hu.1, ?_⟩
          exact le_trans hu.2 (by nlinarith [hsafe])
        obtain ⟨u, huS, D⟩ := B.safe_columns i a (by rwa [hgeomF i] at ha) hreadyS
        have huW : u ∈ Set.Icc a (a + W.safeIntervalLength) := by
          refine ⟨huS.1, ?_⟩
          exact le_trans huS.2 (by nlinarith [hsafe])
        refine ⟨u, huW, ?_⟩
        exact transferSafeColumn (hagree i) (hgeomW i) rfl hlabels huses hderiv hcollar hback D
      transition := by
        intro t ht
        let V := B.transition t (htrans t ht)
        refine
          { truncation := V.truncation
            truncation_terms := V.truncation_terms
            evaluation := fun i =>
              transferFormula
                (hagree i) (hgeomW i) rfl ((V.evaluation i).restrict (admittedRegion_transfer (hS := hS) (hW := hW) hback))
            estimate := ?_ }
        intro i word hword z hz
        change ‖(V.evaluation i).jet word z‖ ≤ _
        exact V.estimate i word (hderiv hword) z (admittedRegion_transfer (hS := hS) (hW := hW) hback hz)
      joinPrecision := B.joinPrecision
      joinPrecision_positive := B.joinPrecision_positive
      fringePrecision := B.fringePrecision
      fringePrecision_positive := B.fringePrecision_positive
      background_join := by
        intro i sign j hj l z hz hready
        have hbound := B.background_join i sign j hj l z (by rwa [hgeomF i] at hz) hready
        rw [backgroundJetAt (hagree i) sign j l [] z,
          backgroundJetAt (hagree i) sign ⟨j.val + 1, hj⟩ l [] z]
        exact hbound
      background_fringe := by
        intro i sign j hj l z hz hready
        have hbound := B.background_fringe i sign j hj l z (by rwa [hgeomF i] at hz) hready
        rw [backgroundJetAt (hagree i) sign j l [] z,
          backgroundJetAt (hagree i) sign ⟨j.val + 1, hj⟩ l [] z]
        exact hbound
      sourceCount := B.sourceCount
      sourcePrecision := B.sourcePrecision
      sourcePrecision_positive := B.sourcePrecision_positive
      sources := by
        intro i sign j a ha word hword direction
        exact transferSourceDecomposition
          (hagree i) (hgeomW i) rfl hlabels huses hback
          (B.sources i sign j a (transferRequestedSourceObject hlabels huses ha)
            word (hderiv hword) direction)
      source_count := by
        intro i sign j a ha word hword direction
        simpa [transferSourceDecomposition] using
          (B.source_count i sign j a (transferRequestedSourceObject hlabels huses ha)
            word (hderiv hword) direction)
      source_precision := by
        intro i sign j a ha word hword direction q
        simpa [transferSourceDecomposition,
          transferPacketSource] using
          (B.source_precision i sign j a (transferRequestedSourceObject hlabels huses ha)
            word (hderiv hword) direction q)
      source_prefactor := by
        intro i sign j a ha word hword direction q
        simpa [transferSourceDecomposition,
          transferPacketSource] using
          (B.source_prefactor i sign j a (transferRequestedSourceObject hlabels huses ha)
            word (hderiv hword) direction q)
      source_cost_lower := by
        intro i sign j a ha word hword direction q
        simpa [transferSourceDecomposition,
          transferPacketSource] using
          (B.source_cost_lower i sign j a (transferRequestedSourceObject hlabels huses ha)
            word (hderiv hword) direction q) }
  let mapIndex : PacketSourceIndex U → PacketSourceIndex B.toUniformPacketBounds := fun s =>
      { member := s.member
        sign := s.sign
        band := s.band
        atom := s.atom
        requested := transferRequestedSourceObject hlabels huses s.requested
        word := s.word
        word_requested := hderiv s.word_requested
        direction := s.direction
        index := s.index }
  have hmember (s : PacketSourceIndex U) : (mapIndex s).member = s.member := rfl
  have hsign (s : PacketSourceIndex U) : (mapIndex s).sign = s.sign := rfl
  have hindexBand (s : PacketSourceIndex U) : (mapIndex s).band = s.band := rfl
  have hmech (s : PacketSourceIndex U) :
      s.term.mechanism = (mapIndex s).term.mechanism := by
    simp [PacketSourceIndex.term, mapIndex, U,
      transferSourceDecomposition,
      transferPacketSource]
  have hvalue (s : PacketSourceIndex U) : s.term.value = (mapIndex s).term.value := by
    simp [PacketSourceIndex.term, mapIndex, U,
      transferSourceDecomposition,
      transferPacketSource]
  have hcost (s : PacketSourceIndex U) : s.term.cost = (mapIndex s).term.cost := by
    simp [PacketSourceIndex.term, mapIndex, U,
      transferSourceDecomposition,
      transferPacketSource]
  have hprecision (s : PacketSourceIndex U) :
      s.term.precision = (mapIndex s).term.precision := by
    simp [PacketSourceIndex.term, mapIndex, U,
      transferSourceDecomposition,
      transferPacketSource]
  have hcostLower (s : PacketSourceIndex U) :
      s.term.costLower = (mapIndex s).term.costLower := by
    simp [PacketSourceIndex.term, mapIndex, U,
      transferSourceDecomposition,
      transferPacketSource]
  have hactive (s : PacketSourceIndex U) : s.active ⊆ (mapIndex s).active := by
    intro z hz
    refine ⟨sourceRegion_transfer (hS := hS) (hW := hW) hlabels huses hback hz.1, fun h0 => hz.2 ?_⟩
    rw [hvalue s]
    exact h0
  have hJ : ∀ i j z V, JoinFactorsBoundedAt (A.weaken hS htS) E₁ i j z V →
      JoinFactorsBoundedAt (A.weaken hW htW) E₂ i j z V := by
    intro i j z V h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign l α hjl hdem word hw hzr hd
      rw [rawJetAt (hagree i) sign ⟨l.castSucc, α⟩ word z]
      exact h1 sign l α hjl (mainDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hdem) word (hderiv hw) (by rw [hgeomF i] at hzr; exact hzr)
        (by simpa only [congrFun (congrFun (hagree i).domain sign) ⟨l.castSucc, α⟩] using hd)
    · intro sign l α l' hjl hl word hw hzr hdem hd
      rw [backgroundRawJetAt (hagree i) l' sign ⟨l.castSucc, α⟩ word z]
      have hdom := congrFun (congrFun (congrFun (hagree i).backgroundRawDomain l') sign)
        ⟨l.castSucc, α⟩
      exact h2 sign l α l' hjl (transferRequestedBackgroundLabel huses hl) word (hderiv hw) (by rw [hgeomF i] at hzr; exact hzr)
        (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem) (by simpa only [hdom] using hd)
    · intro sign l l' hjl word hw hzr
      rw [backgroundJetAt (hagree i) sign l l' word z]
      exact h3 sign l l' hjl word (hderiv hw) (by rw [hgeomF i] at hzr; exact hzr)
    · intro sign l l' hjl hll hzr
      exact h4 sign l l' hjl hll (by rwa [hgeomF i] at hzr)
  let Dsrc : FixedSourceLossData (A.weaken hW htW) E₂ U := {
    normalization := by
      intro i sign r hr
      exact transferFormula (hagree i) (hgeomW i) rfl
        ((B.normalization i sign r (hnorm hr)).restrict
          (fun z hz => (A.test i).weaken_domain_mono hW hS hback hz))
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := by
      intro s j hjoin
      have hjoin' : (mapIndex s).term.mechanism.joinIndex = some j := by
        simpa [hmech s] using hjoin
      have hbound := B.join_precision_room (mapIndex s) j hjoin'
      rw [← hprecision s, ← hcostLower s] at hbound
      simpa [mapIndex, ControlledPacketTests.weaken, PacketTest.weaken, hB] using hbound
  }
  have hNumerical : ∀ epsilon K cut,
      NumericalSourceLossBounds (A.weaken hS htS) E₁ B.toUniformPacketBounds
        B.fixedSourceLossData epsilon K cut →
      NumericalSourceLossBounds (A.weaken hW htW) E₂ U Dsrc epsilon K cut := by
    intro epsilon K cut hNum
    refine {
      cost_large := ?_
      cutoff_raw_loss := by
        intro s hjoin sign α word hword z hz hready hdem hdomain
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hdomain' : z ∈ (E₁ (mapIndex s).member).lossDomain sign α :=
          PacketEvaluation.lossDomain_mono (E₁ s.member) (E₂ s.member) (fun j => by rw [hgeomW s.member])
            (by rw [(hagree s.member).domain]) hdomain
        have hbound := hNum.cutoff_raw_loss (mapIndex s) hjoin' sign α
          word (hderiv hword) z hz' hready (mainLossDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hdem) hdomain'
        simpa only [hmember s, hcost s,
          rawJetAt (hagree s.member) sign α word z] using hbound
      cutoff_background_raw_loss := by
        intro s hjoin sign j α l hlabel word hword z hz hready hdem hdomain
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hdomain' : z ∈ (E₁ (mapIndex s).member).backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
          simpa only [congrFun (congrFun (congrFun (hagree s.member).backgroundRawDomain l) sign)
            ⟨j.castSucc, α⟩] using hdomain
        have hbound := hNum.cutoff_background_raw_loss (mapIndex s) hjoin' sign j α l
          (transferRequestedBackgroundLabel huses hlabel) word (hderiv hword) z hz' hready
          (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem) hdomain'
        simpa only [hmember s, hcost s,
          backgroundRawJetAt (hagree s.member) l sign ⟨j.castSucc, α⟩ word z] using hbound
      cutoff_background_loss := by
        intro s hjoin l word hword z hz hready
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.cutoff_background_loss (mapIndex s) hjoin' l word (hderiv hword) z hz' hready
        simpa only [hmember s, hsign s, hindexBand s, hcost s,
          backgroundJetAt (hagree s.member) s.sign s.band l word z] using hbound
      cutoff_rule_loss := by
        intro s c r hr hd hl cos hc hmechanism word hword z hz hready
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hc' : (mapIndex s).term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc := by
          simpa [hmech s] using hmechanism
        have hbound := hNum.cutoff_rule_loss (mapIndex s) c r hr hd hl cos hc hc'
          word (hderiv hword) z hz' hready
        simpa only [hmember s, hcost s,
          cutoffJetAt (hagree s.member) c word z] using hbound
      cutoff_normalization_loss := by
        intro s hjoin r hr hband word hword z hz hready
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.cutoff_normalization_loss (mapIndex s) hjoin' r (hnorm hr)
          hband word (hderiv hword) z hz' hready
        simpa [hmember s, hsign s, hindexBand s, hcost s,
          Dsrc, transferFormula, FormulaEvaluation.restrict] using hbound
      cutoff_scale_loss := by
        intro s hjoin sign j l hjl z hz hready hdomain
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = none := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.cutoff_scale_loss (mapIndex s) hjoin' sign j l hjl z hz' hready
          (by simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hdomain)
        rw [hcost s]
        simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hbound
      join_normalization_loss := by
        intro s j hjoin r hr hband word hword z hz hready hcollar
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = some j := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.join_normalization_loss (mapIndex s) j hjoin' r (hnorm hr)
          hband word (hderiv hword) z hz' hready (by simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hcollar)
        simpa [hmember s, hsign s, hindexBand s, hcost s,
          Dsrc, transferFormula, FormulaEvaluation.restrict,
          ControlledPacketTests.weaken, PacketTest.weaken, hB] using hbound
      later_join_normalization_loss := by
        intro s j hjoin r hr hband word hword z hz hready hdomain
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = some j := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        have hbound := hNum.later_join_normalization_loss (mapIndex s) j hjoin' r (hnorm hr)
          hband word (hderiv hword) z hz' hready (by simpa [ControlledPacketTests.weaken, PacketTest.weaken, hB] using hdomain)
        simpa [hmember s, hsign s, hindexBand s, hcost s,
          Dsrc, transferFormula, FormulaEvaluation.restrict,
          ControlledPacketTests.weaken, PacketTest.weaken, hB] using hbound
      join_factor_loss := by
        intro s j hjoin z hz hready
        have hjoin' : (mapIndex s).term.mechanism.joinIndex = some j := by
          simpa [hmech s] using hjoin
        have hz' : z ∈ (mapIndex s).active := hactive s hz
        exact hJ _ j z _ (hNum.join_factor_loss (mapIndex s) j hjoin' z hz' hready)
    }
    intro s z hz hready
    have hz' : z ∈ (mapIndex s).active := hactive s hz
    rw [hcost s]
    exact hNum.cost_large (mapIndex s) z hz' hready
  let B₂ : DifferentiatedPacketBounds (A.weaken hW htW) E₂ :=
    { toUniformPacketBounds := U
      fixedSourceLossData := Dsrc
      sourceLossEvent := by
        intro epsilon hε
        obtain ⟨K₀, H₀, hallowed, hlater⟩ := B.sourceLossEvent epsilon hε
        refine ⟨K₀, H₀, hallowed, ?_⟩
        intro K cut hK hcut
        obtain ⟨hKnn, hrest⟩ := hlater K cut hK hcut
        exact ⟨hKnn, fun hbaseline => hNumerical epsilon K cut (hrest hbaseline)⟩
      background_transition := by
        intro l sign j t ht hm
        let V := B.background_transition l sign j t (htrans t ht) hm
        refine
          { truncation := V.truncation
            truncation_terms := V.truncation_terms
            cutoff_positive := V.cutoff_positive
            evaluation := fun i =>
              transferFormula
                (hagree i) (hgeomW i) rfl ((V.evaluation i).restrict (admittedRegion_transfer (hS := hS) (hW := hW) hback))
            estimate := ?_
            zero_child := ?_ }
        · intro i word hword z hz
          change ‖(V.evaluation i).jet word z‖ ≤ _
          exact V.estimate i word (hderiv hword) z (admittedRegion_transfer (hS := hS) (hW := hW) hback hz)
        · intro i hj word hword z hz
          simpa only [backgroundRawJetAt (hagree i) l sign
              (PacketLabel.child j 0 0) word z,
            backgroundJetAt (hagree i) sign ⟨j.val + 1, hj⟩ l word z] using
              V.zero_child i hj word (hderiv hword) z (admittedRegion_transfer (hS := hS) (hW := hW) hback hz)
      background_label_transition := by
        intro l sign j α t ht hα hreq
        let V := B.background_label_transition l sign j α t (htrans t ht) hα
          (by obtain ⟨hm, v, hv, hrest⟩ := hreq; exact ⟨hm, v, huses v hv, hrest⟩)
        refine
          { truncation := V.truncation
            truncation_terms := V.truncation_terms
            evaluation := fun i =>
              transferFormula
                (hagree i) (hgeomW i) rfl ((V.evaluation i).restrict (admittedRegion_transfer (hS := hS) (hW := hW) hback))
            estimate := ?_ }
        intro i word hword z hz
        change ‖(V.evaluation i).jet word z‖ ≤ _
        exact V.estimate i word (hderiv hword) z (admittedRegion_transfer (hS := hS) (hW := hW) hback hz)
      differentiated_background_join := by
        intro i sign j hj l word hword z hz hready
        have hbound := B.differentiated_background_join i sign j hj l word
          (hderiv hword) z (by rwa [hgeomF i] at hz) hready
        simpa only [ControlledPacketTests.weaken, PacketTest.weaken, PacketAtom.evaluation,
          backgroundJetAt (hagree i) sign j l word z,
          backgroundJetAt (hagree i) sign ⟨j.val + 1, hj⟩ l word z] using hbound }
  have hC : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i sign (j : Fin m) z cost,
      B.LossControlledAt eta c i sign j z cost →
      B₂.LossControlledAt eta c i sign j z cost := by
    intro eta c _ _ i sign j z U' h
    unfold DifferentiatedPacketBounds.LossControlledAt
      SourceControlledPacketBounds.LossControlledAt NumericalLossFactorsAt at h ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro sign' α hα word hw hd
      rw [rawJetAt (hagree i) sign' α word z]
      exact h1 sign' α (mainLossDemandAt_transfer (hS := hS) (hW := hW) hback hlabels huses hα) word (hderiv hw)
        (PacketEvaluation.lossDomain_mono (E₁ i) (E₂ i) (fun j => by rw [hgeomW i])
          (by rw [(hagree i).domain]) hd)
    · intro sign' j' α l hl word hw hdem hd
      rw [backgroundRawJetAt (hagree i) l sign' ⟨j'.castSucc, α⟩ word z]
      have hdom := congrFun (congrFun (congrFun (hagree i).backgroundRawDomain l) sign')
        ⟨j'.castSucc, α⟩
      exact h2 sign' j' α l (transferRequestedBackgroundLabel huses hl) word (hderiv hw)
        (backgroundDemandAt_transfer (hS := hS) (hW := hW) hback huses hdem) (by simpa only [hdom] using hd)
    · intro l word hw
      rw [backgroundJetAt (hagree i) sign j l word z]
      exact h3 l word (hderiv hw)
    · intro r hr hb word hw
      simpa [B₂, Dsrc, transferFormula, FormulaEvaluation.restrict] using
        h4 r (hnorm hr) hb word (hderiv hw)
    · intro sign' j' l hjl hd
      exact h5 sign' j' l hjl (by rwa [hgeomF i] at hd)
  have hOut : PreparedBoundsOutput B B₂ := by
    refine {
      safe_columns := fun i u D =>
        transferSafeColumn (hagree i) (hgeomW i) rfl hlabels huses hderiv hcollar hback D
      sources := ?_
      joins := ?_
      loss_transport := ?_
    }
    · intro s' hs'
      exact ⟨mapIndex s', by simpa [hmech s'] using hs', rfl, rfl, rfl, hactive s',
        fun z _ => congrFun (hcost s') z⟩
    · intro s' j hs'
      refine ⟨mapIndex s', by simpa [hmech s'] using hs', rfl, rfl, rfl, hactive s', ?_⟩
      exact le_of_eq (by rw [hprecision s', hcostLower s'])
    · refine ⟨1, 0, zero_le_one, le_rfl, ?_, ?_⟩
      · intro eta c heta hc i sign j z cost _ h
        simpa only [one_mul, add_zero] using hC eta c heta hc i sign j z cost h
      · intro eta c _ _ i j z h
        simpa only [one_mul, add_zero, ControlledPacketTests.weaken, PacketTest.weaken] using
          hJ i j z _ h

  exact ⟨B₂, hOut, fun _ _ => rfl⟩

end Hilbert16.IndependentDerivatives
