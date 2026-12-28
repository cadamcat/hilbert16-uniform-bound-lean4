import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Bounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # Differentiated bounds on the whole weaker request -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O : PacketRequest m n k b} {ι : Type}

private theorem RequestedSourceObject.mono {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} (h : R.Refines O)
    {sign : Bool} {j : Fin m} {a : PacketAtom C}
    (ha : RequestedSourceObject R sign j a) : RequestedSourceObject O sign j a := by
  rcases ha with ⟨α, rfl, hlabel⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hbackground⟩
  · rcases hlabel with hlabel | ⟨v, hv, hrest⟩
    · exact Or.inl ⟨α, rfl, Or.inl (h.1 hlabel)⟩
    · exact Or.inl ⟨α, rfl, Or.inr ⟨v, h.2.2.2.1 v hv, hrest⟩⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · rcases h with ⟨_, _, _, huses, _, _, _, _, _, _, _, _, _⟩
    rcases hbackground with ⟨u, hu, hsign, hnode, hlabel⟩
    exact Or.inr (Or.inr ⟨l, α, rfl, ⟨u, huses u hu, hsign, hnode, hlabel⟩⟩)

private theorem RequestedBackgroundLabel.monoLocal {m n k : ℕ} {b : Space n}
    {R O : PacketRequest m n k b} (h : R.Refines O)
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (hreq : RequestedBackgroundLabel R sign j α l) :
    RequestedBackgroundLabel O sign j α l := by
  rcases h with ⟨_, _, _, huses, _, _, _, _, _, _, _, _, _⟩
  rcases hreq with ⟨u, hu, hsign, hnode, hlabel⟩
  exact ⟨u, huses u hu, hsign, hnode, hlabel⟩

private theorem RequestedBackgroundTransition.monoLocal {m n k : ℕ} {b : Space n}
    {R O : PacketRequest m n k b} (h : R.Refines O) {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {t : TransitionRequest m}
    (hreq : RequestedBackgroundTransition R l sign j α t) :
    RequestedBackgroundTransition O l sign j α t := by
  obtain ⟨hm, v, hv, hrest⟩ := hreq
  exact ⟨hm, v, h.2.2.2.1 v hv, hrest⟩

/-- A main demand of the weaker request is one of the original request by inclusion of the owning rooms.
Source: 03-separation.tex:91–147 and 04-calculus.tex:34–39,95–109. -/
private theorem mainDemandAt_weaken {T : PacketTest F n b O} (h : R.Refines O) {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (hd : (T.weaken h).MainDemandAt R sign α z) :
    T.MainDemandAt O sign α z := by
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hb, hs, hl, ho, hz⟩
  · exact Or.inl ⟨j, p, hα, h.1 hl, T.ownerRegion_weaken_subset h _ _ _ hz⟩
  · exact Or.inr ⟨v, h.2.2.2.1 v hv, hb, hs, hl, ho, T.ownerRegion_weaken_subset h _ _ _ hz⟩

private theorem mainLossDemandAt_weaken {T : PacketTest F n b O} (h : R.Refines O)
    {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken h).MainLossDemandAt R sign α z) : T.MainLossDemandAt O sign α z := by
  rcases hd with hd | ⟨ht, hl⟩
  · exact Or.inl (mainDemandAt_weaken h hd)
  · exact Or.inr ⟨ht, h.1 hl⟩

private theorem backgroundDemandAt_weaken {T : PacketTest F n b O} (h : R.Refines O)
    {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken h).BackgroundDemandAt R l sign α z) : T.BackgroundDemandAt O l sign α z := by
  obtain ⟨v, hv, hs, hb, hl, ho, hz⟩ := hd
  exact ⟨v, h.2.2.2.1 v hv, hs, hb, hl, ho, T.ownerRegion_weaken_subset h _ _ _ hz⟩

/-- The weaker request has the smaller backstep, so its window lies in the original one. -/
private theorem inWindow_weaken {T : PacketTest F n b O} (h : R.Refines O)
    {H : RateThreshold m} {u : ℝ} (hw : (T.weaken h).InWindow H u) : T.InWindow H u :=
  ⟨(sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 T.workingAnchor).trans hw.1, hw.2⟩

private theorem admittedRegion_weaken {T : PacketTest F n b O} (h : R.Refines O)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {r : PacketRegion} :
    (T.weaken h).admittedRegion H sign j r ⊆ T.admittedRegion H sign j r :=
  fun _ hz => ⟨T.ownerRegion_weaken_subset h _ _ _ hz.1, inWindow_weaken h hz.2⟩

private theorem sourceRegion_weaken {T : PacketTest F n b O} (h : R.Refines O)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {a : PacketAtom C} :
    (T.weaken h).sourceRegion H sign j a ⊆ T.sourceRegion H sign j a := by
  intro z hz
  refine ⟨admittedRegion_weaken h hz.1, ?_⟩
  have hd := hz.2
  cases a with
  | raw sign α => exact mainDemandAt_weaken h hd
  | backgroundRaw l sign α => exact backgroundDemandAt_weaken h hd
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial

private theorem coverAt_weaken {T : PacketTest F n b O} (h : R.Refines O)
    {domain : Bool → PacketLabel m → Set ℂ} {background : Fin m → Bool → PacketLabel m → Set ℂ}
    {z : ℂ} (hc : T.CoverAt domain background z) : (T.weaken h).CoverAt domain background z :=
  ⟨fun sign α hd => hc.1 sign α (mainDemandAt_weaken h hd),
    fun v hv l hl ho hz => hc.2 v (h.2.2.2.1 v hv) l hl ho (T.ownerRegion_weaken_subset h _ _ _ hz)⟩

/-- Full differentiated bounds restrict to the exact weaker request on
all original rooms, read past the weaker request's cut. Its longer safe intervals contain the
old safe columns, and its entering windows lie inside the old ones. Every source keeps its
mechanism, cost and precision, and its value is read past the cut; loss thresholds remain common.
Source: 03-separation.tex:93–112,149–204; 04-calculus.tex:46–77,101–122,407–452. -/
def fullRoomWeakenBounds (A : ControlledPacketTests F b O ι) (href : R.Refines O)
    (cap : ℝ) (hcap : A.commonBound ≤ cap)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (hsafe : O.safeIntervalLength ≤ R.safeIntervalLength)
    (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant) :
    DifferentiatedPacketBounds (fullRoomWeakenFamily A href cap hcap)
      (fullRoomWeakenEvaluation A href cap hcap E) := by
  have h' := href
  rcases h' with ⟨_hlabels, _hjoins, hderivatives, _huses, _hside, _hepsilon,
    htransitions, hnormalizations, _hjet, _htaylor, _hbackstep, _hsmaller, _hlarger, _⟩
  let A' := fullRoomWeakenFamily A href cap hcap
  let E' := fullRoomWeakenEvaluation A href cap hcap E
  let U : UniformPacketBounds A' E' := {
    constant := B.constant
    constant_positive := B.constant_positive
    threshold := B.threshold
    threshold_expressions := B.threshold_expressions
    coverage := fun i z hwin =>
      coverAt_weaken href (B.coverage i z (inWindow_weaken (T := A.test i) href hwin))
    comparisons_diverge := B.comparisons_diverge
    raw_growth := fun i sign j α word hword z hz =>
      B.raw_growth i sign j α word (hderivatives hword) z
        ⟨admittedRegion_weaken (T := A.test i) href hz.1,
          mainDemandAt_weaken (T := A.test i) href hz.2⟩
    side_growth := fun i sign j α word hword z hz hdem =>
      B.side_growth i sign j α word (hderivatives hword) z
        (admittedRegion_weaken (T := A.test i) href hz)
        (mainDemandAt_weaken (T := A.test i) href hdem)
    background_raw_growth := fun i sign j α l hlabel word hword z hz hwin hdem =>
      B.background_raw_growth i sign j α l (RequestedBackgroundLabel.monoLocal href hlabel)
        word (hderivatives hword) z ((A.test i).ownerRegion_weaken_subset href sign j .band hz)
        (inWindow_weaken (T := A.test i) href hwin)
        (backgroundDemandAt_weaken (T := A.test i) href hdem)
    background_raw_side := fun i sign j α l hlabel word hword z hz hwin hdem =>
      B.background_raw_side i sign j α l (RequestedBackgroundLabel.monoLocal href hlabel)
        word (hderivatives hword) z ((A.test i).ownerRegion_weaken_subset href sign j .fringe hz)
        (inWindow_weaken (T := A.test i) href hwin)
        (backgroundDemandAt_weaken (T := A.test i) href hdem)
    background_jets := by
      obtain ⟨K, hK⟩ := B.background_jets
      exact ⟨K, fun i sign j l word hword z hz hready =>
        hK i sign j l word (hderivatives hword) z ((A.test i).ownerRegion_weaken_subset href sign j .band hz) hready⟩
    safe_columns := by
      intro i a ha hready
      have haO : (A.test i).geometry.commonStart < a := by
        have hW := ((A.test i).weaken href).geometry_backstep
        change ((A.test i).weaken href).geometry.commonStart < a at ha
        rw [hW] at ha
        exact lt_of_le_of_lt ((A.test i).commonStart_le_weakenCut href) ha
      have sub : Set.Icc a (a + O.safeIntervalLength) ⊆ Set.Icc a (a + R.safeIntervalLength) :=
        fun _ hu => ⟨hu.1, hu.2.trans (add_le_add le_rfl hsafe)⟩
      obtain ⟨u, hu, c⟩ := B.safe_columns i a haO (fun u hu => hready u (sub hu))
      exact ⟨u, sub hu, SafeColumn.weakenCollar c href hderivatives hcollar⟩
    transition := fun t ht => by
      let old := B.transition t (htransitions t ht)
      exact {
        truncation := old.truncation
        truncation_terms := old.truncation_terms
        evaluation := fun i =>
          (old.evaluation i).weaken href (admittedRegion_weaken (T := A.test i) href)
            (fun _ hz => (A.test i).cut_lt_of_mem_weaken_domain href hz.1.1)
        estimate := fun i word hword z hz =>
          old.estimate i word (hderivatives hword) z (admittedRegion_weaken (T := A.test i) href hz)
      }
    joinPrecision := B.joinPrecision
    joinPrecision_positive := B.joinPrecision_positive
    fringePrecision := B.fringePrecision
    fringePrecision_positive := B.fringePrecision_positive
    background_join := fun i sign j hj l z hz hready =>
      B.background_join i sign j hj l z ((A.test i).ownerRegion_weaken_subset href sign j .collar hz) hready
    background_fringe := fun i sign j hj l z hz hready =>
      B.background_fringe i sign j hj l z ((A.test i).ownerRegion_weaken_subset href sign j .fringe hz) hready
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign j a ha word hword direction =>
      SourceDecomposition.weaken (B.sources i sign j a (RequestedSourceObject.mono href ha)
        word (hderivatives hword) direction) href
    source_count := fun i sign j a ha word hword direction =>
      B.source_count i sign j a (RequestedSourceObject.mono href ha) word
        (hderivatives hword) direction
    source_precision := fun i sign j a ha word hword direction q =>
      B.source_precision i sign j a (RequestedSourceObject.mono href ha) word
        (hderivatives hword) direction q
    source_prefactor := fun i sign j a ha word hword direction q =>
      B.source_prefactor i sign j a (RequestedSourceObject.mono href ha) word
        (hderivatives hword) direction q
    source_cost_lower := fun i sign j a ha word hword direction q =>
      B.source_cost_lower i sign j a (RequestedSourceObject.mono href ha) word
        (hderivatives hword) direction q
  }
  let toBase (s : PacketSourceIndex U) : PacketSourceIndex B.toUniformPacketBounds := {
    member := s.member
    sign := s.sign
    band := s.band
    atom := s.atom
    requested := RequestedSourceObject.mono href s.requested
    word := s.word
    word_requested := hderivatives s.word_requested
    direction := s.direction
    index := s.index
  }
  have active_sub (s : PacketSourceIndex U) : s.active ⊆ (toBase s).active :=
    by
      intro z hz
      have hcut := (A.test s.member).cut_lt_of_mem_weaken_domain href
        (PacketSourceIndex.mem_room_of_mem_active hz)
      have hv : s.term.value z = (toBase s).term.value z := if_pos hcut
      exact ⟨sourceRegion_weaken (T := A.test s.member) href hz.1, hv ▸ hz.2⟩
  let Dsrc : FixedSourceLossData A' E' U := {
    normalization := fun i sign r hr =>
      (B.normalization i sign r (hnormalizations hr)).weaken href
        (fun _ hz => (A.test i).weaken_domain_subset href hz)
        (fun _ hz => (A.test i).cut_lt_of_mem_weaken_domain href hz)
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := fun s j hjoin => B.join_precision_room (toBase s) j hjoin
  }
  exact {
    toUniformPacketBounds := U
    fixedSourceLossData := Dsrc
    sourceLossEvent := by
      intro epsilon hε
      rcases B.sourceLossEvent epsilon hε with ⟨K₀, H₀, hallowed, hlater⟩
      refine ⟨K₀, H₀, hallowed, ?_⟩
      intro K H hK₀ hH₀
      rcases hlater K H hK₀ hH₀ with ⟨hKnn, hrest⟩
      refine ⟨hKnn, ?_⟩
      intro hcmp
      have hNum := hrest hcmp
      exact {
        cost_large := fun s z hz hready =>
          hNum.cost_large (toBase s) z (active_sub s hz) hready
        cutoff_raw_loss := fun s hjoin sign α word hword z hz hready hdem hdom => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            exact hjoin
          exact hNum.cutoff_raw_loss (toBase s) hjoin' sign α word
            (hderivatives hword) z (active_sub s hz) hready
            (mainLossDemandAt_weaken (T := A.test s.member) href hdem) (by
              change z ∈ ((E s.member).weaken href).lossDomain sign α at hdom
              change z ∈ (E s.member).lossDomain sign α
              unfold PacketEvaluation.lossDomain at hdom ⊢
              split_ifs at hdom ⊢
              · exact ⟨⟨(A.test s.member).weaken_domain_subset href hdom.1.1, hdom.1.2⟩, hdom.2⟩
              · exact hdom)
        cutoff_background_raw_loss :=
          fun s hjoin sign j α l hlabel word hword z hz hready hdem hdom => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            exact hjoin
          exact hNum.cutoff_background_raw_loss (toBase s) hjoin' sign j α l
            (RequestedBackgroundLabel.monoLocal href hlabel) word (hderivatives hword) z
            (active_sub s hz) hready
            (backgroundDemandAt_weaken (T := A.test s.member) href hdem) hdom
        cutoff_background_loss := fun s hjoin l word hword z hz hready => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            exact hjoin
          exact hNum.cutoff_background_loss (toBase s) hjoin' l word (hderivatives hword) z
            (active_sub s hz) hready
        cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hword z hz hready => by
          have hmech' : (toBase s).term.mechanism =
              SourceMechanism.cutoff c r hr hd hl cos hc := by
            exact hmech
          exact hNum.cutoff_rule_loss (toBase s) c r hr hd hl cos hc hmech' word
            (hderivatives hword) z (active_sub s hz) hready
        cutoff_normalization_loss := fun s hjoin r hr hband word hword z hz hready => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            exact hjoin
          exact hNum.cutoff_normalization_loss (toBase s) hjoin' r (hnormalizations hr) hband word
            (hderivatives hword) z (active_sub s hz) hready
        cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            exact hjoin
          exact hNum.cutoff_scale_loss (toBase s) hjoin' sign j l hjl z
            (active_sub s hz) hready
            ((A.test s.member).weaken_domain_subset href hroom)
        join_normalization_loss := fun s j hjoin r hr hband word hword z hz hready hcollar => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
            exact hjoin
          exact hNum.join_normalization_loss (toBase s) j hjoin' r (hnormalizations hr) hband word
            (hderivatives hword) z (active_sub s hz) hready
            ((A.test s.member).weaken_collar_subset href hcollar)
        later_join_normalization_loss := fun s j hjoin r hr hlt word hword z hz hready hdom => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
            exact hjoin
          exact hNum.later_join_normalization_loss (toBase s) j hjoin' r (hnormalizations hr) hlt word
            (hderivatives hword) z (active_sub s hz) hready
            ((A.test s.member).weaken_domain_subset href hdom)
        join_factor_loss := fun s j hjoin z hz hready => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
            exact hjoin
          have h := hNum.join_factor_loss (toBase s) j hjoin' z
            (active_sub s hz) hready
          unfold JoinFactorsBoundedAt at h ⊢
          exact ⟨fun sign l α hjl hdem word hw hzr hd =>
              h.1 sign l α hjl (mainDemandAt_weaken (T := A.test s.member) href hdem) word
                (hderivatives hw) ((A.test s.member).weaken_domain_subset href hzr) hd,
            fun sign l α l' hjl hl word hw hzr hdem hd =>
              h.2.1 sign l α l' hjl (RequestedBackgroundLabel.monoLocal href hl) word
                (hderivatives hw) ((A.test s.member).weaken_domain_subset href hzr) (backgroundDemandAt_weaken (T := A.test s.member) href hdem)
                hd,
            fun sign l l' hjl word hw hzr => h.2.2.1 sign l l' hjl word
              (hderivatives hw) ((A.test s.member).weaken_domain_subset href hzr),
            fun sign l l' hjl hll hzr => h.2.2.2 sign l l' hjl hll
              ((A.test s.member).weaken_domain_subset href hzr)⟩
      }
    background_transition := fun l sign j t ht hm => by
      let old := B.background_transition l sign j t (htransitions t ht) hm
      exact {
        truncation := old.truncation
        cutoff_positive := old.cutoff_positive
        truncation_terms := old.truncation_terms
        evaluation := fun i =>
          (old.evaluation i).weaken href (admittedRegion_weaken (T := A.test i) href)
            (fun _ hz => (A.test i).cut_lt_of_mem_weaken_domain href hz.1.1)
        estimate := fun i word hword z hz =>
          old.estimate i word (hderivatives hword) z (admittedRegion_weaken (T := A.test i) href hz)
        zero_child := fun i h word hword z hz =>
          old.zero_child i h word (hderivatives hword) z
            (admittedRegion_weaken (T := A.test i) href hz)
      }
    background_label_transition := fun l sign j α t ht hα hreq => by
      let old := B.background_label_transition l sign j α t (htransitions t ht) hα
        (RequestedBackgroundTransition.monoLocal href hreq)
      exact {
        truncation := old.truncation
        truncation_terms := old.truncation_terms
        evaluation := fun i =>
          (old.evaluation i).weaken href (admittedRegion_weaken (T := A.test i) href)
            (fun _ hz => (A.test i).cut_lt_of_mem_weaken_domain href hz.1.1)
        estimate := fun i word hword z hz =>
          old.estimate i word (hderivatives hword) z (admittedRegion_weaken (T := A.test i) href hz)
      }
    differentiated_background_join := fun i sign j h l word hword z hz hready =>
      B.differentiated_background_join i sign j h l word (hderivatives hword) z
        ((A.test i).weaken_collar_subset href hz) hready
  }

end Hilbert16.InversePackets.DatumEstimates
