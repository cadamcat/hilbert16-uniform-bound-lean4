import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Bounds
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
/-! # The identity map transports the factor bounds at every modulus -/

noncomputable section

namespace Hilbert16.Blueprint

open RequestBoundsRestriction

private theorem RequestedSourceObject.mono {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} (h : R.Refines O)
    {sign : Bool} {j : Fin m} {a : PacketAtom C}
    (ha : RequestedSourceObject R sign j a) : RequestedSourceObject O sign j a :=
  requestedSourceObject_refines h ha

private theorem RequestedBackgroundLabel.monoLocal {m n k : ℕ} {b : Space n}
    {R O : PacketRequest m n k b} (h : R.Refines O)
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (hreq : RequestedBackgroundLabel R sign j α l) :
    RequestedBackgroundLabel O sign j α l := by
  rcases h with ⟨_, _, _, huses, _, _, _, _, _, _, _, _, _⟩
  rcases hreq with ⟨u, hu, hsign, hnode, hlabel⟩
  exact ⟨u, huses u hu, hsign, hnode, hlabel⟩

private def FormulaEvaluation.retarget {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {U : PacketTest F n b R}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    {f : PacketFormula C} {D : Set ℂ} (FE : FormulaEvaluation E f D)
    (hinput : U.input = T.input)
    (hdomain : ∀ (a : PacketAtom C), a.domain E' = a.domain E)
    (hlift : ∀ (a : PacketAtom C), (a.evaluation E').lift = (a.evaluation E).lift) :
    FormulaEvaluation E' f D where
  atom_domains := fun a ha => by
    rw [hdomain a]
    exact FE.atom_domains a ha
  jet := FE.jet
  local_formula := fun z hz => by
    obtain ⟨W, v, hW, hzW, hreps, hregular, hjet⟩ := FE.local_formula z hz
    refine ⟨W, v, hW, ?_, ?_, hregular, ?_⟩
    · simpa [hinput] using hzW
    · intro a ha
      obtain ⟨r, htag, hsubset, heq⟩ := hreps a ha
      exact ⟨r, htag.trans (hlift a).symm, hsubset, heq⟩
    · intro word
      simpa [hinput] using hjet word


/- Proof sketch. Weaken the base family to `R.overlay O` and use the identity evaluation. Rebuild the
differentiated bounds by copying the constants and threshold, restricting labels, background labels, and
derivative words along `R.overlay O ⊑ O`, and retargeting formula evaluations to the weakened evaluations.
The same source indices retain their data at every active point of the restriction. The fixed numerical
`CrossFactorTransport` coefficients are `(1, 0)`: the added cutoff scale budget is nonnegative
in the actual room, while the join bounds retain their current weight. The overlay's labels,
background labels and derivative words are requested in `O`; its normalizations and geometry
are unchanged, and the identity evaluations have the same jets.
Source: 03-separation.tex:174–204; 04-calculus.tex:305–310,407–429. -/
/-- The identity map transports the factor bounds at every modulus. -/
theorem PreparedScaleLossTransport.identity {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) :
    PreparedScaleLossTransport (PreparedPacketEvaluationMap.identity C) := by
  intro ι R O hPO A_base E_base K B _hGrowth _hside
  let hWO := PacketRequest.overlay_refines_right
    ((PacketRequest.refines_refl R).trans hPO)
  have hWO' := hWO
  rcases hWO' with ⟨hlabels, _hjoins, hderivatives, huses, _hside, _hepsilon,
    htransitions, hnormalizations, _hjet, _htaylor, _hbackstep, _hsmaller, _hlarger, _⟩
  let A' := A_base.weaken hWO rfl
  let E' : ∀ i, PacketEvaluation C (A'.test i) := fun i =>
    preparedOverlayEvaluation id PacketRequest.refines_refl (identityOverlayEvaluate C) hPO (E_base i)
  have hinput (i : ι) : (A'.test i).input = (A_base.test i).input :=
    PacketTest.weaken_input (A_base.test i) hWO
  have hdomain (i : ι) (a : PacketAtom C) : a.domain (E' i) = a.domain (E_base i) := by
    cases a with
    | background sign j _ =>
      exact congrArg (fun r => r.domain) ((A_base.test i).weaken_room_of_backstep hWO rfl sign j)
    | logarithm sign j _ =>
      exact congrArg (fun r => r.domain) ((A_base.test i).weaken_room_of_backstep hWO rfl sign j)
    | _ => rfl
  have hlift (i : ι) (a : PacketAtom C) :
      (a.evaluation (E' i)).lift = (a.evaluation (E_base i)).lift := by
    cases a <;> rfl
  have hjet (i : ι) (a : PacketAtom C) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
      (a.evaluation (E' i)).jet word z = (a.evaluation (E_base i)).jet word z := by
    cases a <;> rfl
  let D : DifferentiatedPacketBounds A' E' :=
    InversePackets.DifferentiatedPacketBounds.weaken B hWO rfl rfl rfl
  have hcol : ∀ i u, SafeColumn (E_base i) B.threshold B.constant u →
      SafeColumn (E' i) B.threshold B.constant u := fun _ _ c =>
    InversePackets.SafeColumn.weaken c hWO hderivatives rfl
  let toBase (s : PacketSourceIndex D.toUniformPacketBounds) :
      PacketSourceIndex B.toUniformPacketBounds := {
    member := s.member
    sign := s.sign
    band := s.band
    atom := s.atom
    requested := RequestedSourceObject.mono hWO s.requested
    word := s.word
    word_requested := hderivatives s.word_requested
    direction := s.direction
    index := s.index
  }
  have active_sub (s : PacketSourceIndex D.toUniformPacketBounds) :
      s.active ⊆ (toBase s).active := by
    intro z hz
    have hcut := (A_base.test s.member).cut_lt_of_mem_weaken_domain hWO
      (PacketSourceIndex.mem_room_of_mem_active hz)
    have hv : s.term.value z = (toBase s).term.value z := if_pos hcut
    exact ⟨sourceRegion_refines hWO ((A_base.test s.member).ownerRegion_weaken_subset hWO)
      le_rfl (fun _ hu => hu) hz.1, hv ▸ hz.2⟩
  have hcross : CrossFactorTransport B D := by
    refine ⟨1, 0, zero_le_one, le_rfl, ?_, ?_⟩
    · intro eta c etaS cS _heta _hc _hetaS _hcS i sign j z cost hroom hscale hfactor
      simp only [one_mul, add_zero]
      have hbudget : eta * cost + c ≤ (eta + etaS) * cost + (c + cS) := by
        have hscaleHere := hscale sign j j le_rfl hroom
        have hnonnegative : 0 ≤ etaS * cost + cS :=
          (add_nonneg (abs_nonneg _) (Real.log_nonneg (le_max_left _ _))).trans hscaleHere
        nlinarith
      refine ⟨?_, ?_⟩
      · intro sign' α hdem word hw hz
        have hdomain' : (E' i).domain sign' α = (E_base i).domain sign' α := by
          simpa [PacketAtom.domain] using hdomain i (.raw sign' α)
        have hz' : z ∈ (E_base i).lossDomain sign' α :=
          PacketEvaluation.lossDomain_mono (E_base i) (E' i)
            (fun j => (A_base.test i).ownerRegion_weaken_subset hWO _ j .band)
            (by rw [hdomain']) hz
        have hjet' : ((E' i).raw sign' α).jet word z =
            ((E_base i).raw sign' α).jet word z := by
          simpa [PacketAtom.evaluation] using hjet i (.raw sign' α) word z
        rw [hjet']
        exact (hfactor.1 sign' α (mainLossDemandAt_refines hWO ((A_base.test i).ownerRegion_weaken_subset hWO) hdem) word (hderivatives hw)
          hz').trans hbudget
      · refine ⟨?_, ?_⟩
        · intro sign' (j' : Fin m) α l hlabel word hw hdem hz
          have hdomain' : (E' i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ =
              (E_base i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ := by
            simpa [PacketAtom.domain] using hdomain i (.backgroundRaw l sign' ⟨j'.castSucc, α⟩)
          have hz' : z ∈ (E_base i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ := by
            rw [← hdomain']
            exact hz
          have hjet' : ((E' i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet word z =
              ((E_base i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet word z := by
            simpa [PacketAtom.evaluation] using hjet i (.backgroundRaw l sign' ⟨j'.castSucc, α⟩) word z
          rw [hjet']
          exact (hfactor.2.1 sign' j' α l (RequestedBackgroundLabel.monoLocal hWO hlabel)
            word (hderivatives hw) (backgroundDemandAt_refines hWO ((A_base.test i).ownerRegion_weaken_subset hWO) hdem) hz').trans hbudget
        · refine ⟨?_, ?_⟩
          · intro l word hw
            have hjet' : ((E' i).background sign j l).jet word z =
                ((E_base i).background sign j l).jet word z := by
              simpa [PacketAtom.evaluation] using hjet i (.background sign j l) word z
            rw [hjet']
            exact (hfactor.2.2.1 l word (hderivatives hw)).trans hbudget
          · intro r hr hband word hw
            have hjet' : (D.normalization i sign r hr).jet word z =
                (B.normalization i sign r hr).jet word z := rfl
            rw [hjet']
            exact (hfactor.2.2.2 r hr hband word (hderivatives hw)).trans hbudget
    · intro eta c _heta _hc w i sign j z hjoin
      simp only [one_mul, add_zero]
      refine ⟨?_, ?_⟩
      · intro r hr hband word hw hcollar
        have hz' : z ∈ ((A_base.test i).geometry.room sign j).collar := by
          exact (A_base.test i).weaken_collar_subset hWO hcollar
        have hjet' : (D.normalization i sign r hr).jet word z =
            (B.normalization i sign r hr).jet word z := rfl
        rw [hjet']
        exact
          hjoin.1 r hr hband word (hderivatives hw) hz'
      · refine ⟨?_, ?_⟩
        · intro r hr hlt word hw hroom
          have hz' : z ∈ ((A_base.test i).geometry.room sign r.band).domain := by
            exact (A_base.test i).weaken_domain_subset hWO hroom
          have hjet' : (D.normalization i sign r hr).jet word z =
              (B.normalization i sign r hr).jet word z := rfl
          rw [hjet']
          exact
            hjoin.2.1 r hr hlt word (hderivatives hw) hz'
        · refine ⟨?_, ?_⟩
          · intro sign' l α hlt hdem word hw hroom hdom
            have hroom' : z ∈ ((A_base.test i).geometry.room sign' l).domain := by
              exact (A_base.test i).weaken_domain_subset hWO hroom
            have hdomain' : (E' i).domain sign' ⟨l.castSucc, α⟩ =
                (E_base i).domain sign' ⟨l.castSucc, α⟩ := by
              simpa [PacketAtom.domain] using hdomain i (.raw sign' ⟨l.castSucc, α⟩)
            have hdom' : z ∈ (E_base i).domain sign' ⟨l.castSucc, α⟩ := by
              rw [← hdomain']
              exact hdom
            have hjet' : ((E' i).raw sign' ⟨l.castSucc, α⟩).jet word z =
                ((E_base i).raw sign' ⟨l.castSucc, α⟩).jet word z := by
              simpa [PacketAtom.evaluation] using hjet i (.raw sign' ⟨l.castSucc, α⟩) word z
            rw [hjet']
            exact
              hjoin.2.2.1 sign' l α hlt (mainDemandAt_refines hWO ((A_base.test i).ownerRegion_weaken_subset hWO) hdem) word (hderivatives hw) hroom' hdom'
          · refine ⟨?_, ?_⟩
            · intro sign' l α l' hlt hlabel word hw hroom hdem hdom
              have hroom' : z ∈ ((A_base.test i).geometry.room sign' l).domain := by
                exact (A_base.test i).weaken_domain_subset hWO hroom
              have hdomain' : (E' i).backgroundRawDomain l' sign' ⟨l.castSucc, α⟩ =
                  (E_base i).backgroundRawDomain l' sign' ⟨l.castSucc, α⟩ := by
                simpa [PacketAtom.domain] using hdomain i (.backgroundRaw l' sign' ⟨l.castSucc, α⟩)
              have hdom' : z ∈ (E_base i).backgroundRawDomain l' sign' ⟨l.castSucc, α⟩ := by
                rw [← hdomain']
                exact hdom
              have hjet' : ((E' i).backgroundRaw l' sign' ⟨l.castSucc, α⟩).jet word z =
                  ((E_base i).backgroundRaw l' sign' ⟨l.castSucc, α⟩).jet word z := by
                simpa [PacketAtom.evaluation] using hjet i (.backgroundRaw l' sign' ⟨l.castSucc, α⟩) word z
              rw [hjet']
              exact
                hjoin.2.2.2.1 sign' l α l' hlt
                  (RequestedBackgroundLabel.monoLocal hWO hlabel) word (hderivatives hw) hroom'
                  (backgroundDemandAt_refines hWO ((A_base.test i).ownerRegion_weaken_subset hWO) hdem) hdom'
            · refine ⟨?_, ?_⟩
              · intro sign' l l' hlt word hw hroom
                have hroom' : z ∈ ((A_base.test i).geometry.room sign' l).domain := by
                  exact (A_base.test i).weaken_domain_subset hWO hroom
                have hjet' : ((E' i).background sign' l l').jet word z =
                    ((E_base i).background sign' l l').jet word z := by
                  simpa [PacketAtom.evaluation] using hjet i (.background sign' l l') word z
                rw [hjet']
                exact
                  hjoin.2.2.2.2.1 sign' l l' hlt word (hderivatives hw) hroom'
              · intro sign' l l' hlt hll hroom
                have hroom' : z ∈ ((A_base.test i).geometry.room sign' l).domain := by
                  exact (A_base.test i).weaken_domain_subset hWO hroom
                exact
                  hjoin.2.2.2.2.2 sign' l l' hlt hll hroom'
  refine ⟨D, ?_, hcross⟩
  refine ⟨hcol, ?_, ?_, ⟨1, 0, zero_le_one, le_rfl, ?_, ?_⟩⟩
  · intro s hjoin
    have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
      exact hjoin
    exact ⟨toBase s, hjoin', rfl, rfl, rfl, active_sub s, fun _ _ => rfl⟩
  · intro s j hjoin
    have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
      exact hjoin
    exact ⟨toBase s, hjoin', rfl, rfl, rfl, active_sub s, le_rfl⟩
  · intro eta c _hη _hc i sign j z cost _hroom h
    simp only [one_mul, add_zero] at h ⊢
    unfold DifferentiatedPacketBounds.LossControlledAt at h ⊢
    unfold SourceControlledPacketBounds.LossControlledAt NumericalLossFactorsAt at h ⊢
    rcases h with ⟨⟨hraw, hbgraw, hbg, hnorm⟩, hscale⟩
    exact ⟨⟨fun sign' α hdem word hw hd =>
        hraw sign' α (mainLossDemandAt_refines hWO ((A_base.test i).ownerRegion_weaken_subset hWO) hdem) word (hderivatives hw)
          (by first | exact hd | exact PacketEvaluation.lossDomain_mono (E_base i) (E' i) (fun j => (A_base.test i).ownerRegion_weaken_subset hWO _ j .band) (fun _ hz => hz) hd | exact (A_base.test i).weaken_domain_subset hWO hd | exact (A_base.test i).weaken_collar_subset hWO hd),
      fun sign' j' α l hl word hw hdem hd =>
        hbgraw sign' j' α l (RequestedBackgroundLabel.monoLocal hWO hl) word
          (hderivatives hw) (backgroundDemandAt_refines hWO ((A_base.test i).ownerRegion_weaken_subset hWO) hdem) hd,
      fun l word hw => hbg l word (hderivatives hw),
      fun r hr hb word hw => hnorm r hr hb word (hderivatives hw)⟩,
      fun sign' j' l hjl hd => hscale sign' j' l hjl (by first | exact hd | exact PacketEvaluation.lossDomain_mono (E_base i) (E' i) (fun j => (A_base.test i).ownerRegion_weaken_subset hWO _ j .band) (fun _ hz => hz) hd | exact (A_base.test i).weaken_domain_subset hWO hd | exact (A_base.test i).weaken_collar_subset hWO hd)⟩
  · intro eta c _hη _hc i j z h
    simp only [one_mul, add_zero] at h ⊢
    unfold JoinFactorsBoundedAt at h ⊢
    exact ⟨fun sign l α hjl hα word hw hzr hd =>
        h.1 sign l α hjl (mainDemandAt_refines hWO ((A_base.test i).ownerRegion_weaken_subset hWO) hα) word (hderivatives hw)
          ((A_base.test i).weaken_domain_subset hWO hzr) hd,
      fun sign l α l' hjl hl word hw hzr hdem hd =>
        h.2.1 sign l α l' hjl (RequestedBackgroundLabel.monoLocal hWO hl) word
          (hderivatives hw) ((A_base.test i).weaken_domain_subset hWO hzr) (backgroundDemandAt_refines hWO ((A_base.test i).ownerRegion_weaken_subset hWO) hdem) hd,
      fun sign l l' hjl word hw hzr => h.2.2.1 sign l l' hjl word
        (hderivatives hw) ((A_base.test i).weaken_domain_subset hWO hzr),
      fun sign l l' hjl hll hzr =>
        h.2.2.2 sign l l' hjl hll ((A_base.test i).weaken_domain_subset hWO hzr)⟩

end Hilbert16.Blueprint
