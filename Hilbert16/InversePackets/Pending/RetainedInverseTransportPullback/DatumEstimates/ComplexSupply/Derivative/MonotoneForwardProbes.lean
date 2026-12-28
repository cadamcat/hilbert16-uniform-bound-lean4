import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Ordinary probes on monotone derivative plans

Source: 03-separation.tex:91–112,1146–1166,1288–1299,1335–1374;
04-calculus.tex:46–77,245–313,704–790.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

theorem representativeAt_value_eq (D : PacketData C) (K : DerivativeConstruction C S slot)
    {d : ℕ} {g₁ g₂ : LiftedFunction Tag d} {lift₁ lift₂ : Tag} {x : ComplexSpace d}
    (hg : g₁ = g₂) (hlift : lift₁ = lift₂)
    (r₁ : RepresentativeAt g₁ lift₁ x) (r₂ : RepresentativeAt g₂ lift₂ x) :
    r₁.value = r₂.value := by
  cases hg
  cases hlift
  exact g₁.overlap r₁.representative r₂.representative
    (r₁.same_lift.trans r₂.same_lift.symm) ⟨r₁.contains, r₂.contains⟩

/-- A regime of the derivative core is a regime of the packet at the same points.
The restriction puts every derivative real point in the packet's real domain, and the
logarithms and backgrounds are the same lifted functions. -/
def sourceRegime (D : PacketData C) (K : DerivativeConstruction C S slot)
    (A : PacketRegimeWitness K.core) : PacketRegimeWitness C where
  point := A.point
  admissible q := K.restriction.real_subset (A.admissible q)
  ordinary_converges := A.ordinary_converges
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale q i := by
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    have hg : K.core.logarithm true K.core.firstBand i = C.logarithm true C.firstBand i := by
      rw [K.restriction.logarithm, hband]
    have hlift : K.core.realLift (A.point q) = C.realLift (A.point q) :=
      congrFun K.restriction.lift (A.point q)
    have heq := representativeAt_value_eq D K hg hlift
      (K.core.realLogarithm (A.point q) (A.admissible q) i)
      (C.realLogarithm (A.point q) (K.restriction.real_subset (A.admissible q)) i)
    rw [A.flag_scale q i, heq]
  flag_background q i := by
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    have hg : K.core.background true K.core.firstBand i = C.background true C.firstBand i := by
      rw [K.restriction.background, hband]
    have hlift : K.core.realLift (A.point q) = C.realLift (A.point q) :=
      congrFun K.restriction.lift (A.point q)
    have heq := representativeAt_value_eq D K hg hlift
      (K.core.realBackground (A.point q) (A.admissible q) i)
      (C.realBackground (A.point q) (K.restriction.real_subset (A.admissible q)) i)
    rw [A.flag_background q i, heq]

/-- Targets of the packet, read on the derivative core. The points already lie in the
derivative real domain, and the logarithms and backgrounds are the packet's. -/
def derivTargets (K : DerivativeConstruction C S slot)
    {R O : PacketRequest m n k b} (hord : R.ordinary = O.ordinary)
    (T : PacketTargets C O) : PacketTargets K.core R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible q := K.room (T.point_admissible q)
  lift := T.lift
  lift_real q := (T.lift_real q).trans (congrFun K.restriction.lift.symm (T.point q))
  central q := by
    simpa only [(T.lift_real q).trans (congrFun K.restriction.lift.symm (T.point q))] using
      K.core.realCentral (T.point q) (K.room (T.point_admissible q))
  logarithm q i :=
    (T.logarithm q i).cast (congrArg (fun L => L true T.firstBand i) K.restriction.logarithm.symm)
  background q i :=
    (T.background q i).cast (congrArg (fun B => B true T.firstBand i) K.restriction.background.symm)
  logarithm_real q i := by
    simpa only [RepresentativeAt.cast_value] using T.logarithm_real q i
  background_real q i := by
    simpa only [RepresentativeAt.cast_value] using T.background_real q i
  ordinary_range q := by
    simpa [hord] using T.ordinary_range q
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale q i := by
    simpa only [RepresentativeAt.cast_value] using T.flag_scale q i
  flag_background q i := by
    simpa only [RepresentativeAt.cast_value] using T.flag_background q i

/-- Ordinary probes of the derivative packet, for every compact neighbourhood of the germ point.
Source: 03-separation.tex:1146–1166,1288–1299; 04-calculus.tex:704–790. -/
theorem deriv_probes (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn) :
    ∀ Kset : Set (ComplexSpace n), IsCompact Kset → Kset ∈ nhds (fun j => (b j : ℂ)) →
      CertifiedRequestProbeGrowthClause (derivativeMonotoneAvailability D K reads hcover)
        D.uniform_forward_anchors.rateConstant (derivativeMonotoneGrowthBound D K)
        (D.uniform_forward_anchors.TransportCertificate (V' := derivativeMonotoneAvailability D K reads hcover)
          DerivativeMonotoneHistory.baseHistory D.uniform_forward_anchors.rateConstant (derivativeMonotoneGrowthBound D K))
        Kset := by
  intro Kset hK hKn A p M R₀ hR₀
  have hbaseJoins : (derivativeMonotoneBaseRequest D K R₀).retainedJoins = ∅ := by
    change (K.evaluationMap.prepare (derivativeMonotoneSrc K R₀)).retainedJoins = ∅
    have hjoins0 := (derivativeMonotonePrepared_controlsLoose K R₀).retainedJoins
    rw [← derivativeMonotoneSrc] at hjoins0
    rw [hjoins0, hR₀]
  obtain ⟨room, hopen, hb, huse⟩ :=
    D.uniform_forward_anchors.forward_families.probes Kset hK hKn (sourceRegime D K A) p M
      (derivativeMonotoneBaseRequest D K R₀) hbaseJoins
  refine ⟨room, hopen, hb, ?_⟩
  intro t ht hconstraint
  obtain ⟨R₁b, Rb, S₀, T₀, lead, hGext, hRef, hjoins, hlarge, hsmall, hlead0, hlead,
      hanchors, hord, hinput, hlift, happrox, hsub, hcert, hgrowth, hVOP, hindex⟩ :=
    huse t ht hconstraint
  have hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K R₀)).Refines Rb := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact hGext.refines.trans hRef
  have hGEp : (K.evaluationMap.prepare (derivativeMonotoneRaised D K R₀)).GrowthExtension R₁b := by
    rw [derivativeMonotoneRaisedPrep_eq]
    exact hGext
  have hjo : Rb.retainedJoins = R₀.retainedJoins := by
    rw [hjoins, hR₀]
  have hside : K.evaluationMap.sideNeed (derivativeMonotoneRaised D K R₀)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K R₀))) ≤
      (derivativeMonotoneRaised D K R₀).minimumSideWeight := by
    change K.evaluationMap.sideNeed ((derivativeMonotoneSrc K R₀).raiseSideWeight _) _ ≤
      max (derivativeMonotoneSrc K R₀).minimumSideWeight (derivativeMonotoneRaise D K R₀)
    rw [K.evaluationMap.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have hshape : (derivativeMonotoneBaseRequest D K R₀).SameGrowthShape
      (K.evaluationMap.prepare (derivativeMonotoneSrc K R₀)) := by
    unfold derivativeMonotoneBaseRequest
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hconst := D.uniform_forward_anchors.growthBound_sameShape _ _ hshape
  have hgrF : PacketLabelGrowth S₀.family S₀.evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K R₀))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K R₀))) := by
    have hg := (hgrowth _ hGext).1
    rw [hconst, ← derivativeMonotoneRaisedPrep_eq] at hg
    exact hg
  have hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₀.history q)).family
      (D.availability.state (S₀.history q)).evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K R₀))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K R₀))) := by
    intro q
    have hg := (hgrowth _ hGext).2 q
    rw [hconst, ← derivativeMonotoneRaisedPrep_eq] at hg
    exact hg
  let S' := derivFamilyOf D K reads hcover S₀ hpr hjo hgr hgrF hside
  let Rout := (derivativeMonotoneRaised D K R₀).overlay Rb
  let R₁ : PacketRequest m n k b := { R₀ with ordinary := Rb.ordinary }
  have hRoom : Rb.ordinary.smaller ⊆ R₀.ordinary.smaller ∧
      Rb.ordinary.larger ⊆ R₀.ordinary.larger := by
    have hSrc := (derivativeMonotoneSrc_growthExtension K R₀).refines
    have hPrep := K.evaluationMap.refines (derivativeMonotoneSrc K R₀)
    have hsmall : Rb.ordinary.smaller ⊆ R₀.ordinary.smaller :=
      hRef.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hPrep.2.2.2.2.2.2.2.2.2.2.2.1.trans hSrc.2.2.2.2.2.2.2.2.2.2.2.1))
    have hlarge : Rb.ordinary.larger ⊆ R₀.ordinary.larger :=
      hRef.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (hPrep.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hSrc.2.2.2.2.2.2.2.2.2.2.2.2.1))
    exact ⟨hsmall, hlarge⟩
  have hGE₁ : R₀.GrowthExtension R₁ := by
    refine ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
        fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, hRoom.1, hRoom.2, fun _ h => h⟩,
      rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hitems := derivRaised_item_superset D K R₀
  have hSrc := (derivativeMonotoneSrc_growthExtension K R₀).refines
  have hPrep := K.evaluationMap.refines (derivativeMonotoneSrc K R₀)
  have hRef₁ : R₁.Refines Rout := by
    have hsideW : R₀.minimumSideWeight ≤ Rb.minimumSideWeight :=
      hSrc.2.2.2.2.1.trans (hPrep.2.2.2.2.1.trans
        ((le_max_left _ (derivativeMonotoneRaise D K R₀)).trans
          (hGext.refines.2.2.2.2.1.trans hRef.2.2.2.2.1)))
    have heps : ∀ j, Rb.maximumJoinEpsilon j ≤ R₀.maximumJoinEpsilon j := by
      intro j
      exact (hRef.2.2.2.2.2.1 j).trans ((hGext.refines.2.2.2.2.2.1 j).trans
        ((hPrep.2.2.2.2.2.1 j).trans (hSrc.2.2.2.2.2.1 j)))
    have hjet : R₀.jetOrder ≤ Rb.jetOrder :=
      hSrc.2.2.2.2.2.2.2.2.1.trans (hPrep.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.1.trans hRef.2.2.2.2.2.2.2.2.1))
    have htaylor : R₀.taylorOrder ≤ Rb.taylorOrder :=
      hSrc.2.2.2.2.2.2.2.2.2.1.trans (hPrep.2.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.2.1.trans hRef.2.2.2.2.2.2.2.2.2.1))
    have hback : R₀.backstep ≤ Rb.backstep :=
      hSrc.2.2.2.2.2.2.2.2.2.2.1.trans (hPrep.2.2.2.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.2.2.2.1.trans hRef.2.2.2.2.2.2.2.2.2.2.1))
    have hnorm : R₀.normalizations ⊆ Rb.normalizations :=
      hSrc.2.2.2.2.2.2.2.1.trans (hPrep.2.2.2.2.2.2.2.1.trans
        (hGext.refines.2.2.2.2.2.2.2.1.trans hRef.2.2.2.2.2.2.2.1))
    have hreq : ∀ U ∈ R₀.ordinaryDomainRequirements, U ∈ Rb.ordinaryDomainRequirements := by
      intro U hU
      exact hRef.2.2.2.2.2.2.2.2.2.2.2.2.2 U
        (hGext.refines.2.2.2.2.2.2.2.2.2.2.2.2.2 U
          (hPrep.2.2.2.2.2.2.2.2.2.2.2.2.2 U
            (hSrc.2.2.2.2.2.2.2.2.2.2.2.2.2 U hU)))
    exact ⟨hitems.1, fun j hj => by simpa [R₁, Rout, hR₀, hjoins] using hj, hitems.2.2.2,
      hitems.2.1, hsideW, heps, hitems.2.2.1, hnorm, hjet, htaylor, hback, subset_rfl, subset_rfl,
      hreq⟩
  let T' := derivTargets K (show Rout.ordinary = Rb.ordinary from rfl) T₀
  have hImg : S₀.ImageAlong DerivativeMonotoneHistory.baseHistory S' :=
    ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
  refine ⟨R₁, Rout, S', T', lead, hGE₁, hRef₁, ?_, ?_, ?_, hlead0, hlead, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
  · simpa [Rout, PacketRequest.overlay] using hjoins
  · simpa [Rout, PacketRequest.overlay] using hlarge
  · simpa [Rout, PacketRequest.overlay] using hsmall
  · intro q
    calc (S'.family.test q).path.anchor = (S₀.family.test q).path.anchor := rfl
      _ = (S₀.family.test q).workingAnchor := hanchors q
      _ = (S'.family.test q).workingAnchor := rfl
  · intro q j
    simpa [T', derivTargets] using hord q j
  · intro q
    have hIn := PacketTest.weaken_input (S₀.family.test q)
      (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivativeMonotoneRaised D K R₀)).trans hpr))
    calc (S'.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ)
        = (S₀.family.test q).input (((S'.family.test q).workingAnchor + lead q : ℝ) : ℂ) :=
          congrFun hIn _
      _ = (S₀.family.test q).input (((S₀.family.test q).workingAnchor + lead q : ℝ) : ℂ) := by rfl
      _ = fun j => (T₀.point q j : ℂ) := hinput q
      _ = fun j => (T'.point q j : ℂ) := rfl
  · intro q
    have hband : K.core.firstBand = C.firstBand :=
      Fin.ext (K.core.firstBand_zero.trans C.firstBand_zero.symm)
    calc (S'.evaluation q).lift true K.core.firstBand
        = (K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q)).lift true K.core.firstBand := rfl
      _ = (S₀.evaluation q).lift true K.core.firstBand := by
          rw [K.evaluationMap.evaluateOverlay_lift hpr (S₀.evaluation q)]
      _ = (S₀.evaluation q).lift true C.firstBand := by rw [hband]
      _ = T₀.lift q := hlift q
      _ = T'.lift q := rfl
  · intro r ε hr hε
    exact happrox r ε hr hε
  · intro q z
    exact hsub q z
  · exact ⟨⟨Rb, S₀, hImg, hcert⟩, fun L hL => by
      rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
      exact derivOverlay_labelGrowth D K S₀ hpr hGEp hgrowth hl hu ht hd⟩
  · intro L hL
    have hitemsL : L.labels ⊆ (derivativeMonotoneRaised D K R₀).labels ∧
        (∀ u ∈ L.domainUses, u ∈ (derivativeMonotoneRaised D K R₀).domainUses) ∧
        (∀ t ∈ L.transitions, t ∈ (derivativeMonotoneRaised D K R₀).transitions) ∧
        L.derivatives ⊆ (derivativeMonotoneRaised D K R₀).derivatives := by
      rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
      exact ⟨hl.trans hitems.1, fun u huU => hitems.2.1 u (hu u huU),
        fun tr htr => hitems.2.2.1 tr (ht tr htr), hd.trans hitems.2.2.2⟩
    rcases hitemsL with ⟨hl, hu, htr, hd⟩
    refine ⟨derivOverlay_labelGrowth D K S₀ hpr hGEp hgrowth hl hu htr hd, ?_⟩
    intro q
    exact derivHistory_state_growth D K (S'.history q) hGEp
      (fun L' hL' => (hgrowth L' hL').2 q) hl hu htr hd
  · have hOv := (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))
    have rooms (q : ℕ) (sign : Bool) (j : Fin m) :
        (S'.family.test q).geometry.room sign j = (S₀.family.test q).geometry.room sign j :=
      (S₀.family.test q).weaken_room_of_backstep hOv rfl sign j
    have starts (q : ℕ) : (S'.family.test q).geometry.commonStart =
        (S₀.family.test q).geometry.commonStart :=
      (S₀.family.test q).weaken_commonStart_of_backstep hOv rfl
    unfold SelectedHistoryFamily.ValueOffsetProfile
    simp only [rooms, starts]
    exact hVOP
  · rcases hindex with ⟨index, hmono, hfree⟩
    exact ⟨index, hmono, fun q => hfree q⟩


end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
