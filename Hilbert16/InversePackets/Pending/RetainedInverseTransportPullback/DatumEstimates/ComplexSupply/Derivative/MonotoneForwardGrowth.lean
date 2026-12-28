import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneAvailability
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
/-! # Selected families and growth on monotone derivative plans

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

/-- The derivative family over a base family `S₀` of request `Q`, on the overlay of the derivative
request `r`. Its histories are those of `S₀` read on `r`; its tests are the base tests weakened
along the overlay, its evaluations the overlay evaluations of the base ones, and its bounds the
base bounds transported by `boundsOfBase`. -/
def derivFamilyOf (D : PacketData C) (K : DerivativeConstruction C S slot)
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    {rate : ℝ} {r Q : PacketRequest m n k b}
    (S₀ : SelectedHistoryFamily D.availability rate Q)
    (hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).Refines Q)
    (hjo : Q.retainedJoins = r.retainedJoins)
    (hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₀.history q)).family
      (D.availability.state (S₀.history q)).evaluation
      (K.evaluationMap.prepare (derivativeMonotoneRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r))))
    (hgrF : PacketLabelGrowth S₀.family S₀.evaluation (K.evaluationMap.prepare (derivativeMonotoneRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r))))
    (hside : K.evaluationMap.sideNeed (derivativeMonotoneRaised D K r)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K r))) ≤
      (derivativeMonotoneRaised D K r).minimumSideWeight) :
    SelectedHistoryFamily (derivativeMonotoneAvailability D K reads hcover) rate ((derivativeMonotoneRaised D K r).overlay Q) where
  family := S₀.family.weaken
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr)) rfl
  evaluation q := K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q)
  bounds := (K.evaluationMap.boundsOfBase ℕ (derivativeMonotoneRaised D K r) Q hpr S₀.family S₀.evaluation _
    S₀.bounds hgrF hside).choose
  history q :=
    { request := r
      baseHistory := S₀.history q
      prep_refines := by rw [S₀.request q]; exact hpr
      joins_eq := by rw [S₀.request q]; exact hjo
      growth := hgr q }
  request q := by
    change (derivativeMonotoneRaised D K r).overlay (D.availability.state (S₀.history q)).request = _
    rw [S₀.request q]
  tests q := PacketTest.weaken_heq (S₀.request q)
    (congrArg (fun X => (derivativeMonotoneRaised D K r).overlay X) (S₀.request q)) (S₀.tests q)
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans
      (show (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).Refines
        (D.availability.state (S₀.history q)).request by rw [S₀.request q]; exact hpr)))
    (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))
  lifts q := (K.evaluationMap.evaluateOverlay_lift _ _).trans
    ((S₀.lifts q).trans (K.evaluationMap.evaluateOverlay_lift hpr _).symm)
  forward := S₀.forward
  clock_split := S₀.clock_split
  controls :=
    { start := S₀.controls.start
      start_bound := fun q => ((S₀.family.test q).weaken_commonStart_of_backstep
        (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr)) rfl).le.trans (S₀.controls.start_bound q)
      path_bound := S₀.controls.path_bound
      polylogPower := S₀.controls.polylogPower
      polylog_bound := S₀.controls.polylog_bound
      bufferPower := S₀.controls.bufferPower
      buffer_bound := S₀.controls.buffer_bound
      sideWeight := S₀.controls.sideWeight
      side_weight_bound := S₀.controls.side_weight_bound
      epsilon := S₀.controls.epsilon
      epsilon_positive := S₀.controls.epsilon_positive
      epsilon_fixed := S₀.controls.epsilon_fixed }
  anchors_far := S₀.anchors_far
  rate := fun q i u hu => S₀.rate q i u
      (((S₀.family.test q).commonStart_le_weakenCut (PacketRequest.overlay_refines_right ((K.evaluationMap.refines _).trans hpr))).trans_lt hu)

/-- The request `R` with the labels, uses, transitions and words of `L`. -/
def withGrowthShape (R L : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := L.labels
    domainUses := L.domainUses
    transitions := L.transitions
    derivatives := L.derivatives
    derivatives_sublist := L.derivatives_sublist }

theorem withGrowthShape_same (R L : PacketRequest m n k b) :
    (withGrowthShape R L).SameGrowthShape L :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Copying a smaller item list onto `R` is a growth extension of `R` when those items are `R`'s. -/
theorem withGrowthShape_growthExtension {R L : PacketRequest m n k b}
    (hl : L.labels ⊆ R.labels) (hu : ∀ u ∈ L.domainUses, u ∈ R.domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ R.transitions) (hd : L.derivatives ⊆ R.derivatives) :
    (withGrowthShape R L).GrowthExtension R := by
  refine ⟨⟨hl, Finset.Subset.refl _, hd, hu, le_rfl, fun _ => le_rfl, ht, Finset.Subset.refl _,
      le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩,
    rfl, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Raising the side weight of a growth extension, when the raised weight still fits. -/
theorem growthExtension_raise_le {L R : PacketRequest m n k b} (h : L.GrowthExtension R)
    (W : ℝ) (hside : (L.raiseSideWeight W).minimumSideWeight ≤ R.minimumSideWeight) :
    (L.raiseSideWeight W).GrowthExtension R := by
  rcases h with ⟨href, hj, hd, he, hn, hjet, htay, hb, ha, hs, hc⟩
  rcases href with ⟨hl, hjo, hder, hu, -, heps, htr, hno, hjet', ht', hb', hsm, hlg, hreq⟩
  exact ⟨⟨hl, hjo, hder, hu, hside, heps, htr, hno, hjet', ht', hb', hsm, hlg, hreq⟩,
    hj, hd, he, hn, hjet, htay, hb, ha, hs, hc⟩

/-- The raised derivative request keeps every item of its input. -/
theorem derivRaised_item_superset (D : PacketData C) (K : DerivativeConstruction C S slot)
    (r : PacketRequest m n k b) :
    r.labels ⊆ (derivativeMonotoneRaised D K r).labels ∧
      (∀ u ∈ r.domainUses, u ∈ (derivativeMonotoneRaised D K r).domainUses) ∧
      (∀ t ∈ r.transitions, t ∈ (derivativeMonotoneRaised D K r).transitions) ∧
      r.derivatives ⊆ (derivativeMonotoneRaised D K r).derivatives := by
  rcases (derivativeMonotoneControlPlan K r).refines with
    ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
  exact ⟨hl, hu, ht, hd⟩

/-- A growth constant `L ↦ gt L (g (prep L))` reads only the shape of `L`. -/
theorem growthTransport_sameShape {gt : PacketRequest m n k b → ℝ → ℝ}
    {prep : PacketRequest m n k b → PacketRequest m n k b}
    (hinv : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
      (∀ K, gt L K = gt L' K) ∧ (prep L).SameGrowthShape (prep L'))
    {g : PacketRequest m n k b → ℝ}
    (hg : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → g L = g L')
    (L L' : PacketRequest m n k b) (h : L.SameGrowthShape L') :
    gt L (g (prep L)) = gt L' (g (prep L')) := by
  obtain ⟨h1, h2⟩ := hinv L L' h
  rw [h1 (g (prep L)), hg (prep L) (prep L') h2]

theorem requestedBackground_of_uses {L L' : PacketRequest m n k b}
    (hu : L.domainUses = L'.domainUses) {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : RequestedBackgroundLabel L sign j α l) : RequestedBackgroundLabel L' sign j α l := by
  unfold RequestedBackgroundLabel at h ⊢
  rw [← hu]
  exact h

/-- Label growth at one constant passes to a request of the same shape. -/
theorem labelGrowth_of_sameShape {Q : PacketCore Tag F n b}
    {R L L' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation Q (A.test i)} {K : ℝ}
    (h : L.SameGrowthShape L') (hL' : PacketLabelGrowth A E L' K) : PacketLabelGrowth A E L K := by
  exact PacketLabelGrowth.of_sameShape h hL'

/-- Label growth of a base family at extensions of `Rb`, read on the derivative overlay of `r`. -/
theorem derivOverlay_labelGrowth (D : PacketData C) (K : DerivativeConstruction C S slot)
    {r Q Rb : PacketRequest m n k b} {rate : ℝ}
    (S₀ : SelectedHistoryFamily D.availability rate Q)
    (hpr : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).Refines Q)
    (hGE : (K.evaluationMap.prepare (derivativeMonotoneRaised D K r)).GrowthExtension Rb)
    (hGr : S₀.GrowthAt Rb D.uniform_forward_anchors.growthBound)
    {L : PacketRequest m n k b}
    (hl : L.labels ⊆ (derivativeMonotoneRaised D K r).labels)
    (hu : ∀ u ∈ L.domainUses, u ∈ (derivativeMonotoneRaised D K r).domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ (derivativeMonotoneRaised D K r).transitions)
    (hd : L.derivatives ⊆ (derivativeMonotoneRaised D K r).derivatives) :
    PacketLabelGrowth
      (S₀.family.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivativeMonotoneRaised D K r)).trans hpr)) rfl)
      (fun q => K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q))
      L (derivativeMonotoneGrowthBound D K L) := by
  let Rₑ := derivativeMonotoneRaised D K r
  let L₀ := withGrowthShape Rₑ L
  have hL₀ : L₀.GrowthExtension Rₑ := withGrowthShape_growthExtension hl hu ht hd
  have hprep : (K.evaluationMap.prepare L₀).GrowthExtension Rb :=
    (K.evaluationMap.prepare_growthExtension _ _ hL₀).trans hGE
  have hbase := (hGr _ hprep).1
  have hgrow := K.evaluationMap.growthOfBase ℕ Rₑ Q hpr S₀.family S₀.evaluation L₀
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare L₀)) hL₀ hbase
  have hconst := growthTransport_sameShape K.evaluationMap.growthControlInvariant
    D.uniform_forward_anchors.growthBound_sameShape L₀ L (withGrowthShape_same Rₑ L)
  rw [hconst] at hgrow
  exact labelGrowth_of_sameShape
    ⟨(withGrowthShape_same Rₑ L).1.symm, (withGrowthShape_same Rₑ L).2.1.symm,
      (withGrowthShape_same Rₑ L).2.2.1.symm, (withGrowthShape_same Rₑ L).2.2.2.symm⟩ hgrow

/-- The same growth on one derivative history state. -/
theorem derivHistory_state_growth (D : PacketData C) (K : DerivativeConstruction C S slot)
    (h : DerivativeMonotoneHistory D K) {Rb : PacketRequest m n k b}
    (hGE : (K.evaluationMap.prepare (derivativeMonotoneRaised D K h.request)).GrowthExtension Rb)
    (hGr : ∀ L : PacketRequest m n k b, L.GrowthExtension Rb →
      PacketLabelGrowth (D.availability.state h.baseHistory).family
        (D.availability.state h.baseHistory).evaluation L
        (D.uniform_forward_anchors.growthBound L))
    {L : PacketRequest m n k b}
    (hl : L.labels ⊆ (derivativeMonotoneRaised D K h.request).labels)
    (hu : ∀ u ∈ L.domainUses, u ∈ (derivativeMonotoneRaised D K h.request).domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ (derivativeMonotoneRaised D K h.request).transitions)
    (hd : L.derivatives ⊆ (derivativeMonotoneRaised D K h.request).derivatives) :
    PacketLabelGrowth (DerivativeMonotoneHistory.state h).family (DerivativeMonotoneHistory.state h).evaluation L
      (derivativeMonotoneGrowthBound D K L) := by
  let Rₑ := derivativeMonotoneRaised D K h.request
  let L₀ := withGrowthShape Rₑ L
  have hL₀ : L₀.GrowthExtension Rₑ := withGrowthShape_growthExtension hl hu ht hd
  have hprep : (K.evaluationMap.prepare L₀).GrowthExtension Rb :=
    (K.evaluationMap.prepare_growthExtension _ _ hL₀).trans hGE
  have hbase := hGr _ hprep
  have hgrow := K.evaluationMap.growthOfBase Unit Rₑ _ h.prep_refines
    (D.availability.state h.baseHistory).family
    (D.availability.state h.baseHistory).evaluation L₀
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare L₀)) hL₀ hbase
  have hconst := growthTransport_sameShape K.evaluationMap.growthControlInvariant
    D.uniform_forward_anchors.growthBound_sameShape L₀ L (withGrowthShape_same Rₑ L)
  rw [hconst] at hgrow
  exact labelGrowth_of_sameShape
    ⟨(withGrowthShape_same Rₑ L).1.symm, (withGrowthShape_same Rₑ L).2.1.symm,
      (withGrowthShape_same Rₑ L).2.2.1.symm, (withGrowthShape_same Rₑ L).2.2.2.symm⟩ hgrow

/-- Items of a growth extension of `R'` sit in the raised derivative request of
`{ R' with ordinary := ρ.ordinary }`. -/
theorem growthExtension_items_raised (D : PacketData C) (K : DerivativeConstruction C S slot)
    {ρ R' L : PacketRequest m n k b} (hL : L.GrowthExtension R') :
    L.labels ⊆ (derivativeMonotoneRaised D K { R' with ordinary := ρ.ordinary }).labels ∧
      (∀ u ∈ L.domainUses,
        u ∈ (derivativeMonotoneRaised D K { R' with ordinary := ρ.ordinary }).domainUses) ∧
      (∀ t ∈ L.transitions,
        t ∈ (derivativeMonotoneRaised D K { R' with ordinary := ρ.ordinary }).transitions) ∧
      L.derivatives ⊆ (derivativeMonotoneRaised D K { R' with ordinary := ρ.ordinary }).derivatives := by
  rcases derivRaised_item_superset D K { R' with ordinary := ρ.ordinary } with ⟨hl, hu, ht, hd⟩
  rcases hL.refines with ⟨hl', -, hd', hu', -, -, ht', -, -, -, -, -, -, -⟩
  exact ⟨hl'.trans hl, fun u h => hu u (hu' u h), fun t h => ht t (ht' t h), hd'.trans hd⟩


end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
