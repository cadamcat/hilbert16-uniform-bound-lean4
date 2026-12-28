import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.Separation.SuccessorFamilies
/-! # Certified data of the derivative packets

When a datum is certified through points, so is the datum of its derivative: for a lower derivative request, the base datum is
asked at the prepared and raised derivative request; its certified family through the points, read on the derivative overlay,
is a certified family of the derivative, since the derivative certifies exactly the images of certified base families. The
overlay keeps the controls, the paths, the anchors, the inputs, the lifts and the rooms of the base family, and label growth
reads only the shape of a request. So the data of the packets of all words are certified through points.
Source: `03-separation.tex:78–112,1211–1287,1335–1392`; `04-calculus.tex:34–90,245–313,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A request with the labels, uses, transitions and words of another. -/
def withShapeOf (R L : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := L.labels
    domainUses := L.domainUses
    transitions := L.transitions
    derivatives := L.derivatives
    derivatives_sublist := L.derivatives_sublist }

/-- Copying fewer items onto a request is a growth extension of it. -/
theorem withShapeOf_growthExtension {R L : PacketRequest m n k b}
    (hl : L.labels ⊆ R.labels) (hu : ∀ u ∈ L.domainUses, u ∈ R.domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ R.transitions) (hd : L.derivatives ⊆ R.derivatives) :
    (withShapeOf R L).GrowthExtension R :=
  ⟨⟨hl, Finset.Subset.refl _, hd, hu, le_rfl, fun _ => le_rfl, ht, Finset.Subset.refl _,
      le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩,
    rfl, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Label growth at the extensions of a request gives label growth at every request refining it, on the family and on its
states, when the growth constant reads only the shape. -/
theorem growth_of_refines {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rate : ℝ} {Q R₀ P : PacketRequest m n k b} (S₀ : SelectedHistoryFamily V rate Q)
    {g : PacketRequest m n k b → ℝ} (hG : S₀.GrowthAt R₀ g)
    (hg : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → g L = g L') (hP : P.Refines R₀) :
    PacketLabelGrowth S₀.family S₀.evaluation P (g P) ∧
      ∀ q, PacketLabelGrowth (V.state (S₀.history q)).family (V.state (S₀.history q)).evaluation P (g P) := by
  rcases hP with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
  obtain ⟨h1, h2⟩ := hG _ (withShapeOf_growthExtension hl hu ht hd)
  have hs : (withShapeOf R₀ P).SameGrowthShape P := ⟨rfl, rfl, rfl, rfl⟩
  have hsym : P.SameGrowthShape (withShapeOf R₀ P) := ⟨rfl, rfl, rfl, rfl⟩
  rw [hg _ _ hs] at h1 h2
  exact ⟨PacketLabelGrowth.of_sameShape hsym h1, fun q => PacketLabelGrowth.of_sameShape hsym (h2 q)⟩

variable {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}

/-- The derivative growth constant reads only the shape. -/
theorem derivGrowthBound_sameShape (D : PacketData C) (K : DerivativeConstruction C S slot) {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') : derivGrowthBound D K L = derivGrowthBound D K L' := by
  obtain ⟨h1, h2⟩ := K.evaluationMap.growthControlInvariant L L' h
  unfold derivGrowthBound
  rw [h1, D.uniform_forward_anchors.growthBound_sameShape _ _ h2]

/-- Label growth of a base family at the requests refining its request, read on the derivative overlay. -/
theorem derivOverlay_growth_of_refines (D : PacketData C) (K : DerivativeConstruction C S slot) {r Q : PacketRequest m n k b}
    {rate : ℝ} (S₀ : SelectedHistoryFamily D.availability rate Q)
    (hpr : (K.evaluationMap.prepare (derivRaised D K r)).Refines Q)
    (hGr : ∀ P : PacketRequest m n k b, P.Refines Q →
      PacketLabelGrowth S₀.family S₀.evaluation P (D.uniform_forward_anchors.growthBound P))
    {L : PacketRequest m n k b} (hl : L.labels ⊆ (derivRaised D K r).labels)
    (hu : ∀ u ∈ L.domainUses, u ∈ (derivRaised D K r).domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ (derivRaised D K r).transitions)
    (hd : L.derivatives ⊆ (derivRaised D K r).derivatives) :
    PacketLabelGrowth
      (S₀.family.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines (derivRaised D K r)).trans hpr)) rfl)
      (fun q => K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q))
      L (derivGrowthBound D K L) := by
  let Rₑ := derivRaised D K r
  let L₀ := withShapeOf Rₑ L
  have hL₀ : L₀.GrowthExtension Rₑ := withShapeOf_growthExtension hl hu ht hd
  have hprep : (K.evaluationMap.prepare L₀).Refines Q :=
    (K.evaluationMap.prepare_growthExtension _ _ hL₀).refines.trans hpr
  have hgrow := K.evaluationMap.growthOfBase ℕ Rₑ Q hpr S₀.family S₀.evaluation L₀
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare L₀)) hL₀ (hGr _ hprep)
  have hconst : derivGrowthBound D K L₀ = derivGrowthBound D K L := derivGrowthBound_sameShape D K ⟨rfl, rfl, rfl, rfl⟩
  change PacketLabelGrowth _ _ L₀ (derivGrowthBound D K L₀) at hgrow
  rw [hconst] at hgrow
  exact PacketLabelGrowth.of_sameShape (L' := L₀) ⟨rfl, rfl, rfl, rfl⟩ hgrow

/-- The same growth on one derivative history state. -/
theorem derivState_growth_of_refines (D : PacketData C) (K : DerivativeConstruction C S slot) (h : DerivHistory D K)
    {Q : PacketRequest m n k b} (hpr : (K.evaluationMap.prepare (derivRaised D K h.request)).Refines Q)
    (hGr : ∀ P : PacketRequest m n k b, P.Refines Q →
      PacketLabelGrowth (D.availability.state h.baseHistory).family (D.availability.state h.baseHistory).evaluation P
        (D.uniform_forward_anchors.growthBound P))
    {L : PacketRequest m n k b} (hl : L.labels ⊆ (derivRaised D K h.request).labels)
    (hu : ∀ u ∈ L.domainUses, u ∈ (derivRaised D K h.request).domainUses)
    (ht : ∀ t ∈ L.transitions, t ∈ (derivRaised D K h.request).transitions)
    (hd : L.derivatives ⊆ (derivRaised D K h.request).derivatives) :
    PacketLabelGrowth (DerivHistory.state h).family (DerivHistory.state h).evaluation L (derivGrowthBound D K L) := by
  let Rₑ := derivRaised D K h.request
  let L₀ := withShapeOf Rₑ L
  have hL₀ : L₀.GrowthExtension Rₑ := withShapeOf_growthExtension hl hu ht hd
  have hprep : (K.evaluationMap.prepare L₀).Refines Q :=
    (K.evaluationMap.prepare_growthExtension _ _ hL₀).refines.trans hpr
  have hgrow := K.evaluationMap.growthOfBase Unit Rₑ _ h.prep_refines
    (D.availability.state h.baseHistory).family (D.availability.state h.baseHistory).evaluation L₀
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare L₀)) hL₀ (hGr _ hprep)
  have hconst : derivGrowthBound D K L₀ = derivGrowthBound D K L := derivGrowthBound_sameShape D K ⟨rfl, rfl, rfl, rfl⟩
  change PacketLabelGrowth _ _ L₀ (derivGrowthBound D K L₀) at hgrow
  rw [hconst] at hgrow
  exact PacketLabelGrowth.of_sameShape (L' := L₀) ⟨rfl, rfl, rfl, rfl⟩ hgrow

/-! ### Families on the same tests -/

section Same

variable {C₁ C₂ : PacketCore Tag F n b}

/-- Two tests with the same paths, working anchors, ordinary values, geometry errors and rooms. -/
def SameTests {R R' : PacketRequest m n k b} (T : PacketTest F n b R) (U : PacketTest F n b R') : Prop :=
  T.path = U.path ∧ T.workingAnchor = U.workingAnchor ∧ T.ordinary.value = U.ordinary.value ∧
    T.geometry.error = U.geometry.error ∧ ∀ sign j, T.geometry.room sign j = U.geometry.room sign j

theorem SameTests.trans {R R' R'' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {V : PacketTest F n b R''} (h : SameTests T U) (h' : SameTests U V) : SameTests T V :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    fun sign j => (h.2.2.2.2 sign j).trans (h'.2.2.2.2 sign j)⟩

/-- A certified test keeps its clauses on a test with the same path, anchor, ordinary values, error and rooms and the same lifts. -/
theorem CertifiedPointClauses.of_same {R R₀ R₁ : PacketRequest m n k b} {O : PacketTest F n b R} {lift : Bool → Fin m → Tag}
    {T : PacketTest F n b R₀} {ET : PacketEvaluation C₁ T} {T' : PacketTest F n b R₁} {ET' : PacketEvaluation C₂ T'}
    {sign : Bool} {j : Fin m} {z : ℂ} (h : CertifiedPointClauses O lift T ET sign j z) (same : SameTests T' T)
    (lifts : ET'.lift = ET.lift) : CertifiedPointClauses O lift T' ET' sign j z := by
  obtain ⟨path, -, value, error, rooms⟩ := same
  obtain ⟨c1, c2, c3, cl, c4, c5, c6⟩ := h
  refine ⟨?_, lifts.trans c2, fun l => ?_, fun l => by rw [path]; exact cl l, ?_, ?_, fun hj up => ?_⟩
  · show Fin.append (T'.ordinary.value z) (fun j => Complex.exp (T'.path.freeLog z j)) = _
    rw [value, path]
    exact c1
  · rw [path]
    exact c3 l
  · rw [rooms]
    exact c4
  · rw [error]
    exact c5
  · obtain ⟨d1, d2⟩ := c6 hj up
    refine ⟨by rw [rooms]; exact d1, ?_⟩
    show Fin.append (T'.ordinary.value _) (fun j => Complex.exp (T'.path.freeLog _ j)) = _
    rw [value, path]
    exact d2

/-- A family of selected histories follows another: the same tests, the same lifts, and within every controls of the other. -/
structure FamilyFollows {D₁ : PacketData C₁} {D₂ : PacketData C₂} {R₁ R₂ : PacketRequest m n k b}
    (S' : Hilbert16.Separation.ControlledHistoryFamily D₂ R₂) (S₀ : Hilbert16.Separation.ControlledHistoryFamily D₁ R₁) :
    Prop where
  same : ∀ q, SameTests (S'.family.test q) (S₀.family.test q)
  lifts : ∀ q, (S'.evaluation q).lift = (S₀.evaluation q).lift
  within : ∀ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m) (side : ℝ),
    WithinControls S₀.family K H side → WithinControls S'.family K H side
  ordinaryDomain : ∀ q, (S'.family.test q).ordinary.domain = (S₀.family.test q).ordinary.domain

variable {D₁ : PacketData C₁} {D₂ : PacketData C₂} {R₁ R₂ : PacketRequest m n k b}

theorem FamilyFollows.refl (S₀ : Hilbert16.Separation.ControlledHistoryFamily D₁ R₁) : FamilyFollows S₀ S₀ :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ _ h => h, fun _ => rfl⟩

theorem FamilyFollows.trans {C₃ : PacketCore Tag F n b} {D₃ : PacketData C₃} {R₃ : PacketRequest m n k b}
    {S'' : Hilbert16.Separation.ControlledHistoryFamily D₃ R₃} {S' : Hilbert16.Separation.ControlledHistoryFamily D₂ R₂}
    {S₀ : Hilbert16.Separation.ControlledHistoryFamily D₁ R₁} (h : FamilyFollows S'' S') (h' : FamilyFollows S' S₀) :
    FamilyFollows S'' S₀ :=
  ⟨fun q => (h.same q).trans (h'.same q), fun q => (h.lifts q).trans (h'.lifts q),
    fun K H side w => h.within K H side (h'.within K H side w),
    fun q => (h.ordinaryDomain q).trans (h'.ordinaryDomain q)⟩

variable {S' : Hilbert16.Separation.ControlledHistoryFamily D₂ R₂} {S₀ : Hilbert16.Separation.ControlledHistoryFamily D₁ R₁}

theorem FamilyFollows.anchored (h : FamilyFollows S' S₀)
    (a : ∀ q, (S₀.family.test q).path.anchor = (S₀.family.test q).workingAnchor) :
    ∀ q, (S'.family.test q).path.anchor = (S'.family.test q).workingAnchor := fun q => by
  rw [(h.same q).1, (h.same q).2.1]
  exact a q

theorem FamilyFollows.behind (h : FamilyFollows S' S₀) {z : ℕ → ℂ} {ψ : ℕ → ℕ}
    (t : Tendsto (fun q => (z (ψ q)).re - (S₀.family.test q).workingAnchor) atTop atTop) :
    Tendsto (fun q => (z (ψ q)).re - (S'.family.test q).workingAnchor) atTop atTop := by
  have e : (fun q => (z (ψ q)).re - (S'.family.test q).workingAnchor) =
      fun q => (z (ψ q)).re - (S₀.family.test q).workingAnchor := funext fun q => by rw [(h.same q).2.1]
  rw [e]
  exact t

/-- A following family keeps the working anchors, so the points lie the same length behind them. -/
theorem FamilyFollows.behindAt (h : FamilyFollows S' S₀) {z : ℕ → ℂ} {ψ : ℕ → ℕ} {Lc : ℝ}
    (t : ∀ q, (S₀.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) :
    ∀ q, (S'.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re := fun q => by
  rw [(h.same q).2.1]
  exact t q

theorem FamilyFollows.clauses (h : FamilyFollows S' S₀) {R : PacketRequest m n k b} {O : PacketTest F n b R}
    {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℂ} {q : ℕ}
    (c : CertifiedPointClauses O lift (S₀.family.test q) (S₀.evaluation q) sign j z) :
    CertifiedPointClauses O lift (S'.family.test q) (S'.evaluation q) sign j z :=
  CertifiedPointClauses.of_same c (h.same q) (h.lifts q)

/-- A family following another at a request with at most its backstep is slow on strips when the other is: it has the
working anchors, the ordinary values and the ordinary domains of the other. -/
theorem FamilyFollows.slowStrips (h : FamilyFollows S' S₀) (back : R₂.backstep ≤ R₁.backstep) (slow : S₀.SlowStrips) :
    S'.SlowStrips := by
  intro β hβ
  obtain ⟨width, slope, wpos, lim, hs⟩ := slow β (hβ.trans back)
  refine ⟨width, slope, wpos, lim, fun q z hz hw => ?_⟩
  rw [(h.same q).2.1] at hz
  obtain ⟨hd, hder⟩ := hs q z hz hw
  rw [h.ordinaryDomain q, (h.same q).2.2.1]
  exact ⟨hd, hder⟩

end Same

/-! ### One step -/

/-- The prepared and raised request of a joinless derivative request is joinless. -/
theorem prepare_derivRaised_joins (D : PacketData C) (K : DerivativeConstruction C S slot) {r : PacketRequest m n k b}
    (hr : r.retainedJoins = ∅) : (K.evaluationMap.prepare (derivRaised D K r)).retainedJoins = ∅ := by
  rw [derivRaisedPrep_eq]
  change (K.evaluationMap.prepare (derivSrc K r)).retainedJoins = ∅
  have hjoins0 := (derivPrepared_controlsLoose K r).retainedJoins
  rw [← derivSrc] at hjoins0
  rw [hjoins0, hr]

/-- A certified family of the packet at a request refining the prepared and raised request of a derivative request, read on the
derivative overlay, is a certified family of the derivative with the label growth of its extensions, on the same tests.
Source: `03-separation.tex:78–112,1211–1287,1335–1392`; `04-calculus.tex:34–90,245–313`. -/
theorem exists_derivFamily (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (reads : PreparationReadsWords K.evaluationMap.prepare) {r R₀ : PacketRequest m n k b}
    (hpr : (K.evaluationMap.prepare (derivRaised D K r)).Refines R₀) (hjo : R₀.retainedJoins = r.retainedJoins)
    (S₀ : Hilbert16.Separation.ControlledHistoryFamily D R₀) (cert : D.uniform_forward_anchors.certified R₀ S₀)
    (growth : S₀.GrowthAt R₀ D.uniform_forward_anchors.growthBound) :
    ∃ S' : Hilbert16.Separation.ControlledHistoryFamily (derivativeDataOf C D S slot K hcover cutoffs reads)
      ((derivRaised D K r).overlay R₀),
      (derivativeDataOf C D S slot K hcover cutoffs reads).uniform_forward_anchors.certified ((derivRaised D K r).overlay R₀) S' ∧
      S'.GrowthAt ((derivRaised D K r).overlay R₀)
        (derivativeDataOf C D S slot K hcover cutoffs reads).uniform_forward_anchors.growthBound ∧
      FamilyFollows S' S₀ := by
  classical
  have hside : K.evaluationMap.sideNeed (derivRaised D K r)
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))) ≤
      (derivRaised D K r).minimumSideWeight := by
    change K.evaluationMap.sideNeed ((derivSrc K r).raiseSideWeight _) _ ≤
      max (derivSrc K r).minimumSideWeight (derivRaise D K r)
    rw [K.evaluationMap.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have hshape : (K.evaluationMap.prepare (derivRaised D K r)).SameGrowthShape (K.evaluationMap.prepare (derivSrc K r)) := by
    rw [derivRaisedPrep_eq]
    unfold derivBaseRequest
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hconst : D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivRaised D K r)) =
      D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r)) :=
    D.uniform_forward_anchors.growthBound_sameShape _ _ hshape
  have base (P : PacketRequest m n k b) (hP : P.Refines R₀) :=
    growth_of_refines S₀ growth D.uniform_forward_anchors.growthBound_sameShape hP
  have hgrF : PacketLabelGrowth S₀.family S₀.evaluation (K.evaluationMap.prepare (derivRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))) := by
    rw [← hconst]
    exact (base _ hpr).1
  have hgr : ∀ q, PacketLabelGrowth (D.availability.state (S₀.history q)).family
      (D.availability.state (S₀.history q)).evaluation (K.evaluationMap.prepare (derivRaised D K r))
      (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K r))) := fun q => by
    rw [← hconst]
    exact (base _ hpr).2 q
  let S' := derivFamilyOf D K reads S₀ hpr hjo hgr hgrF hside
  have hOv := PacketRequest.overlay_refines_right ((K.evaluationMap.refines (derivRaised D K r)).trans hpr)
  have roomsEq (q : ℕ) (sign' : Bool) (j' : Fin m) :
      (S'.family.test q).geometry.room sign' j' = (S₀.family.test q).geometry.room sign' j' :=
    (S₀.family.test q).weaken_room_of_backstep hOv rfl sign' j'
  have items {L : PacketRequest m n k b} (hL : L.GrowthExtension ((derivRaised D K r).overlay R₀)) :
      L.labels ⊆ (derivRaised D K r).labels ∧ (∀ u ∈ L.domainUses, u ∈ (derivRaised D K r).domainUses) ∧
        (∀ t ∈ L.transitions, t ∈ (derivRaised D K r).transitions) ∧ L.derivatives ⊆ (derivRaised D K r).derivatives := by
    rcases hL.refines with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
    exact ⟨hl, hu, ht, hd⟩
  refine ⟨S', ⟨⟨R₀, S₀, ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩, cert⟩, fun L hL => ?_⟩,
    fun L hL => ⟨?_, fun q => ?_⟩, ⟨fun q => ⟨rfl, rfl, rfl, rfl, roomsEq q⟩, fun q => ?_, fun _ _ _ w => w, fun _ => rfl⟩⟩
  · obtain ⟨hl, hu, ht, hd⟩ := items hL
    exact derivOverlay_growth_of_refines D K S₀ hpr (fun P hP => (base P hP).1) hl hu ht hd
  · obtain ⟨hl, hu, ht, hd⟩ := items hL
    exact derivOverlay_growth_of_refines D K S₀ hpr (fun P hP => (base P hP).1) hl hu ht hd
  · obtain ⟨hl, hu, ht, hd⟩ := items hL
    exact derivState_growth_of_refines D K (S'.history q) hpr (fun P hP => (base P hP).2 q) hl hu ht hd
  · change (K.evaluationMap.evaluateOverlay hpr (S₀.evaluation q)).lift = _
    exact K.evaluationMap.evaluateOverlay_lift hpr (S₀.evaluation q)

/-- The datum of a derivative is certified through points when the datum of the packet is.
Source: `03-separation.tex:78–112,1211–1287,1335–1392`; `04-calculus.tex:34–90,245–313`. -/
theorem certifiedThrough_derivativeDataOf (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (reads : PreparationReadsWords K.evaluationMap.prepare) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (h : CertifiedThrough D mark) : CertifiedThrough (derivativeDataOf C D S slot K hcover cutoffs reads) mark := by
  intro r hr
  obtain ⟨R₀, N, jets, side, θ, Dfix, Nopen, Nmem, θ0, hpr, joins₀, clause⟩ := h _ (prepare_derivRaised_joins D K hr)
  refine ⟨(derivRaised D K r).overlay R₀, N, jets, side, θ, Dfix, Nopen, Nmem, θ0,
    PacketRequest.overlay_refines_left (derivRaised_refines D K r) ((K.evaluationMap.refines _).trans hpr), joins₀,
    fun W jetW taylorW sideW epsW boxes ι A lift controls withinA carries marks => ?_⟩
  obtain ⟨Kc, Hc, points⟩ := clause W jetW taylorW sideW epsW boxes ι A lift controls withinA carries marks
  refine ⟨Kc, Hc, fun Lc sign j i z inRoom height below recede far => ?_⟩
  obtain ⟨ψ, S₀, mono, cert, growth, slow, within, anchored, behind, clauses⟩ :=
    points Lc sign j i z inRoom height below recede far
  obtain ⟨S', cert', growth', follows⟩ :=
    exists_derivFamily D K hcover cutoffs reads hpr (joins₀.trans hr.symm) S₀ cert growth
  exact ⟨ψ, S', mono, cert', growth', follows.slowStrips le_rfl slow, follows.within _ _ _ within,
    follows.anchored anchored, follows.behindAt behind, fun q => follows.clauses (clauses q)⟩

variable (hm : 0 < m)

/-- The data of one step are certified through points when those of the packet are. -/
theorem certifiedThrough_retainedKeptData (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (h : CertifiedThrough D mark) :
    CertifiedThrough (retainedKeptData hm C D slot) mark :=
  certifiedThrough_derivativeDataOf D (retainedKept hm C D slot) _ _ (retainedKept_readsWords hm C D slot) h

/-- The data of the packets of all words are certified through points when those of the packet are.
Source: `03-separation.tex:78–112,1211–1287,1335–1392`; `04-calculus.tex:34–90,245–313,356–402,494–537`. -/
theorem certifiedThrough_retainedWordPacket (C : PacketCore Tag F n b) (D : PacketData C)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (h : CertifiedThrough D mark)
    (word : List (ComplexDerivativeSlot (n + k))) : CertifiedThrough (retainedWordPacket hm C D word).2 mark := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
    change CertifiedThrough (retainedKeptData hm (retainedWordPacket hm C D word).1 (retainedWordPacket hm C D word).2 slot) mark
    exact certifiedThrough_retainedKeptData hm _ _ slot ih

/-! ### All words at once -/

/-- The construction of the step of a slot after a word. -/
abbrev wordKept (C : PacketCore Tag F n b) (D : PacketData C) (w : List (ComplexDerivativeSlot (n + k)))
    (slot : ComplexDerivativeSlot (n + k)) :=
  retainedKept hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot

/-- The prepared and raised request of the step of a slot after a word, at a request of the step. -/
def wordStep (C : PacketCore Tag F n b) (D : PacketData C) (w : List (ComplexDerivativeSlot (n + k)))
    (slot : ComplexDerivativeSlot (n + k)) (r : PacketRequest m n k b) : PacketRequest m n k b :=
  (wordKept hm C D w slot).evaluationMap.prepare (derivRaised (retainedWordPacket hm C D w).2 (wordKept hm C D w slot) r)

/-- The request of the packet at which the datum of a word is asked, for a request of the word. -/
def wordBase (C : PacketCore Tag F n b) (D : PacketData C) :
    List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b → PacketRequest m n k b
  | [], r => r
  | slot :: w, r => wordBase C D w (wordStep hm C D w slot r)

/-- The request of the datum of a word over a request of the packet: the derivative overlays along the word. -/
def wordRequest (C : PacketCore Tag F n b) (D : PacketData C) (R₀ : PacketRequest m n k b) :
    List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b → PacketRequest m n k b
  | [], _ => R₀
  | slot :: w, r => (derivRaised (retainedWordPacket hm C D w).2 (wordKept hm C D w slot) r).overlay
      (wordRequest C D R₀ w (wordStep hm C D w slot r))

theorem wordBase_joins (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b), r.retainedJoins = ∅ →
      (wordBase hm C D w r).retainedJoins = ∅
  | [], _, hr => hr
  | slot :: w, _, hr => wordBase_joins C D w _ (prepare_derivRaised_joins _ _ hr)

/-- The request of the datum of a word keeps the backstep of the request of the packet: the overlays keep the controls. -/
theorem wordRequest_backstep (C : PacketCore Tag F n b) (D : PacketData C) (R₀ : PacketRequest m n k b) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b),
      (wordRequest hm C D R₀ w r).backstep = R₀.backstep
  | [], _ => rfl
  | _ :: w, _ => wordRequest_backstep C D R₀ w _

/-- A request of a word refines the request of the datum of the word over any joinless request which its base request refines. -/
theorem wordRequest_props (C : PacketCore Tag F n b) (D : PacketData C) {R₀ : PacketRequest m n k b}
    (joins₀ : R₀.retainedJoins = ∅) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b), (wordBase hm C D w r).Refines R₀ →
      r.Refines (wordRequest hm C D R₀ w r) ∧ (wordRequest hm C D R₀ w r).retainedJoins = ∅
  | [], _, h => ⟨h, joins₀⟩
  | slot :: w, r, h =>
    have ih := wordRequest_props C D joins₀ w (wordStep hm C D w slot r) h
    ⟨PacketRequest.overlay_refines_left (derivRaised_refines _ _ r)
      (((wordKept hm C D w slot).evaluationMap.refines _).trans ih.1), ih.2⟩

/-- A certified family of the packet at a joinless request gives, along every word whose base request it refines, a certified
family of the datum of the word on the same tests. -/
theorem exists_wordFamily (C : PacketCore Tag F n b) (D : PacketData C) {R₀ : PacketRequest m n k b}
    (joins₀ : R₀.retainedJoins = ∅) (S₀ : Hilbert16.Separation.ControlledHistoryFamily D R₀)
    (cert₀ : D.uniform_forward_anchors.certified R₀ S₀) (growth₀ : S₀.GrowthAt R₀ D.uniform_forward_anchors.growthBound) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b), (wordBase hm C D w r).Refines R₀ →
      r.retainedJoins = ∅ →
      ∃ S : Hilbert16.Separation.ControlledHistoryFamily (retainedWordPacket hm C D w).2 (wordRequest hm C D R₀ w r),
        (retainedWordPacket hm C D w).2.uniform_forward_anchors.certified (wordRequest hm C D R₀ w r) S ∧
        S.GrowthAt (wordRequest hm C D R₀ w r) (retainedWordPacket hm C D w).2.uniform_forward_anchors.growthBound ∧
        FamilyFollows S S₀
  | [], _, _, _ => ⟨S₀, cert₀, growth₀, FamilyFollows.refl S₀⟩
  | slot :: w, r, h, hr => by
    obtain ⟨S'', cert'', growth'', fol''⟩ :=
      exists_wordFamily C D joins₀ S₀ cert₀ growth₀ w (wordStep hm C D w slot r) h (prepare_derivRaised_joins _ _ hr)
    have props := wordRequest_props hm C D joins₀ w (wordStep hm C D w slot r) h
    obtain ⟨S', cert', growth', fol'⟩ := exists_derivFamily (retainedWordPacket hm C D w).2 (wordKept hm C D w slot)
      (wordKept hm C D w slot).evaluationMap.coverage (retainedKept_cutoffJets hm _ _ slot)
      (retainedKept_readsWords hm _ _ slot) props.1 (props.2.trans hr.symm)
      S'' cert'' growth''
    exact ⟨S', cert', growth', fol'.trans fol''⟩

/-- The data of the packets of all words up to a length are certified through points together: for a joinless request, one
request of the packet refining the base requests of all these words, an open neighbourhood of the ordinary point, an order, a
side bound and angle bounds; then for the same requests and families within controls as for the packet, one subsequence and one
certified family of the packet, and for every word a certified family of its datum at its request over that of the packet,
slow on common strips, within the same controls, anchored, receding behind the points, with the clauses of a certified test,
on the same tests as the family of the packet.
Source: `03-separation.tex:78–112,1211–1287,1335–1392`; `04-calculus.tex:34–90,245–313,356–402,494–537`. -/
theorem certifiedThrough_words (C : PacketCore Tag F n b) (D : PacketData C)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (h : CertifiedThrough D mark) (N : ℕ) (L₀ : PacketRequest m n k b)
    (hL₀ : L₀.retainedJoins = ∅) :
    ∃ (R₀ : PacketRequest m n k b) (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
      IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U ∧ (∀ j, 0 < θ j) ∧ R₀.retainedJoins = ∅ ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        L₀.Refines (wordRequest hm C D R₀ w L₀) ∧ (wordRequest hm C D R₀ w L₀).retainedJoins = ∅) ∧
      ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ U →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
        A.WithinControls controls → D.carrier.Carries A → (∀ i, lift i = mark (A.test i).path.freeLog) →
        ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
        ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
          (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
          (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
          (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max Lc 0) ≤ (z q).re) →
          (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
            ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
          ∃ (ψ : ℕ → ℕ) (S₀ : Hilbert16.Separation.ControlledHistoryFamily D R₀), StrictMono ψ ∧
            ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
            ∃ S : Hilbert16.Separation.ControlledHistoryFamily (retainedWordPacket hm C D w).2 (wordRequest hm C D R₀ w L₀),
              (retainedWordPacket hm C D w).2.uniform_forward_anchors.certified (wordRequest hm C D R₀ w L₀) S ∧
              S.GrowthAt (wordRequest hm C D R₀ w L₀) (retainedWordPacket hm C D w).2.uniform_forward_anchors.growthBound ∧
              S.SlowStrips ∧ WithinControls S.family K H side ∧ (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
              (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
              (∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
                (z (ψ q))) ∧
              ∀ q, SameTests (S.family.test q) (S₀.family.test q) := by
  classical
  let words : List (List (ComplexDerivativeSlot (n + k))) := (Hilbert16.OrdinaryPacketPackages.wordsUpTo N).toList
  have inB : ∀ l : List (List (ComplexDerivativeSlot (n + k))), ∀ w ∈ l,
      (wordBase hm C D w L₀).Refines (l.foldr (fun w acc => unionReq (wordBase hm C D w L₀) acc) L₀) := by
    intro l
    induction l with
    | nil => intro w hw; exact absurd hw List.not_mem_nil
    | cons x xs ih =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact unionReq_refines_left _ _
      · exact (ih w hw).trans (unionReq_refines_right _ _)
  have joinsL : ∀ l : List (List (ComplexDerivativeSlot (n + k))),
      (l.foldr (fun w acc => unionReq (wordBase hm C D w L₀) acc) L₀).retainedJoins = ∅ := by
    intro l
    induction l with
    | nil => exact hL₀
    | cons x xs ih =>
      show (wordBase hm C D x L₀).retainedJoins ∪ (xs.foldr (fun w acc => unionReq (wordBase hm C D w L₀) acc) L₀).retainedJoins = ∅
      rw [wordBase_joins hm C D x L₀ hL₀, ih]
      exact Finset.empty_union _
  obtain ⟨R₀, U, jets, side, θ, Dfix, Uopen, Umem, θ0, hBR, joins₀, clause⟩ := h _ (joinsL words)
  have base (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ N) : (wordBase hm C D w L₀).Refines R₀ :=
    (inB words w (Finset.mem_toList.mpr (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr hw))).trans hBR
  refine ⟨R₀, U, jets, side, θ, Dfix, Uopen, Umem, θ0, joins₀, fun w hw => wordRequest_props hm C D joins₀ w L₀ (base w hw),
    fun W jetW taylorW sideW epsW boxes ι A lift controls withinA carries marks => ?_⟩
  obtain ⟨Kc, Hc, points⟩ := clause W jetW taylorW sideW epsW boxes ι A lift controls withinA carries marks
  refine ⟨Kc, Hc, fun Lc sign j i z inRoom height below recede far => ?_⟩
  obtain ⟨ψ, S₀, mono, cert, growth, slow, within, anchored, behind, clauses⟩ :=
    points Lc sign j i z inRoom height below recede far
  refine ⟨ψ, S₀, mono, fun w hw => ?_⟩
  obtain ⟨S, certS, growthS, fol⟩ := exists_wordFamily hm C D joins₀ S₀ cert growth w L₀ (base w hw) hL₀
  exact ⟨S, certS, growthS, fol.slowStrips (le_of_eq (wordRequest_backstep hm C D R₀ w L₀)) slow,
    fol.within _ _ _ within, fol.anchored anchored, fol.behindAt behind, fun q => fol.clauses (clauses q), fol.same⟩

#print axioms FamilyFollows.slowStrips
#print axioms certifiedThrough_retainedWordPacket
#print axioms certifiedThrough_words

end Hilbert16.CleanRoom.JointGrowth
