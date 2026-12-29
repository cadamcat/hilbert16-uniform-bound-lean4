import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
/-! # Certified data of the derivative packets

When a datum is certified through points, so is the datum of its derivative: for a lower derivative request, the base datum is
asked at the prepared and raised derivative request; its certified family through the points, read on the derivative overlay,
is a certified family of the derivative, since the derivative certifies exactly the images of certified base families. The
overlay keeps the controls, the paths, the anchors, the inputs, the lifts and the rooms of the base family, and label growth
reads only the shape of a request. So the data of the packets of all words are certified through points.
Source: `03-separation.tex:78–112,1211–1287,1335–1392`; `04-calculus.tex:34–90,245–313,356–402,494–537`. -/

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

theorem FamilyFollows.clauses (h : FamilyFollows S' S₀) {R : PacketRequest m n k b} {O : PacketTest F n b R}
    {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℂ} {q : ℕ}
    (c : CertifiedPointClauses O lift (S₀.family.test q) (S₀.evaluation q) sign j z) :
    CertifiedPointClauses O lift (S'.family.test q) (S'.evaluation q) sign j z :=
  CertifiedPointClauses.of_same c (h.same q) (h.lifts q)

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

variable (hm : 0 < m)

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

theorem wordBase_joins (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b), r.retainedJoins = ∅ →
      (wordBase hm C D w r).retainedJoins = ∅
  | [], _, hr => hr
  | slot :: w, _, hr => wordBase_joins C D w _ (prepare_derivRaised_joins _ _ hr)

end Hilbert16.CleanRoom.JointGrowth
