import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RequirementMapMono
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RebaseDomainsClause
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebaseBaseItemFit
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebaseItemFit
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.Retest.FormalArray
/-! # Same-path rebase of the affinely transported core -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

@[simp] private theorem affineCore_tree_children (P : AffineDatumSource Tag F n b)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    (affineCore b c L P.core).tree.children sign j α = P.core.tree.children sign j α := rfl

@[simp] private theorem affineCore_background_children (P : AffineDatumSource Tag F n b)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) :
    ((affineCore b c L P.core).backgroundAtlas l).tree.children sign j α =
      (P.core.backgroundAtlas l).tree.children sign j α := rfl

/-- The background fit of a pulled request is the fit of the original request on the matching
ordinary room. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,141–158. -/
theorem affine_original_backgroundRoomFits (C : PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    {S S' : PacketRequest m n k c} (uses : S.domainUses = R.domainUses) (uses' : S'.domainUses = R'.domainUses)
    (transitions : S.transitions = R.transitions) (transitions' : S'.transitions = R'.transitions)
    (room : ∀ x ∈ closure R.ordinary.larger, complexAffineOrdinary c b L.symm x ∈ closure S.ordinary.larger)
    (fit : BackgroundRoomFits (affineCore b c L C) S S') : BackgroundRoomFits C R R' := by
  intro l sign α last added x hx
  have added' : NewBackgroundLabel (affineCore b c L C) S S' l sign α := by
    unfold NewBackgroundLabel PacketRequest.ActivatesBackgroundTransition
    rw [uses, uses', transitions, transitions']
    exact added
  have inside := fit l sign α last added' (room x hx)
  change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm x) ∈
    ((C.backgroundAtlas l).coefficient sign (α.terminalExponent last)).domain at inside
  rwa [complexAffineOrdinary_right_inv] at inside

/-- The background fit of a request passes to its affine pullback.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,141–158. -/
theorem affine_pulled_backgroundRoomFits (C : PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    {S S' : PacketRequest m n k c} (uses : S.domainUses = R.domainUses) (uses' : S'.domainUses = R'.domainUses)
    (transitions : S.transitions = R.transitions) (transitions' : S'.transitions = R'.transitions)
    (room : ∀ x ∈ closure S.ordinary.larger, complexAffineOrdinary b c L x ∈ closure R.ordinary.larger)
    (fit : BackgroundRoomFits C R R') : BackgroundRoomFits (affineCore b c L C) S S' := by
  intro l sign α last added x hx
  have added' : NewBackgroundLabel C R R' l sign α := by
    unfold NewBackgroundLabel PacketRequest.ActivatesBackgroundTransition at added
    rw [uses, uses', transitions, transitions'] at added
    exact added
  exact fit l sign α last added' (room x hx)

private def pullSelectedFamily (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R) :
    SelectedHistoryFamily (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant (pullRequest b c L R) := by
  refine {
    family := pullControlled b c L S.family
    evaluation := fun q => pullEvaluation b c L (S.evaluation q)
    bounds := pullBounds b c L S.bounds
    history := S.history
    request := ?_
    tests := ?_
    lifts := ?_
    forward := ?_
    clock_split := ?_
    controls := ?_
    anchors_far := ?_
    rate := ?_ }
  · intro q
    change pullRequest b c L ((P.data.availability.state (S.history q)).request) = _
    rw [S.request q]
  · intro q
    change HEq (pullPacketTest b c L ((P.data.availability.state (S.history q)).family.test ()))
      (pullPacketTest b c L (S.family.test q))
    exact heq_pullPacketTest b c L (S.request q) (S.tests q)
  · intro q
    change (pullEvaluation b c L ((P.data.availability.state (S.history q)).evaluation ())).lift = _
    simpa only [pullEvaluation] using S.lifts q
  · simpa [ControlledPacketTests.UniformClockFreeThresholds, pullControlled, pullPacketTest,
      pullRequest, requestWithRoom]
      using S.forward
  · exact S.clock_split
  · refine {
      start := S.controls.start
      start_bound := ?_
      path_bound := ?_
      polylogPower := S.controls.polylogPower
      polylog_bound := ?_
      bufferPower := S.controls.bufferPower
      buffer_bound := ?_
      sideWeight := S.controls.sideWeight
      side_weight_bound := ?_
      epsilon := S.controls.epsilon
      epsilon_positive := ?_
      epsilon_fixed := ?_ }
    · intro q
      simpa [pullControlled, pullPacketTest, pullRequest, requestWithRoom]
        using S.controls.start_bound q
    · intro q
      simpa [pullControlled, pullPacketTest, pullRequest, requestWithRoom]
        using S.controls.path_bound q
    · intro q
      simpa [pullControlled, pullPacketTest] using S.controls.polylog_bound q
    · intro q
      simpa [pullControlled, pullPacketTest] using S.controls.buffer_bound q
    · intro q
      simpa [pullControlled, pullPacketTest] using S.controls.side_weight_bound q
    · exact S.controls.epsilon_positive
    · intro q j
      simpa [pullControlled, pullPacketTest] using S.controls.epsilon_fixed q j
  · exact S.anchors_far
  · exact S.rate

private theorem pullSelectedFamily_test_heq (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant R')
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) :
    HEq (pullPacketTest b c L (S.family.test q)) (S'.family.test q) := by
  have h0 := heq_pullPacketTest b c L (S.request q) (S.tests q)
  have h1 := S'.tests q
  rw [hh q] at h1
  change HEq (pullPacketTest b c L
    ((P.data.availability.state (S.history q)).family.test ())) (S'.family.test q) at h1
  exact h0.symm.trans h1

private theorem pullSelectedFamily_lift_eq (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant R')
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) :
    (S'.evaluation q).lift = (S.evaluation q).lift := by
  have h1 := S'.lifts q
  rw [hh q] at h1
  change (pullEvaluation b c L
      ((P.data.availability.state (S.history q)).evaluation ())).lift =
    (S'.evaluation q).lift at h1
  have h0 := S.lifts q
  exact h1.symm.trans h0

private theorem packetTest_workingAnchor_heq {b' : Space n} {R : PacketRequest m n k b'}
    {T T' : PacketTest F n b' R} (h : HEq T T') :
    T.workingAnchor = T'.workingAnchor := by
  exact congrArg PacketTest.workingAnchor (eq_of_heq h)

private theorem samePacketPath_heq {b' : Space n} {R S : PacketRequest m n k b'}
    {T T' : PacketTest F n b' R} {U U' : PacketTest F n b' S}
    (hT : HEq T T') (h : SamePacketPath T U) (hU : HEq U U') :
    SamePacketPath T' U' := by
  cases eq_of_heq hT
  cases eq_of_heq hU
  exact h

private theorem pushPull_growthExtension {R : PacketRequest m n k b} :
    (pushRequest b c L (pullRequest b c L R)).GrowthExtension R := by
  have h : (pushRequest b c L (pullRequest b c L R)).Refines R :=
    push_pull_refines (b := b) (c := c) (L := L) R
  refine ⟨h, rfl, h.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The growth constant of a new request, as in the transported family clauses. -/
private def rebaseGrowthBound (P : AffineDatumSource Tag F n b) (Lr : PacketRequest m n k c) : ℝ :=
  pulledGrowth c L Lr (P.data.uniform_forward_anchors.growthBound (pushRequest b c L Lr))

private theorem pullSelectedFamily_labelGrowth (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R)
    (hS : P.data.uniform_forward_anchors.certified R S) :
    (pullSelectedFamily b c L P S).LabelGrowth (rebaseGrowthBound b c L P) := by
  intro Lr hLr
  have h0 := pushRequest_growthExtension b c L hLr
  have hExt := PacketRequest.GrowthExtension.trans h0 (pushPull_growthExtension b c L)
  exact pullLabelGrowth b c L
    (P.data.uniform_forward_anchors.certified_growth R S hS (pushRequest b c L Lr) hExt)

private theorem pullSelectedFamily_certified (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability
      P.data.uniform_forward_anchors.rateConstant R)
    (hS : P.data.uniform_forward_anchors.certified R S) :
    P.data.uniform_forward_anchors.TransportCertificate
      (V' := pullDatumAvailability b c L P P.data.availability) id
      P.data.uniform_forward_anchors.rateConstant (rebaseGrowthBound b c L P)
      (pullRequest b c L R) (pullSelectedFamily b c L P S) := by
  refine ⟨⟨R, S, ?_, hS⟩, pullSelectedFamily_labelGrowth b c L P S hS⟩
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro q
    rfl
  · intro e he
    exact ⟨e, by simpa [pullSelectedFamily, pullControlled] using he, rfl⟩
  · intro e he
    exact ⟨e, by simpa [pullSelectedFamily, pullControlled] using he, rfl⟩

private theorem pullSelectedFamily_growthAt (P : AffineDatumSource Tag F n b)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily P.data.availability P.data.uniform_forward_anchors.rateConstant R)
    {Rb : PacketRequest m n k b} (hS : S.GrowthAt Rb P.data.uniform_forward_anchors.growthBound)
    {Rc : PacketRequest m n k c}
    (hpush : ∀ L' : PacketRequest m n k c, L'.GrowthExtension Rc →
      (pushRequest b c L L').GrowthExtension Rb) :
    (pullSelectedFamily b c L P S).GrowthAt Rc (rebaseGrowthBound b c L P) := by
  intro L' hL'
  obtain ⟨h1, h2⟩ := hS (pushRequest b c L L') (hpush L' hL')
  exact ⟨pullLabelGrowth b c L h1, fun q => pullLabelGrowth b c L (h2 q)⟩

/-- Pushing a later extension of a new request gives a growth extension of the old base join. -/
private theorem pushRequest_growthExtension_join (R₀ : PacketRequest m n k b)
    {R' L' : PacketRequest m n k c} (hL : L'.GrowthExtension R') :
    (pushRequest b c L L').GrowthExtension (joinRequest b c L R₀ R') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩ := hL.refines
  have hsmall : (joinRequest b c L R₀ R').ordinary.smaller ⊆
      (pushRequest b c L L').ordinary.smaller :=
    Set.preimage_mono hs
  have hlarge : (joinRequest b c L R₀ R').ordinary.larger ⊆
      (pushRequest b c L L').ordinary.larger :=
    Set.preimage_mono hl
  have hder : (pushRequest b c L L').derivatives ⊆ (joinRequest b c L R₀ R').derivatives := by
    intro w hw
    exact Finset.mem_union_right _ (pushWords_mono L hL.derivatives hw)
  refine ⟨⟨h1, hL.retainedJoins.symm.subset, hder, h4, h5, h6, h7, h8, h9, h10, h11, hsmall,
    hlarge, requirements_map_preimage_mono _ hreq⟩, hL.retainedJoins, hder,
    hL.maximumJoinEpsilon, hL.normalizations, hL.jetOrder, hL.taylorOrder, hL.backstep,
    hL.angularBufferPowers, hL.safeIntervalLength, hL.collarWindowConstant⟩

/-- Preimages of closures under the affine ordinary change: a point lies in the closure of a
preimage exactly when its image lies in the closure of the set. -/
theorem mem_closure_preimage_homeo (f : ComplexSpace n ≃ₜ ComplexSpace n)
    (s : Set (ComplexSpace n)) (x : ComplexSpace n) :
    x ∈ closure (f ⁻¹' s) ↔ f x ∈ closure s := by
  rw [← Set.mem_preimage, f.preimage_closure]

/-- The ordinary fit of a request over a pulled request is the fit of the joined original request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem affine_base_ordinaryRoomFits (P : AffineDatumSource Tag F n b)
    {R₀ : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (hfit : OrdinaryRoomFits (affineCore b c L P.core) ((pullRequest b c L R₀).withRoom R'.ordinary) R') :
    OrdinaryRoomFits P.core (R₀.withRoom (joinRequest b c L R₀ R').ordinary)
      (joinRequest b c L R₀ R') := by
  refine ⟨?_, ?_, affine_rebase_base_items_fit b c L hfit.2.2⟩
  · intro sign α h hNew
    have hNew' : PacketRequest.NewLabel (affineCore b c L P.core)
        ((pullRequest b c L R₀).withRoom R'.ordinary) R' sign α := by
      simpa only [PacketRequest.NewLabel, PacketRequest.withRoom, pullRequest, requestWithRoom,
        joinRequest, pushRequest, affineCore_tree_children,
        affineCore_background_children] using hNew
    have hsub := hfit.1 sign α h hNew'
    intro x hx
    have hx' : complexAffineOrdinary c b L.symm x ∈ closure R'.ordinary.larger :=
      (mem_closure_preimage_homeo (complexAffineHomeomorph c b L.symm) R'.ordinary.larger x).mp
        hx
    have hdom := hsub hx'
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm x) ∈
      (P.core.coefficient sign (α.terminalExponent h)).domain at hdom
    rwa [complexAffineOrdinary_right_inv] at hdom
  · intro U hU hUnot
    change U ∈ R'.ordinaryDomainRequirements.map (complexAffineOrdinary c b L.symm ⁻¹' ·)
      at hU
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    have hVnot : V ∉ (pullRequest b c L R₀).ordinaryDomainRequirements := by
      intro hV'
      change V ∈ R₀.ordinaryDomainRequirements.map (complexAffineOrdinary b c L ⁻¹' ·) at hV'
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hV'
      apply hUnot
      have hWU : complexAffineOrdinary c b L.symm ⁻¹'
          (complexAffineOrdinary b c L ⁻¹' W) = W := by
        ext x
        simp only [Set.mem_preimage, complexAffineOrdinary_right_inv]
      rw [hWU]
      exact hW
    have hcl := hfit.2.1 V hV hVnot
    intro x hx
    exact hcl ((mem_closure_preimage_homeo (complexAffineHomeomorph c b L.symm)
      R'.ordinary.larger x).mp hx)

/-- Room fit of the transported base request, from the room fit of the base request. -/
private theorem affine_rebase_roomFits (P : AffineDatumSource Tag F n b)
    {R₀ : PacketRequest m n k b} {R' : PacketRequest m n k c} {R₂ : PacketRequest m n k b}
    (hFit : OrdinaryRoomFits P.core (R₀.withRoom (affineRoom c b L.symm R'.ordinary)) R₂) :
    OrdinaryRoomFits (affineCore b c L P.core) ((pullRequest b c L R₀).withRoom R'.ordinary)
      (pullRequest b c L R₂) := by
  refine ⟨?_, ?_, affine_rebase_items_fit b c L hFit.2.2⟩
  · intro sign α h hNew
    have hNew0 : PacketRequest.NewLabel P.core
        (R₀.withRoom (affineRoom c b L.symm R'.ordinary)) R₂ sign α := by
      simpa only [PacketRequest.NewLabel, PacketRequest.withRoom, pullRequest, requestWithRoom,
        affineCore_tree_children, affineCore_background_children] using hNew
    have hsub := hFit.1 sign α h hNew0
    intro x hx
    have hφ : complexAffineOrdinary b c L x ∈
        closure (complexAffineOrdinary c b L.symm ⁻¹' R'.ordinary.larger) := by
      refine (mem_closure_preimage_homeo (complexAffineHomeomorph c b L.symm) _ _).mpr ?_
      show complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L x) ∈
        closure R'.ordinary.larger
      rw [complexAffineOrdinary_left_inv]
      exact hx
    have hdom := hsub hφ
    change complexAffineOrdinary b c L x ∈
      (P.core.coefficient sign (α.terminalExponent h)).domain
    exact hdom
  · intro U hU hUnot
    change U ∈ R₂.ordinaryDomainRequirements.map (complexAffineOrdinary b c L ⁻¹' ·) at hU
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hU
    have hWnot : W ∉ R₀.ordinaryDomainRequirements := fun hW0 =>
      hUnot (List.mem_map.mpr ⟨W, hW0, rfl⟩)
    have hcl := hFit.2.1 W hW hWnot
    intro x hx
    have hφ : complexAffineOrdinary b c L x ∈
        closure (complexAffineOrdinary c b L.symm ⁻¹' R'.ordinary.larger) := by
      refine (mem_closure_preimage_homeo (complexAffineHomeomorph c b L.symm) _ _).mpr ?_
      show complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L x) ∈
        closure R'.ordinary.larger
      rw [complexAffineOrdinary_left_inv]
      exact hx
    exact hcl hφ

/-- The same-path rebase clause of the affinely transported core, at the growth
bound `affineGrowthBound b c L P` of its availability (written out: that definition comes later).
Source: 03-separation.tex:91–98,106–112,1211–1287,1335–1354; 04-calculus.tex:46–77. -/
theorem pull_rebase (P : AffineDatumSource Tag F n b) :
    CertifiedRebaseClause (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant (fun Lr => pulledGrowth c L Lr
        (P.data.uniform_forward_anchors.growthBound (pushRequest b c L Lr)))
      (P.data.uniform_forward_anchors.TransportCertificate
        (V' := pullDatumAvailability b c L P P.data.availability) id
        P.data.uniform_forward_anchors.rateConstant (fun Lr => pulledGrowth c L Lr
        (P.data.uniform_forward_anchors.growthBound (pushRequest b c L Lr)))) := by
  intro R S hcert R' hLater held hval hfit background
  rcases hcert with ⟨⟨R₀, S₀, hImage, hCertified⟩, -⟩
  have hhist : ∀ q, S.history q = S₀.history q := fun q => by
    simpa [pullDatumAvailability] using hImage.1 q
  have hReq : pullRequest b c L R₀ = R := by
    calc
      pullRequest b c L R₀ =
          pullRequest b c L ((P.data.availability.state (S₀.history 0)).request) := by
        rw [S₀.request 0]
      _ = ((pullDatumAvailability b c L P P.data.availability).state (S.history 0)).request := by
        rw [hhist 0]
        rfl
      _ = R := S.request 0
  subst R
  have hLaterBase : LaterRequestExtension R₀ (joinRequest b c L R₀ R') :=
    laterExtension_joinRequest b c L hLater
  have hvalBase : ∀ q sign (j : Fin m) z, z ∈ ((S₀.family.test q).geometry.room sign j).domain →
      (S₀.family.test q).ordinary.value z ∈ (joinRequest b c L R₀ R').ordinary.larger := by
    intro q sign j z hz
    have hT : pullPacketTest b c L (S₀.family.test q) = S.family.test q :=
      eq_of_heq (pullSelectedFamily_test_heq b c L P S₀ S hhist q)
    have hdom : z ∈ ((S.family.test q).geometry.room sign j).domain := by
      rw [← hT]
      exact hz
    have hord : (S.family.test q).ordinary.value z =
        complexAffineOrdinary c b L.symm ((S₀.family.test q).ordinary.value z) := by
      rw [← hT]
      rfl
    have h := hval q sign j z hdom
    rw [hord] at h
    exact h
  have hFitBase := affine_base_ordinaryRoomFits b c L P hfit
  have hBackgroundBase : BackgroundRoomFits P.core (R₀.withRoom (joinRequest b c L R₀ R').ordinary)
      (joinRequest b c L R₀ R') :=
    affine_original_backgroundRoomFits b c L P.core (S := (pullRequest b c L R₀).withRoom R'.ordinary)
      rfl rfl rfl rfl (fun x hx =>
        (mem_closure_preimage_homeo (complexAffineHomeomorph c b L.symm) R'.ordinary.larger x).mp hx) background
  obtain ⟨R₂, hRef₂, hLater₂, hFit₂, hJoins₂, hCollar₂, minShift, hmin, hback₂, hFamilies₂⟩ :=
    P.data.uniform_forward_anchors.forward_families.rebase R₀ S₀ hCertified
      (joinRequest b c L R₀ R') hLaterBase (joinRequest_heldDemandsKept b c L held)
      hvalBase hFitBase hBackgroundBase
  refine ⟨pullRequest b c L R₂, ?_, ?_, ?_, ?_, ?_, minShift, hmin, ?_, ?_⟩
  · exact refines_trans (refines_pull_joinRequest b c L R₀ R') (pullRequest_refines hRef₂)
  · exact laterExtension_pull b c L hLater₂
  · exact affine_rebase_roomFits b c L P hFit₂
  · exact hJoins₂
  · exact hCollar₂
  · exact hback₂
  · intro shift hshift
    obtain ⟨S₂, hExact₂, hFloor₂, hSucc₂, hExpr₂, hClock₂, hPhase₂, hCertified₂, hGrowth₂⟩ :=
      hFamilies₂ shift hshift
    let S₂' := pullSelectedFamily b c L P S₂
    refine ⟨S₂', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨bounds₂, hb₂⟩ := hExact₂ q
      refine ⟨pullBounds b c L bounds₂, ?_⟩
      change pullState b c L (P.data.availability.state (S₂.history q)) = _
      rw [hb₂]
      rfl
    · simpa [S₂', SelectedHistoryFamily.StartFloor, pullSelectedFamily, pullControlled,
        pullPacketTest, pullRequest, requestWithRoom] using hFloor₂
    · intro q
      have hOrig := hSucc₂ q
      have hTest := pullSelectedFamily_test_heq b c L P S₀ S hhist q
      have hTestEq : pullPacketTest b c L (S₀.family.test q) = S.family.test q :=
        eq_of_heq hTest
      have hPath := samePacketPath_pull b c L hOrig.1
      have hWork := packetTest_workingAnchor_heq hTest.symm
      have hLift := pullSelectedFamily_lift_eq b c L P S₀ S hhist q
      refine ⟨samePacketPath_heq hTest hPath HEq.rfl, ?_, ?_, ?_⟩
      · calc
          (S₂'.family.test q).workingAnchor = (S₂.family.test q).workingAnchor := rfl
          _ = (S₀.family.test q).workingAnchor + shift := hOrig.2.1
          _ = (pullPacketTest b c L (S₀.family.test q)).workingAnchor + shift := by rfl
          _ = (S.family.test q).workingAnchor + shift := by rw [hWork.symm]
      · calc
          (S₂'.evaluation q).lift = (S₂.evaluation q).lift := rfl
          _ = (S₀.evaluation q).lift := hOrig.2.2.1
          _ = (S.evaluation q).lift := hLift.symm
      · intro sign j hj
        have hj₀ : j ∈ R₀.retainedJoins := by
          simpa [pullRequest, requestWithRoom] using hj
        rcases hOrig.2.2.2 sign j hj₀ with ⟨heps, hgood, hcollar⟩
        refine ⟨?_, ?_, ?_⟩
        · change (pullPacketTest b c L (S₂.family.test q)).geometry.epsilon j = _
          rw [← hTestEq]
          simpa [pullPacketTest] using heps
        · change ∀ u,
            ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).start < u →
            ((S.family.test q).geometry.room sign j).start < u →
            ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).good u =
              ((S.family.test q).geometry.room sign j).good u
          rw [← hTestEq]
          simpa [pullPacketTest] using hgood
        · change ∀ z ∈ ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).collar,
            ((S.family.test q).geometry.room sign j).start < z.re →
            z ∈ ((S.family.test q).geometry.room sign j).collar
          rw [← hTestEq]
          simpa [pullPacketTest] using hcollar
    · intro e he
      obtain ⟨e₀, he₀, heEq₀⟩ := hImage.2.2 e he
      obtain ⟨e₂, he₂, heEq₂⟩ := hExpr₂ e₀ he₀
      exact ⟨e₂, by simpa [S₂', pullSelectedFamily, pullControlled] using he₂,
        heEq₀.trans heEq₂⟩
    · obtain ⟨e, he, heEq⟩ := hClock₂
      exact ⟨e, by simpa [S₂', pullSelectedFamily, pullControlled] using he, heEq⟩
    · simpa [S₂', UniformHorizontalPhase, pullSelectedFamily, pullControlled, pullPacketTest]
        using hPhase₂
    · exact pullSelectedFamily_certified b c L P S₂ hCertified₂
    · exact pullSelectedFamily_growthAt b c L P S₂ hGrowth₂ fun L' hL' =>
        pushRequest_growthExtension_join b c L R₀ hL'

/-- The same affine rebase construction keeps every returned angular domain
inside its corresponding original domain. The old source law is applied
before transporting the returned request, family and certificate.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem pull_datum_rebase_with_domains (P : AffineDatumSource Tag F n b)
    (domains : Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
      P.data.uniform_forward_anchors) :
    CertifiedRebaseDomainsClause (pullDatumAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant (fun Lr => pulledGrowth c L Lr
        (P.data.uniform_forward_anchors.growthBound (pushRequest b c L Lr)))
      (P.data.uniform_forward_anchors.TransportCertificate
        (V' := pullDatumAvailability b c L P P.data.availability) id
        P.data.uniform_forward_anchors.rateConstant (fun Lr => pulledGrowth c L Lr
        (P.data.uniform_forward_anchors.growthBound (pushRequest b c L Lr)))) := by
  intro R S hcert R' hLater held hval hfit background
  rcases hcert with ⟨⟨R₀, S₀, hImage, hCertified⟩, -⟩
  have hhist : ∀ q, S.history q = S₀.history q := fun q => by
    simpa [pullDatumAvailability] using hImage.1 q
  have hReq : pullRequest b c L R₀ = R := by
    calc
      pullRequest b c L R₀ =
          pullRequest b c L ((P.data.availability.state (S₀.history 0)).request) := by
        rw [S₀.request 0]
      _ = ((pullDatumAvailability b c L P P.data.availability).state (S.history 0)).request := by
        rw [hhist 0]
        rfl
      _ = R := S.request 0
  subst R
  have hLaterBase : LaterRequestExtension R₀ (joinRequest b c L R₀ R') :=
    laterExtension_joinRequest b c L hLater
  have hvalBase : ∀ q sign (j : Fin m) z, z ∈ ((S₀.family.test q).geometry.room sign j).domain →
      (S₀.family.test q).ordinary.value z ∈ (joinRequest b c L R₀ R').ordinary.larger := by
    intro q sign j z hz
    have hT : pullPacketTest b c L (S₀.family.test q) = S.family.test q :=
      eq_of_heq (pullSelectedFamily_test_heq b c L P S₀ S hhist q)
    have hdom : z ∈ ((S.family.test q).geometry.room sign j).domain := by
      rw [← hT]
      exact hz
    have hord : (S.family.test q).ordinary.value z =
        complexAffineOrdinary c b L.symm ((S₀.family.test q).ordinary.value z) := by
      rw [← hT]
      rfl
    have h := hval q sign j z hdom
    rw [hord] at h
    exact h
  have hFitBase := affine_base_ordinaryRoomFits b c L P hfit
  have hBackgroundBase : BackgroundRoomFits P.core (R₀.withRoom (joinRequest b c L R₀ R').ordinary)
      (joinRequest b c L R₀ R') :=
    affine_original_backgroundRoomFits b c L P.core (S := (pullRequest b c L R₀).withRoom R'.ordinary)
      rfl rfl rfl rfl (fun x hx =>
        (mem_closure_preimage_homeo (complexAffineHomeomorph c b L.symm) R'.ordinary.larger x).mp hx) background
  obtain ⟨R₂, hRef₂, hLater₂, hFit₂, hJoins₂, hCollar₂, minShift, hmin, hback₂, hFamilies₂⟩ :=
    domains R₀ S₀ hCertified
      (joinRequest b c L R₀ R') hLaterBase (joinRequest_heldDemandsKept b c L held)
      hvalBase hFitBase hBackgroundBase
  refine ⟨pullRequest b c L R₂, ?_, ?_, ?_, ?_, ?_, minShift, hmin, ?_, ?_⟩
  · exact refines_trans (refines_pull_joinRequest b c L R₀ R') (pullRequest_refines hRef₂)
  · exact laterExtension_pull b c L hLater₂
  · exact affine_rebase_roomFits b c L P hFit₂
  · exact hJoins₂
  · exact hCollar₂
  · exact hback₂
  · intro shift hshift
    obtain ⟨S₂, hExact₂, hFloor₂, hSucc₂, hExpr₂, hClock₂, hPhase₂, hCertified₂, hGrowth₂, hDomains₂⟩ :=
      hFamilies₂ shift hshift
    let S₂' := pullSelectedFamily b c L P S₂
    refine ⟨S₂', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨bounds₂, hb₂⟩ := hExact₂ q
      refine ⟨pullBounds b c L bounds₂, ?_⟩
      change pullState b c L (P.data.availability.state (S₂.history q)) = _
      rw [hb₂]
      rfl
    · simpa [S₂', SelectedHistoryFamily.StartFloor, pullSelectedFamily, pullControlled,
        pullPacketTest, pullRequest, requestWithRoom] using hFloor₂
    · intro q
      have hOrig := hSucc₂ q
      have hTest := pullSelectedFamily_test_heq b c L P S₀ S hhist q
      have hTestEq : pullPacketTest b c L (S₀.family.test q) = S.family.test q :=
        eq_of_heq hTest
      have hPath := samePacketPath_pull b c L hOrig.1
      have hWork := packetTest_workingAnchor_heq hTest.symm
      have hLift := pullSelectedFamily_lift_eq b c L P S₀ S hhist q
      refine ⟨samePacketPath_heq hTest hPath HEq.rfl, ?_, ?_, ?_⟩
      · calc
          (S₂'.family.test q).workingAnchor = (S₂.family.test q).workingAnchor := rfl
          _ = (S₀.family.test q).workingAnchor + shift := hOrig.2.1
          _ = (pullPacketTest b c L (S₀.family.test q)).workingAnchor + shift := by rfl
          _ = (S.family.test q).workingAnchor + shift := by rw [hWork.symm]
      · calc
          (S₂'.evaluation q).lift = (S₂.evaluation q).lift := rfl
          _ = (S₀.evaluation q).lift := hOrig.2.2.1
          _ = (S.evaluation q).lift := hLift.symm
      · intro sign j hj
        have hj₀ : j ∈ R₀.retainedJoins := by
          simpa [pullRequest, requestWithRoom] using hj
        rcases hOrig.2.2.2 sign j hj₀ with ⟨heps, hgood, hcollar⟩
        refine ⟨?_, ?_, ?_⟩
        · change (pullPacketTest b c L (S₂.family.test q)).geometry.epsilon j = _
          rw [← hTestEq]
          simpa [pullPacketTest] using heps
        · change ∀ u,
            ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).start < u →
            ((S.family.test q).geometry.room sign j).start < u →
            ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).good u =
              ((S.family.test q).geometry.room sign j).good u
          rw [← hTestEq]
          simpa [pullPacketTest] using hgood
        · change ∀ z ∈ ((pullPacketTest b c L (S₂.family.test q)).geometry.room sign j).collar,
            ((S.family.test q).geometry.room sign j).start < z.re →
            z ∈ ((S.family.test q).geometry.room sign j).collar
          rw [← hTestEq]
          simpa [pullPacketTest] using hcollar
    · intro e he
      obtain ⟨e₀, he₀, heEq₀⟩ := hImage.2.2 e he
      obtain ⟨e₂, he₂, heEq₂⟩ := hExpr₂ e₀ he₀
      exact ⟨e₂, by simpa [S₂', pullSelectedFamily, pullControlled] using he₂,
        heEq₀.trans heEq₂⟩
    · obtain ⟨e, he, heEq⟩ := hClock₂
      exact ⟨e, by simpa [S₂', pullSelectedFamily, pullControlled] using he, heEq⟩
    · simpa [S₂', UniformHorizontalPhase, pullSelectedFamily, pullControlled, pullPacketTest]
        using hPhase₂
    · exact pullSelectedFamily_certified b c L P S₂ hCertified₂
    · exact pullSelectedFamily_growthAt b c L P S₂ hGrowth₂ fun L' hL' =>
        pushRequest_growthExtension_join b c L R₀ hL'
    · intro i sign j z hz
      have hT : pullPacketTest b c L (S₀.family.test i) = S.family.test i :=
        eq_of_heq (pullSelectedFamily_test_heq b c L P S₀ S hhist i)
      rw [← hT]
      exact hDomains₂ i sign j hz

/-- Specialize the transported rebase with domains to a real packet field. -/
theorem pull_rebase_with_domains (P : RealPacketField Tag F n b)
    (domains : Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
      P.data.uniform_forward_anchors) :
    CertifiedRebaseDomainsClause (pullAvailability b c L P P.data.availability)
      P.data.uniform_forward_anchors.rateConstant (fun Lr => pulledGrowth c L Lr
        (P.data.uniform_forward_anchors.growthBound (pushRequest b c L Lr)))
      (P.data.uniform_forward_anchors.TransportCertificate
        (V' := pullAvailability b c L P P.data.availability) id
        P.data.uniform_forward_anchors.rateConstant (fun Lr => pulledGrowth c L Lr
        (P.data.uniform_forward_anchors.growthBound (pushRequest b c L Lr)))) :=
  pull_datum_rebase_with_domains b c L (AffineDatumSource.ofReal P) domains


end Hilbert16.OrdinaryPacketPackages
