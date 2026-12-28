import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.FramePolynomial.BackgroundItems
import Hilbert16.FramePolynomial.BackgroundLeaves
import Hilbert16.FramePolynomial.BackgroundRooms
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.BackgroundFittedRoomContained
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceKeepsIn
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.PreparationRooms.Kept
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- The later source request is the transition closure followed by the polynomial
source request. Its transitions are the original transitions and the input
transitions they generate. -/
private abbrev sourcePrep (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  polyOrdinarySourceRequest A p (polyTransitionClosure A p R)

private theorem ordinary_smaller_subset_larger {n : ℕ} {b : Space n}
    (O : OrdinaryRoom n b) : O.smaller ⊆ O.larger :=
  fun _ hz => O.closure_inside (subset_closure hz)

/- A background terminal leaf of a request is a background leaf of one of its transitions. -/
private theorem mem_frameBackgroundTerminalLeaves_iff
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {x : Fin m × Bool × Space m} :
    x ∈ frameBackgroundTerminalLeaves C R ↔
      ∃ t ∈ R.transitions, x ∈ frameBackgroundTransitionLeaves C t := by
  constructor
  · intro hx
    unfold frameBackgroundTerminalLeaves at hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨sign, hsign, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    refine ⟨t, ht, ?_⟩
    unfold frameBackgroundTransitionLeaves
    exact List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨sign, hsign,
      List.mem_flatMap.mpr ⟨j, hj, hx⟩⟩⟩
  · rintro ⟨t, ht, hx⟩
    unfold frameBackgroundTransitionLeaves at hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨sign, hsign, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨sign, hsign,
      List.mem_flatMap.mpr ⟨j, hj, List.mem_flatMap.mpr ⟨t, ht, hx⟩⟩⟩⟩

/- A transition of the polynomial source request is an original transition or an
input transition generated from one, at the same budget data. -/
private theorem mem_sourcePrep_transitions (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {t' : TransitionRequest m} :
    t' ∈ (sourcePrep A p R).transitions ↔
      ∃ t ∈ R.transitions, t' ∈ t :: polyTransitionSourceTransitions A p t := by
  change t' ∈ R.transitions ++ polySourceTransitions A p (polyTransitionClosure A p R) ↔ _
  rw [List.mem_append]
  constructor
  · rintro (ht' | ht')
    · exact ⟨t', ht', List.mem_cons_self⟩
    · obtain ⟨t, ht, ht'⟩ := List.mem_flatMap.mp ht'
      exact ⟨t, ht, List.mem_cons_of_mem _ ht'⟩
  · rintro ⟨t, ht, ht'⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact Or.inl ht
    · exact Or.inr (List.mem_flatMap.mpr ⟨t, ht, ht'⟩)

/- Each generated background leaf contributes its fixed smaller box and its coefficient domain. -/
private theorem backgroundLeaf_mem_transitionDomains
    (A : PacketTuple C s) (p : PacketPolynomial s) (t : TransitionRequest m)
    {x : Fin m × Bool × Space m}
    (hx : x ∈ framePolyBackgroundTransitionLeaves A p t) :
    (frameBackgroundCoefficientRoom C x).smaller ∈ framePolyBackgroundTransitionDomains A p t ∧
      ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain ∈
        framePolyBackgroundTransitionDomains A p t := by
  unfold framePolyBackgroundTransitionDomains
  refine ⟨List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

/- The frame core lists polynomial transition domains and background guards
before the initial-source domains. -/
private theorem mem_framePolyCore_transitionDomains_right
    (A : PacketTuple C s) (p : PacketPolynomial s) (t : TransitionRequest m)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ framePolyBackgroundTransitionDomains A p t) :
    U ∈ (framePolyCore A p).transitionDomains t := by
  refine List.mem_append_left _ ?_
  change U ∈ ((polyOrdinaryTerminalCore A p).transitionDomains t ++
    framePolyBackgroundTransitionDomains A p t) ++
      (framePolyInitialSourceDomains A p).transition t
  exact List.mem_append_left _ (List.mem_append_right _ hU)

/- A room fit for the extended frame core restricts to the polynomial core:
polynomial label, transition and use domains are left summands. -/
private theorem ordinaryRoomFits_poly_of_frame
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {R R' : PacketRequest m n k b}
    (h : OrdinaryRoomFits (framePolyCore A p) R R') :
    OrdinaryRoomFits (polyOrdinaryTerminalCore A p) R R' := by
  rcases h with ⟨hlabel, hreq, hitem⟩
  refine ⟨?_, hreq, ?_⟩
  · intro sign α hlast hnew
    exact hlabel sign α hlast hnew
  · intro U hU
    apply hitem U
    rcases hU with hU | hU | hU
    · obtain ⟨t, ht, htn, hUt⟩ := hU
      refine Or.inl ⟨t, ht, htn, ?_⟩
      refine List.mem_append_left _ ?_
      change U ∈ ((polyOrdinaryTerminalCore A p).transitionDomains t ++
        framePolyBackgroundTransitionDomains A p t) ++
          (framePolyInitialSourceDomains A p).transition t
      exact List.mem_append_left _ (List.mem_append_left _ hUt)
    · obtain ⟨x, hx, hxn, hUx⟩ := hU
      refine Or.inr (Or.inl ⟨x, hx, hxn, ?_⟩)
      refine List.mem_append_left _ ?_
      change U ∈ (polyOrdinaryTerminalCore A p).labelDomains x ++
        (framePolyInitialSourceDomains A p).label x
      exact List.mem_append_left _ hUx
    · obtain ⟨u, hu, hun, hUu⟩ := hU
      refine Or.inr (Or.inr ⟨u, hu, hun, ?_⟩)
      refine List.mem_append_left _ ?_
      change U ∈ (polyOrdinaryTerminalCore A p).useDomains u ++
        (framePolyInitialSourceDomains A p).use u
      exact List.mem_append_left _ hUu

/- A later background leaf comes from an original transition or from one input transition. -/
private theorem later_leaf_origin (A : PacketTuple C s) (p : PacketPolynomial s)
    {L : PacketRequest m n k b} {x : Fin m × Bool × Space m}
    (hx : x ∈ frameBackgroundTerminalLeaves C (sourcePrep A p L)) :
    ∃ t ∈ L.transitions, x ∈ framePolyBackgroundTransitionLeaves A p t := by
  obtain ⟨u, hu, hxu⟩ := (mem_frameBackgroundTerminalLeaves_iff C (sourcePrep A p L)).mp hx
  obtain ⟨t, ht, hu⟩ := (mem_sourcePrep_transitions A p).mp hu
  refine ⟨t, ht, ?_⟩
  unfold framePolyBackgroundTransitionLeaves
  exact List.mem_flatMap.mpr ⟨u, hu, hxu⟩

/- The same original transition puts the same fixed coefficient leaf in the earlier source. -/
private theorem old_origin_keeps_leaf (A : PacketTuple C s) (p : PacketPolynomial s)
    {K : PacketRequest m n k b} {t : TransitionRequest m} (ht : t ∈ K.transitions)
    {x : Fin m × Bool × Space m}
    (hx : x ∈ framePolyBackgroundTransitionLeaves A p t) :
    x ∈ frameBackgroundTerminalLeaves C (sourcePrep A p K) := by
  unfold framePolyBackgroundTransitionLeaves at hx
  obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hx
  have huS : u ∈ (sourcePrep A p K).transitions :=
    (mem_sourcePrep_transitions A p).mpr ⟨t, ht, hu⟩
  exact (mem_frameBackgroundTerminalLeaves_iff C (sourcePrep A p K)).mpr ⟨u, huS, hxu⟩

/- An old origin repeats the fixed coefficient room; a new origin pays the smaller-box guard. -/
private theorem laterLeaf_coeffRoom (A : PacketTuple C s) (p : PacketPolynomial s)
    {K L O : PacketRequest m n k b}
    (hfit : OrdinaryRoomFits (framePolyCore A p) (K.overlay O) L)
    (hOsK : O.ordinary.smaller ⊆ (frameBackgroundFittedRoom C (sourcePrep A p K)).smaller)
    (hOlK : O.ordinary.larger ⊆ (frameBackgroundFittedRoom C (sourcePrep A p K)).larger)
    {x : Fin m × Bool × Space m}
    (hx : x ∈ frameBackgroundTerminalLeaves C (sourcePrep A p L)) :
    O.ordinary.smaller ⊆ (frameBackgroundCoefficientRoom C x).smaller ∧
      O.ordinary.larger ⊆ (frameBackgroundCoefficientRoom C x).larger := by
  obtain ⟨t, ht, hxpoly⟩ := later_leaf_origin A p hx
  rcases Classical.em (t ∈ K.transitions) with htK | htK
  · have hxK : x ∈ frameBackgroundTerminalLeaves C (sourcePrep A p K) :=
      old_origin_keeps_leaf A p htK hxpoly
    have hpair :=
      (frameBackgroundFittedRoom_contained C (sourcePrep A p K)).2.2.2.2 x hxK
    exact ⟨hOsK.trans hpair.1, hOlK.trans hpair.2⟩
  · rcases hfit with ⟨_, _, hitem⟩
    have hU : (frameBackgroundCoefficientRoom C x).smaller ∈
        (framePolyCore A p).transitionDomains t :=
      mem_framePolyCore_transitionDomains_right A p t
        (backgroundLeaf_mem_transitionDomains A p t hxpoly).1
    have hnot : t ∉ (K.overlay O).transitions := by
      intro hto
      apply htK
      change t ∈ K.transitions at hto
      exact hto
    have hnew : PacketRequest.NewItemDomain (framePolyCore A p) (K.overlay O) L
        ((frameBackgroundCoefficientRoom C x).smaller) :=
      Or.inl ⟨t, ht, hnot, hU⟩
    have hclosure : closure (K.overlay O).ordinary.larger ⊆
        (frameBackgroundCoefficientRoom C x).smaller := hitem _ hnew
    have hclosureO : closure O.ordinary.larger ⊆
        (frameBackgroundCoefficientRoom C x).smaller := by
      change closure O.ordinary.larger ⊆ _ at hclosure
      exact hclosure
    have hOl : O.ordinary.larger ⊆ (frameBackgroundCoefficientRoom C x).smaller :=
      fun z hz => hclosureO (subset_closure hz)
    exact ⟨(ordinary_smaller_subset_larger O.ordinary).trans hOl,
      hOl.trans (ordinary_smaller_subset_larger (frameBackgroundCoefficientRoom C x))⟩

/- Right fold of the fixed coefficient rooms onto the input room cut by the bounded room. -/
private def backgroundRoomFold (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) (leaves : List (Fin m × Bool × Space m)) :
    OrdinaryRoom n b :=
  leaves.foldr
    (fun x O => Hilbert16.OwningSymbols.roomInter (frameBackgroundCoefficientRoom C x) O)
    (Hilbert16.OwningSymbols.roomInter R.ordinary (frameBackgroundBoundRoom n b))

private theorem frameBackgroundFittedRoom_eq_fold (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) :
    frameBackgroundFittedRoom C R =
      backgroundRoomFold C R (frameBackgroundTerminalLeaves C R) := by
  unfold frameBackgroundFittedRoom backgroundRoomFold
  rfl

/- Both boxes lie in the folded room once they lie in the input room, the bounded room
and every coefficient room of the fold. -/
private theorem subset_backgroundRoomFold (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) (leaves : List (Fin m × Bool × Space m))
    {P : OrdinaryRoom n b}
    (hPs : P.smaller ⊆ R.ordinary.smaller) (hPl : P.larger ⊆ R.ordinary.larger)
    (hBs : P.smaller ⊆ (frameBackgroundBoundRoom n b).smaller)
    (hBl : P.larger ⊆ (frameBackgroundBoundRoom n b).larger)
    (hleafS : ∀ x ∈ leaves, P.smaller ⊆ (frameBackgroundCoefficientRoom C x).smaller)
    (hleafL : ∀ x ∈ leaves, P.larger ⊆ (frameBackgroundCoefficientRoom C x).larger) :
    P.smaller ⊆ (backgroundRoomFold C R leaves).smaller ∧
      P.larger ⊆ (backgroundRoomFold C R leaves).larger := by
  match leaves with
  | [] =>
    have hsmaller : (backgroundRoomFold C R []).smaller =
        R.ordinary.smaller ∩ (frameBackgroundBoundRoom n b).smaller := by
      unfold backgroundRoomFold
      rfl
    have hlarger : (backgroundRoomFold C R []).larger =
        R.ordinary.larger ∩ (frameBackgroundBoundRoom n b).larger := by
      unfold backgroundRoomFold
      rfl
    refine ⟨?_, ?_⟩
    · rw [hsmaller]
      intro z hz
      exact ⟨hPs hz, hBs hz⟩
    · rw [hlarger]
      intro z hz
      exact ⟨hPl hz, hBl hz⟩
  | y :: ys =>
    have hsmaller : (backgroundRoomFold C R (y :: ys)).smaller =
        (frameBackgroundCoefficientRoom C y).smaller ∩
          (backgroundRoomFold C R ys).smaller := by
      unfold backgroundRoomFold
      rfl
    have hlarger : (backgroundRoomFold C R (y :: ys)).larger =
        (frameBackgroundCoefficientRoom C y).larger ∩
          (backgroundRoomFold C R ys).larger := by
      unfold backgroundRoomFold
      rfl
    have ih := subset_backgroundRoomFold C R ys hPs hPl hBs hBl
      (fun x hx => hleafS x (List.mem_cons_of_mem _ hx))
      (fun x hx => hleafL x (List.mem_cons_of_mem _ hx))
    refine ⟨?_, ?_⟩
    · rw [hsmaller]
      intro z hz
      exact ⟨hleafS y List.mem_cons_self hz, ih.1 hz⟩
    · rw [hlarger]
      intro z hz
      exact ⟨hleafL y List.mem_cons_self hz, ih.2 hz⟩

/- Project frame-core fit to the polynomial core and apply polySource_keepsIn.
Each background leaf of the later source is generated by an original
transition or its polynomial input transitions. An old original transition
supplies the identical fixed coefficient room in the old preparation; a new
one pays its smaller-box guard through framePolyBackgroundTransitionDomains.
Use closure containment to put both comparison boxes in that fixed room.
The old preparation also pays the common bounded-room cut. Induct over the
later leaf fold and combine with the polynomial source box inclusions.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–127,280–313. -/
/-- The polynomial and background source preparation retains both boxes of
an already fitted comparison room inside the later input room.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–127,280–313. -/
theorem frameSourcePreparation_keepsIn (A : PacketTuple C s) (p : PacketPolynomial s) :
    PreparationKeepsFittedRoomsIn (framePolyCore A p)
      (fun R : PacketRequest m n k b => frameBackgroundSourceRequest C
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))) := by
  intro K L O hKL hOsL hOlL hfit hprepK
  have hSKO : (sourcePrep A p K).Refines O :=
    PacketRequest.Refines.trans
      (frameBackgroundSourceRequest_refines C (sourcePrep A p K)) hprepK
  have hfitPoly : OrdinaryRoomFits (polyOrdinaryTerminalCore A p) (K.overlay O) L :=
    ordinaryRoomFits_poly_of_frame A p hfit
  have hpoly := polySource_keepsIn A p K L O hKL hOsL hOlL hfitPoly hSKO
  have hordK : (frameBackgroundSourceRequest C (sourcePrep A p K)).ordinary =
      frameBackgroundFittedRoom C (sourcePrep A p K) := rfl
  rcases hprepK with ⟨_, _, _, _, _, _, _, _, _, _, _, hOsK, hOlK, _⟩
  rw [hordK] at hOsK hOlK
  have hcontK := frameBackgroundFittedRoom_contained C (sourcePrep A p K)
  have hboundS : O.ordinary.smaller ⊆ (frameBackgroundBoundRoom n b).smaller :=
    hOsK.trans hcontK.2.2.1
  have hboundL : O.ordinary.larger ⊆ (frameBackgroundBoundRoom n b).larger :=
    hOlK.trans hcontK.2.2.2.1
  have hleaf : ∀ x ∈ frameBackgroundTerminalLeaves C (sourcePrep A p L),
      O.ordinary.smaller ⊆ (frameBackgroundCoefficientRoom C x).smaller ∧
        O.ordinary.larger ⊆ (frameBackgroundCoefficientRoom C x).larger :=
    fun x hx => laterLeaf_coeffRoom A p hfit hOsK hOlK hx
  have hfold := subset_backgroundRoomFold C (sourcePrep A p L)
    (frameBackgroundTerminalLeaves C (sourcePrep A p L)) hpoly.1 hpoly.2 hboundS hboundL
    (fun x hx => (hleaf x hx).1) (fun x hx => (hleaf x hx).2)
  rw [← frameBackgroundFittedRoom_eq_fold] at hfold
  have hordL : (frameBackgroundSourceRequest C (sourcePrep A p L)).ordinary =
      frameBackgroundFittedRoom C (sourcePrep A p L) := rfl
  rw [hordL]
  exact hfold

end Hilbert16.OrdinaryPacketPackages
