import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewItemDomainAnti
import Hilbert16.Blueprint.Pending.NewLabelAnti
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.FramePolynomial.BackgroundItems
import Hilbert16.FramePolynomial.BackgroundLeaves
import Hilbert16.FramePolynomial.BackgroundRooms
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.InitialSourceDomainFit
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.OrdinaryPacketPackages.Pending.PolynomialInitialSourceDomains
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallDomains
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Room fit of the polynomial and background source preparation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- The later polynomial source request is the transition closure followed by the
ordinary source request. -/
private abbrev sourcePrep (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  polyOrdinarySourceRequest A p (polyTransitionClosure A p R)

/- The initial source plan after that polynomial source request. Its labels,
uses and transitions are those of the background source request. -/
private abbrev initialPrep (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (buildInitialSourcePlan C (sourcePrep A p R)).working

/- Background source preparation of the same polynomial source request. -/
private abbrev backgroundPrep (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  frameBackgroundSourceRequest C (sourcePrep A p R)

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
input transition generated from one. -/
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

/- The frame core lists background guards before the initial-source domains. -/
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

/- Background preparation appends coefficient domains and fixed smaller boxes to the
initial plan's requirements. -/
private theorem mem_backgroundPrep_requirements
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {U : Set (ComplexSpace n)} :
    U ∈ (backgroundPrep A p R).ordinaryDomainRequirements ↔
      U ∈ (initialPrep A p R).ordinaryDomainRequirements ∨
      (∃ x ∈ frameBackgroundTerminalLeaves C (sourcePrep A p R),
        ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain = U) ∨
      (∃ x ∈ frameBackgroundTerminalLeaves C (sourcePrep A p R),
        (frameBackgroundCoefficientRoom C x).smaller = U) := by
  have hdef : (backgroundPrep A p R).ordinaryDomainRequirements =
      (initialPrep A p R).ordinaryDomainRequirements ++
        ((frameBackgroundTerminalLeaves C (sourcePrep A p R)).map fun x =>
          ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain) ++
        frameBackgroundRoomRequirements C (sourcePrep A p R) := rfl
  rw [hdef, List.mem_append, List.mem_append]
  constructor
  · rintro ((hU | hU) | hU)
    · exact Or.inl hU
    · exact Or.inr (Or.inl (List.mem_map.mp hU))
    · rw [frameBackgroundRoomRequirements] at hU
      exact Or.inr (Or.inr (List.mem_map.mp hU))
  · rintro (hU | hU | hU)
    · exact Or.inl (Or.inl hU)
    · exact Or.inl (Or.inr (List.mem_map.mpr hU))
    · rw [frameBackgroundRoomRequirements]
      exact Or.inr (List.mem_map.mpr hU)

/- The background request and the initial plan list the same labels, uses and transitions. -/
private theorem newLabel_initial_of_background
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {K L : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    (h : PacketRequest.NewLabel C (backgroundPrep A p K) (backgroundPrep A p L) sign α) :
    PacketRequest.NewLabel C (initialPrep A p K) (initialPrep A p L) sign α := by
  unfold PacketRequest.NewLabel at h ⊢
  exact h

private theorem newItem_initial_of_background
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C (backgroundPrep A p K) (backgroundPrep A p L) U) :
    PacketRequest.NewItemDomain C (initialPrep A p K) (initialPrep A p L) U := by
  unfold PacketRequest.NewItemDomain at h ⊢
  exact h

/- A requirement of the earlier background source is a requirement of every request it refines. -/
private theorem not_mem_of_background_refines
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {K O : PacketRequest m n k b}
    (hprepK : (backgroundPrep A p K).Refines O)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ (backgroundPrep A p K).ordinaryDomainRequirements)
    (hnot : U ∉ O.ordinaryDomainRequirements) : False := by
  rcases hprepK with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hreq⟩
  exact hnot (hreq U hU)

/- A new original transition pays either background guard through the frame-core item clause. -/
private theorem new_transition_guard
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {K L O : PacketRequest m n k b}
    (hfit : OrdinaryRoomFits (framePolyCore A p) (K.overlay O) L)
    {t : TransitionRequest m} (ht : t ∈ L.transitions) (htK : t ∉ K.transitions)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ framePolyBackgroundTransitionDomains A p t) :
    closure O.ordinary.larger ⊆ U := by
  rcases hfit with ⟨_, _, hitem⟩
  have hnot : t ∉ (K.overlay O).transitions := by
    intro hto
    apply htK
    change t ∈ K.transitions at hto
    exact hto
  have hnew : PacketRequest.NewItemDomain (framePolyCore A p) (K.overlay O) L U :=
    Or.inl ⟨t, ht, hnot, mem_framePolyCore_transitionDomains_right A p t hU⟩
  have hclosure := hitem U hnew
  change closure O.ordinary.larger ⊆ U at hclosure
  exact hclosure

/- Pass new labels and item domains back through the earlier preparation's
refinement, then use the same initial-source domain assignment and its fit
reader. Split explicit requirements into original requirements, initial-source
requirements and background leaves. An old leaf origin would repeat its
fixed requirement in the earlier source and hence in O. A new origin pays
through the frame core's background transition-domain lists.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,280–313. -/
/-- A room fitting the frame-polynomial request fits the later polynomial
and background source request on the base core whenever it refines the
earlier source request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,280–313. -/
theorem frameSourcePreparation_roomFit (A : PacketTuple C s) (p : PacketPolynomial s)
    (K L O : PacketRequest m n k b) (hKL : K.Refines L)
    (hfit : OrdinaryRoomFits (framePolyCore A p) (K.overlay O) L)
    (hprepK : (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p K))).Refines O) :
    OrdinaryRoomFits C O (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p L))) := by
  have _ := hKL
  have hcharge :=
    (Classical.choose_spec (polynomialInitialSource_domains_exists A p)).2.2.2 K L
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    have hnewB : PacketRequest.NewLabel C (backgroundPrep A p K) (backgroundPrep A p L) sign α :=
      PacketRequest.NewLabel_anti C hprepK hnew
    exact framePolyInitialSourceDomain_fit A p K L O hfit _
      (hcharge.1 sign α hα (newLabel_initial_of_background A p hnewB))
  · intro U hU hnot
    rcases (mem_backgroundPrep_requirements A p).mp hU with hinit | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · by_cases hL : U ∈ L.ordinaryDomainRequirements
      · have hnotOv : U ∉ (K.overlay O).ordinaryDomainRequirements := by
          change U ∉ O.ordinaryDomainRequirements
          exact hnot
        have hsub := hfit.2.1 U hL hnotOv
        change closure O.ordinary.larger ⊆ U at hsub
        exact hsub
      · have hnotK : U ∉ (initialPrep A p K).ordinaryDomainRequirements := by
          intro hmem
          exact not_mem_of_background_refines A p hprepK
            ((mem_backgroundPrep_requirements A p).mpr (Or.inl hmem)) hnot
        exact framePolyInitialSourceDomain_fit A p K L O hfit U
          (hcharge.2.1 U hinit hnotK hL)
    · obtain ⟨t, ht, hxpoly⟩ := later_leaf_origin A p hx
      rcases Classical.em (t ∈ K.transitions) with htK | htK
      · exact False.elim (not_mem_of_background_refines A p hprepK
          ((mem_backgroundPrep_requirements A p).mpr (Or.inr (Or.inl
            ⟨x, old_origin_keeps_leaf A p htK hxpoly, rfl⟩))) hnot)
      · exact new_transition_guard A p hfit ht htK
          (backgroundLeaf_mem_transitionDomains A p t hxpoly).2
    · obtain ⟨t, ht, hxpoly⟩ := later_leaf_origin A p hx
      rcases Classical.em (t ∈ K.transitions) with htK | htK
      · exact False.elim (not_mem_of_background_refines A p hprepK
          ((mem_backgroundPrep_requirements A p).mpr (Or.inr (Or.inr
            ⟨x, old_origin_keeps_leaf A p htK hxpoly, rfl⟩))) hnot)
      · exact new_transition_guard A p hfit ht htK
          (backgroundLeaf_mem_transitionDomains A p t hxpoly).1
  · intro U hnew
    have hnewB : PacketRequest.NewItemDomain C (backgroundPrep A p K)
        (backgroundPrep A p L) U :=
      PacketRequest.NewItemDomain_anti C hprepK hnew
    exact framePolyInitialSourceDomain_fit A p K L O hfit U
      (hcharge.2.2 U (newItem_initial_of_background A p hnewB))

end Hilbert16.OrdinaryPacketPackages
