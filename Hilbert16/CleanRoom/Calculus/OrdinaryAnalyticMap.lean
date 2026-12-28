import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PreparationRoomFitOfItems
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticBounds
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticGrowth
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareShape
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceHeldEntries
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PreparationRooms.Kept
import Hilbert16.Retest.FormalArray
/-! # The prepared evaluation map of an analytic function of the ordinary coordinates

The preparation of a request adds the parent label and zero-child fringe use of each transition and cuts the
ordinary room to the ball of the function. The source plan of the constant tree lists both domains with the
transition, so a room which fits the later request over the earlier
one on the function fits the prepared later request on the frame (`OrdinaryAnalytic.Datum.prepare_roomFit`). The ball
is fixed, so the preparation keeps every fitted room (`OrdinaryAnalytic.Datum.prepare_keepsIn`). Evaluations of the
frame along prepared tests give evaluations of the function with the same lifts; request-level growth and
differentiated bounds transport at `|K|` plus the growth constant of the words of the request, with no side weight
(`OrdinaryAnalytic.Datum.map`).
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77,93–127,210–285`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.IndependentDerivatives
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### The uses of the preparation -/

/-- The coefficient domain of a terminal label is in the base list of the label pair. -/
theorem domain_mem_baseLabel' (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) {sign : Bool}
    {α : PacketLabel m} (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈ ItemDomainLists.baseLabel C X (sign, α) := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [PacketRequest.labelTerminalDomains, hα]

/-- The coefficient domain of the terminal label of a domain use is in the base list of the use. -/
theorem domain_mem_baseUse' (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) {sign : Bool}
    {α : PacketLabel m} (hα : α.1 = Fin.last m) {u : PacketDomainUse m} (hs : u.sign = sign) (hl : u.label = α) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈ ItemDomainLists.baseUse C X u := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  subst hs hl
  simp [PacketRequest.labelTerminalDomains, hα]

namespace Datum

variable (L : Datum n b)

/-- A label pair of the later preparation which the earlier one lacks comes from a new label pair of the later request
or from a use of the pair of a new transition. -/
theorem prepare_newLabelPair {R R' : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (hx : x ∈ (L.prepare R').labels) (hnx : x ∉ (L.prepare R).labels) :
    (x ∈ R'.labels ∧ x ∉ R.labels) ∨
      ∃ t ∈ R'.transitions, t ∉ R.transitions ∧ ∃ u ∈ coordinateTransitionPair t, (u.sign, u.label) = x := by
  rcases mem_coordinateSource_labels.mp hx with label | ⟨t, ht, rfl⟩
  · exact Or.inl ⟨label, fun h => hnx (mem_coordinateSource_labels.mpr (Or.inl h))⟩
  · exact Or.inr ⟨t, ht, fun old => hnx (coordinateSource_transition old).1,
      ⟨t.sign, ⟨t.band.castSucc, t.prefixValues⟩, none, t.band, .band⟩, List.mem_cons_self, rfl⟩

/-- A use of the later preparation which the earlier one lacks is a new use of the later request or a use of the pair
of a new transition. -/
theorem prepare_newUse {R R' : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ (L.prepare R').domainUses) (hnu : u ∉ (L.prepare R).domainUses) :
    (u ∈ R'.domainUses ∧ u ∉ R.domainUses) ∨
      ∃ t ∈ R'.transitions, t ∉ R.transitions ∧ u ∈ coordinateTransitionPair t := by
  rcases mem_coordinateSource_uses.mp hu with listed | cut
  · exact Or.inl ⟨listed, fun h => hnu (mem_coordinateSource_uses.mpr (Or.inl h))⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp cut
    exact Or.inr ⟨t, ht, fun old => hnu (coordinateSource_transition old).2,
      List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- The pair of a transition is among the uses which the source plan of the constant tree generates from it: the
parent use, and the use of the child `0`, which lies below every budget. -/
theorem pair_mem_sourceUses (K : PacketCore Tag F n b) (t : TransitionRequest m) {u : PacketDomainUse m}
    (hu : u ∈ coordinateTransitionPair t) : u ∈ derivSourceUses K (L.tree m) t := by
  unfold coordinateTransitionPair at hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact List.mem_cons_self
  · rw [List.mem_singleton] at hu
    subst hu
    unfold derivSourceUses
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨0, ?_, rfl⟩))
    rw [Finset.mem_toList, (sourcePrefixTruncation (L.tree m) t.sign t.band t.prefixValues t.budget).exact_terms]
    refine ⟨Set.mem_singleton 0, ?_⟩
    change (0 : ℝ) < max 0 t.budget + 1
    have := le_max_left (0 : ℝ) t.budget
    linarith

variable (K : PacketCore Tag F n b)

/-- A base domain of a use of the pair of a transition is listed with the transition. -/
theorem mem_transitionLists_of_use {t : TransitionRequest m} {u : PacketDomainUse m}
    (hu : u ∈ coordinateTransitionPair t) {U : Set (ComplexSpace n)}
    (hU : U ∈ ItemDomainLists.baseUse K ItemDomainLists.empty u) :
    U ∈ derivTransitionLists K ItemDomainLists.empty (L.tree m) t :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨u, L.pair_mem_sourceUses K t hu, List.mem_append_left _ (List.mem_append_left _ hU)⟩)

/-- A base domain of the label pair of a use of the pair of a transition is listed with the transition. -/
theorem mem_transitionLists_of_label {t : TransitionRequest m} {u : PacketDomainUse m}
    (hu : u ∈ coordinateTransitionPair t) {U : Set (ComplexSpace n)}
    (hU : U ∈ ItemDomainLists.baseLabel K ItemDomainLists.empty (u.sign, u.label)) :
    U ∈ derivTransitionLists K ItemDomainLists.empty (L.tree m) t :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨u, L.pair_mem_sourceUses K t hu, List.mem_append_left _ (List.mem_append_right _ hU)⟩)

variable (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain)

/-- The preparation has the room-fit clause of the function over the frame.
Source: `03-separation.tex:91–98,106–112,1146–1162`; `04-calculus.tex:46–77,210–285`. -/
theorem prepare_roomFit : PreparationRoomFit K (L.core K inside) L.prepare := by
  refine preparationRoomFit_of_itemDomains L.prepare (fun _ _ h => L.prepare_mono h) ?_ ?_ ?_
  · intro R R' _ sign α hα hnew
    rcases hnew with ⟨hx, hnx⟩ | ⟨u, hu, hnu, hs, hl⟩ | ⟨t, ht, hnt, a, ha, hcase⟩
    · rcases L.prepare_newLabelPair hx hnx with ⟨hx', hnx'⟩ | ⟨t, ht, hnt, u, hut, hux⟩
      · exact Or.inr (Or.inl ⟨(sign, α), hx', hnx',
          List.mem_append_left _ (domain_mem_baseLabel' K _ hα)⟩)
      · refine Or.inl ⟨t, ht, hnt, L.mem_transitionLists_of_label K hut ?_⟩
        rw [hux]
        exact domain_mem_baseLabel' K _ hα
    · rcases L.prepare_newUse hu hnu with ⟨hu', hnu'⟩ | ⟨t, ht, hnt, hut⟩
      · exact Or.inr (Or.inr ⟨u, hu', hnu',
          List.mem_append_left _ (List.mem_append_left _ (domain_mem_baseUse' K _ hα hs hl))⟩)
      · exact Or.inl ⟨t, ht, hnt, L.mem_transitionLists_of_use K hut (domain_mem_baseUse' K _ hα hs hl)⟩
    · refine Or.inl ⟨t, ht, hnt, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ?_))⟩
      rw [PacketRequest.transitionWindowDomains,
        dite_eq_left (PacketRequest.transitionWindowDomains_finite K t), Finset.mem_toList,
        Set.Finite.mem_toFinset]
      exact ⟨sign, α, hα, a, ha, hcase, rfl⟩
  · intro R R' _ U hU _ hR'
    exact absurd hU hR'
  · intro R R' _ U hU
    rcases hU with ⟨t, ht, hnt, hU⟩ | ⟨x, hx, hnx, hU⟩ | ⟨u, hu, hnu, hU⟩
    · exact Or.inl ⟨t, ht, hnt, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hU))⟩
    · rcases L.prepare_newLabelPair hx hnx with ⟨hx', hnx'⟩ | ⟨t, ht, hnt, u, hut, hux⟩
      · exact Or.inr (Or.inl ⟨x, hx', hnx', List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ hU))⟩)
      · refine Or.inl ⟨t, ht, hnt, L.mem_transitionLists_of_label K hut ?_⟩
        rw [hux]
        exact List.mem_append_left _ (List.mem_append_right _ hU)
    · rcases L.prepare_newUse hu hnu with ⟨hu', hnu'⟩ | ⟨t, ht, hnt, hut⟩
      · exact Or.inr (Or.inr ⟨u, hu', hnu', List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hU)))⟩)
      · exact Or.inl ⟨t, ht, hnt, L.mem_transitionLists_of_use K hut
          (List.mem_append_left _ (List.mem_append_right _ hU))⟩

/-- The preparation cuts the rooms to the fixed ball of the function, so it keeps every fitted room.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,210–285`. -/
theorem prepare_keepsIn : PreparationKeepsFittedRoomsIn (L.core K inside) L.prepare := by
  intro _ _ _ _ hSmall hLarge _ href
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOSmall, hOLarge, _⟩ := href
  exact ⟨fun x hx => ⟨hSmall hx, (hOSmall hx).2⟩, fun x hx => ⟨hLarge hx, (hOLarge hx).2⟩⟩

/-- The preparation keeps the growth shape of a request. -/
theorem prepare_sameShape {P Q : PacketRequest m n k b} (h : P.SameGrowthShape Q) :
    (L.prepare P).SameGrowthShape (L.prepare Q) :=
  coordinatePrepare_sameShape h

/-- The added parent labels and zero-child uses read the held items and entering prefixes of their transitions.
Source: `03-separation.tex:132–147,191–205`; `04-calculus.tex:101–127,280–304`. -/
theorem prepare_keepsHeld : PreparationKeepsHeld K L.prepare := by
  intro P R _ kept
  obtain ⟨labels, uses, normalizations, transitions, earlier⟩ := coordinateSource_heldItemsCovered kept.items
  exact ⟨⟨labels, uses, normalizations, transitions, earlier⟩, coordinateSource_entryPrefixes kept.items kept.entries⟩

/-- The prepared evaluation map from the frame to the function.
Source: `04-calculus.tex:93–127,210–285`. -/
def map : PreparedPacketEvaluationMap K (L.core K inside) where
  prepare := L.prepare
  refines := L.prepare_refines
  controlsSame := L.prepare_controlsSame
  evaluate := L.evaluate K inside
  lifts := fun _ _ _ => rfl
  terminal_lifts := fun _ _ _ => rfl
  evaluateOn := L.overlayEvaluate K inside
  coverage := L.overlayEvaluate_coverage K inside
  evaluateOn_lift := fun _ _ _ _ _ => rfl
  evaluateOn_terminalLift := fun _ _ _ _ _ => rfl
  growthTransport := fun Q G => |G| + L.growthConst Q.derivatives
  growthTransport_raiseSideWeight := fun _ _ _ => rfl
  growthControlInvariant := fun _ _ h => ⟨fun _ => by rw [h.2.2.2], L.prepare_sameShape h⟩
  sideNeed := fun _ _ => 0
  sideNeed_raiseSideWeight := fun _ _ _ => rfl
  prepare_transitions := fun P R => TransitionOrigins.identity P.transitions R.transitions
  prepare_held := L.prepare_keepsHeld K
  prepare_growthExtension := L.prepare_growthExtension
  prepare_raiseSideWeight := L.prepare_raiseSideWeight
  growthOfBase := L.growthOfBase K inside
  boundsOfBase := fun ι R O hPO A_base E_base _ B _ _ =>
    Exists.imp (fun _ h => h.1) (L.boundsOfBase_transport K inside ι R O hPO A_base E_base B)
  prepare_roomFit := L.prepare_roomFit K inside
  prepare_keepsIn := L.prepare_keepsIn K inside

end Datum

#print axioms Datum.pair_mem_sourceUses
#print axioms Datum.prepare_roomFit
#print axioms Datum.prepare_keepsIn
#print axioms Datum.prepare_keepsHeld
#print axioms Datum.map

end Hilbert16.CleanRoom.OrdinaryAnalytic
