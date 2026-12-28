import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.SectionEstimates
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.Retest.FormalArray
/-! # Rooms, requirements and later requests on the zero section

The restricted request of an old request keeps a named requirement on the section unless its preimage
is a neighbourhood of the ordinary point while the requirement is not. Then a room inside the
requirements which are neighbourhoods restricts to a room inside the kept ones, every requirement of
a thickened request is kept, and refinement, payment, later extension and agreement before the
ceiling restrict. The fits of a room restrict: the coefficient and item domains of the section core
are section preimages of open domains.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:34–77,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryProducers Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-! ### Kept requirements -/

/-- An old named requirement is kept on the section unless its section preimage is a neighbourhood of the
ordinary point while it is not one. -/
def KeptOnSection (V : Set (ComplexSpace (n + 1))) : Prop :=
  ¬ (complexOrdinarySection n ⁻¹' V ∈ 𝓝 (complexify (0 : Space n)) ∧ V ∉ 𝓝 (complexify (0 : Space (n + 1))))

open Classical in
/-- The kept requirements on the section. -/
def sectionReqs (L : List (Set (ComplexSpace (n + 1)))) : List (Set (ComplexSpace n)) :=
  (L.filter fun V => decide (KeptOnSection V)).map (complexOrdinarySection n ⁻¹' ·)

theorem mem_sectionReqs {L : List (Set (ComplexSpace (n + 1)))} {U : Set (ComplexSpace n)} :
    U ∈ sectionReqs L ↔ ∃ V ∈ L, KeptOnSection V ∧ complexOrdinarySection n ⁻¹' V = U := by
  classical
  unfold sectionReqs
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

theorem complexify_zero_section :
    complexOrdinarySection n (complexify (0 : Space n)) = complexify (0 : Space (n + 1)) := by
  unfold complexify
  rw [complexOrdinarySection_ofReal, ordinaryZeroSection_zero]

theorem section_preimage_projection (U : Set (ComplexSpace n)) :
    complexOrdinarySection n ⁻¹' (complexOrdinaryProjection n ⁻¹' U) = U := by
  ext x
  simp [complexOrdinaryProjection_section]

/-- A thickened requirement is kept. -/
theorem kept_thicken (U : Set (ComplexSpace n)) : KeptOnSection (complexOrdinaryProjection n ⁻¹' U) := by
  rintro ⟨hU, hnot⟩
  apply hnot
  rw [section_preimage_projection] at hU
  have h0 : complexOrdinaryProjection n (complexify (0 : Space (n + 1))) = complexify (0 : Space n) := by
    rw [← complexify_zero_section, complexOrdinaryProjection_section]
  exact (complexOrdinaryProjection n).continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU)

/-- The restricted request of an old request, with its kept requirements. -/
abbrev sectionItems (W : PacketRequest m (n + 1) k (0 : Space (n + 1))) : PacketRequest m n k (0 : Space n) :=
  sectionRequest W (sectionReqs W.ordinaryDomainRequirements)

theorem roomInRequirements_section {W : PacketRequest m (n + 1) k (0 : Space (n + 1))} (h : RoomInRequirements W) :
    RoomInRequirements (sectionItems W) := by
  intro U hU hnhds
  obtain ⟨V, hV, hkept, rfl⟩ := mem_sectionReqs.mp hU
  have hVn : V ∈ 𝓝 (complexify (0 : Space (n + 1))) := by
    by_contra hnot
    exact hkept ⟨hnhds, hnot⟩
  exact ((complexOrdinarySection n).continuous.closure_preimage_subset _).trans (preimage_mono (h V hV hVn))

/-! ### Refinement, payment and later extension -/

theorem refines_thicken_section {R' : PacketRequest m n k (0 : Space n)} {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (h : (thickenPacketRequest R').Refines W) : R'.Refines (sectionItems W) := by
  have hp := pullback_refines_of_thicken R' W h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hreq⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun U hU => ?_⟩
  exact mem_sectionReqs.mpr ⟨_, hreq _ (List.mem_map_of_mem hU), kept_thicken U, section_preimage_projection U⟩

theorem refines_section {W W' : PacketRequest m (n + 1) k (0 : Space (n + 1))} (h : W.Refines W') :
    (sectionItems W).Refines (sectionItems W') := by
  obtain ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, htay, hb, hs, hlg, hr⟩ := h
  refine ⟨hl, hj, ?_, hu, hw, he, ht, hn, hjet, htay, hb, preimage_mono hs, preimage_mono hlg, ?_⟩
  · intro w hw'
    exact (mem_pullbackDerivativeWords _ _).mpr (hd ((mem_pullbackDerivativeWords _ _).mp hw'))
  · intro U hU
    obtain ⟨V, hV, hk, rfl⟩ := mem_sectionReqs.mp hU
    exact mem_sectionReqs.mpr ⟨V, hr V hV, hk, rfl⟩

theorem later_section {W W' : PacketRequest m (n + 1) k (0 : Space (n + 1))} (h : LaterRequestExtension W W') :
    LaterRequestExtension (sectionItems W) (sectionItems W') :=
  ⟨refines_section h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem later_thicken_section {R' : PacketRequest m n k (0 : Space n)} {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (h : LaterRequestExtension (thickenPacketRequest R') W) : LaterRequestExtension R' (sectionItems W) :=
  ⟨refines_thicken_section h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem pays_thicken_section {R' : PacketRequest m n k (0 : Space n)} {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (h : PaysFiniteRequest (thickenPacketRequest R') W) : PaysFiniteRequest R' (sectionItems W) :=
  ⟨refines_thicken_section h.refines, h.buffers, h.safe, h.collar⟩

theorem pays_section {W W' : PacketRequest m (n + 1) k (0 : Space (n + 1))} (h : PaysFiniteRequest W W') :
    PaysFiniteRequest (sectionItems W) (sectionItems W') :=
  ⟨refines_section h.refines, h.buffers, h.safe, h.collar⟩

theorem sameBeforeCeiling_section {W W' : PacketRequest m (n + 1) k (0 : Space (n + 1))} (h : W.SameBeforeCeiling W') :
    (sectionItems W).SameBeforeCeiling (sectionItems W') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, congrArg (pullbackDerivativeWords n k) h.derivatives, h.transitions,
    h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant,
    congrArg pullbackOrdinaryRoom h.ordinary, congrArg sectionReqs h.ordinaryDomainRequirements⟩

theorem sameBeforeCeiling_thicken {R R' : PacketRequest m n k (0 : Space n)} (h : R.SameBeforeCeiling R') :
    (thickenPacketRequest R).SameBeforeCeiling (thickenPacketRequest R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses,
    congrArg (fun D => D.map ⟨embedZeroSectionWord n k, embedZeroSectionWord_injective n k⟩) h.derivatives,
    h.transitions, h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant, congrArg thickenOrdinaryRoom h.ordinary,
    congrArg (List.map (complexOrdinaryProjection n ⁻¹' ·)) h.ordinaryDomainRequirements⟩

theorem sameItems_thicken {R R' : PacketRequest m n k (0 : Space n)} (h : R.SameItems R') :
    (thickenPacketRequest R).SameItems (thickenPacketRequest R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, congrArg thickenOrdinaryRoom h.ordinary,
    congrArg (List.map (complexOrdinaryProjection n ⁻¹' ·)) h.ordinaryDomainRequirements⟩

/-! ### Fits of rooms -/

section Fits

variable {K : PacketCore Tag F (n + 1) 0}

theorem closure_section_subset {S U : Set (ComplexSpace (n + 1))} (h : closure S ⊆ U) :
    closure (complexOrdinarySection n ⁻¹' S) ⊆ complexOrdinarySection n ⁻¹' U :=
  ((complexOrdinarySection n).continuous.closure_preimage_subset _).trans (preimage_mono h)

/-- The new item domains of the section core are section preimages of interiors of new item domains of the core. -/
theorem newItemDomain_section {R R' : PacketRequest m (n + 1) k (0 : Space (n + 1))} {S S' : PacketRequest m n k (0 : Space n)}
    (labels : S'.labels = R'.labels) (labelsR : S.labels = R.labels) (uses : S'.domainUses = R'.domainUses)
    (usesR : S.domainUses = R.domainUses) (transitions : S'.transitions = R'.transitions)
    (transitionsR : S.transitions = R.transitions) {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain (sectionCore K) S S' U) :
    ∃ U₀, PacketRequest.NewItemDomain K R R' U₀ ∧ IsOpen U₀ ∧ U = complexOrdinarySection n ⁻¹' interior U₀ := by
  rcases h with ⟨t, ht, hnt, hmem⟩ | ⟨x, hx, hnx, hmem⟩ | ⟨u, hu, hnu, hmem⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hmem
    refine ⟨U₀, Or.inl ⟨t, transitions ▸ ht, transitionsR ▸ hnt, hU₀⟩, K.transitionDomains_open t U₀ hU₀, rfl⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hmem
    refine ⟨U₀, Or.inr (Or.inl ⟨x, labels ▸ hx, labelsR ▸ hnx, hU₀⟩), K.labelDomains_open x U₀ hU₀, rfl⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hmem
    refine ⟨U₀, Or.inr (Or.inr ⟨u, uses ▸ hu, usesR ▸ hnu, hU₀⟩), K.useDomains_open u U₀ hU₀, rfl⟩

/-- The fit of a room with the items of a member restricts. -/
theorem ordinaryRoomFits_section {room : OrdinaryRoom (n + 1) 0} {X : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (h : OrdinaryRoomFits K (PacketRequest.empty room) { X with ordinaryDomainRequirements := [] }) :
    OrdinaryRoomFits (sectionCore K) (PacketRequest.empty (pullbackOrdinaryRoom room))
      { sectionItems X with ordinaryDomainRequirements := [] } := by
  refine ⟨fun sign α hα hnew => closure_section_subset (h.1 sign α hα hnew), fun U hU _ => absurd hU List.not_mem_nil,
    fun U hU => ?_⟩
  obtain ⟨U₀, hnew, hopen, rfl⟩ := newItemDomain_section (K := K) (R := PacketRequest.empty room)
    (R' := { X with ordinaryDomainRequirements := [] }) rfl rfl rfl rfl rfl rfl hU
  rw [hopen.interior_eq]
  exact closure_section_subset (h.2.2 U₀ hnew)

/-- The background fit of a room restricts. -/
theorem backgroundRoomFits_section {room : OrdinaryRoom (n + 1) 0} {X : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (h : BackgroundRoomFits K (PacketRequest.empty room) X) :
    BackgroundRoomFits (sectionCore K) (PacketRequest.empty (pullbackOrdinaryRoom room)) (sectionItems X) :=
  fun l sign α hα hnew => closure_section_subset (h l sign α hα hnew)

/-- The real points of a restricted room are in the ordinary domain of the section core. -/
theorem ordinary_section {room : OrdinaryRoom (n + 1) 0}
    (h : ∀ t : Space (n + 1), (fun j => (t j : ℂ)) ∈ room.larger → t ∈ K.ordinaryDomain) :
    ∀ t : Space n, (fun j => (t j : ℂ)) ∈ (pullbackOrdinaryRoom room).larger → t ∈ (sectionCore K).ordinaryDomain := by
  intro t ht
  change complexOrdinarySection n (fun j => (t j : ℂ)) ∈ room.larger at ht
  rw [complexOrdinarySection_ofReal] at ht
  exact h _ ht

end Fits

#print axioms roomInRequirements_section
#print axioms refines_thicken_section
#print axioms later_section
#print axioms ordinaryRoomFits_section
#print axioms backgroundRoomFits_section

end Hilbert16.CleanRoom.SectionLaw
