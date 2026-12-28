import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.SectionCurves
import Hilbert16.CleanRoom.SectionEstimates
import Hilbert16.CleanRoom.SectionRoomFits
import Hilbert16.CleanRoom.SectionSlab
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.Retest.FormalArray
/-! # Later requests of the restricted lists

A later request of a restricted list request is answered through an old later request: its
thickening, with the old words and the old named requirements of each item, the thickened
requirements which are not kept from the old ones, and an old room. The old room is a small ball
with the slab of the later room, cut by the old room. Its radius is fixed before the fit is known:
the fit of the later room with the later request asks finitely many open domains of the old core
to contain the section image of the closure of the later room, and the tube lemma gives one radius
for all of them. So the restricted request pays the old later request, the fit of the later room
gives the fit of the slab room, and the old answer restricts, with its fit, to the section.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:34–77,280–313,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Metric Hilbert16.Blueprint Hilbert16.OrdinaryProducers Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k}

/-- The restriction of a list request, with the kept requirements of each item. -/
abbrev sectionList (W : ListRequest m (n + 1) k v (0 : Space (n + 1))) : ListRequest m n k v (0 : Space n) :=
  sectionListRequest W (fun e => sectionReqs (W.items e).ordinaryDomainRequirements)

theorem sectionList_member (W : ListRequest m (n + 1) k v (0 : Space (n + 1))) (e : Fin v) :
    (sectionList W).member e = sectionItems (W.member e) := rfl

/-! ### The lifted request -/

open Classical in
/-- The old items of a later restricted item: its thickening, with the old words, the old named requirements and
the thickened requirements which are not kept from the old ones. -/
def liftItems (S : PacketRequest m (n + 1) k (0 : Space (n + 1))) (R' : PacketRequest m n k (0 : Space n)) :
    PacketRequest m (n + 1) k (0 : Space (n + 1)) :=
  { thickenPacketRequest R' with
    derivatives := S.derivatives ∪ (thickenPacketRequest R').derivatives
    derivatives_sublist := S.derivatives_sublist.union (thickenPacketRequest R').derivatives_sublist
    ordinaryDomainRequirements := S.ordinaryDomainRequirements ++
      ((R'.ordinaryDomainRequirements.filter fun U => decide (U ∉ sectionReqs S.ordinaryDomainRequirements)).map
        (complexOrdinaryProjection n ⁻¹' ·)) }

/-- The old list request of a later restricted list request, over an old room. -/
def liftList (W : ListRequest m (n + 1) k v (0 : Space (n + 1))) (R' : ListRequest m n k v (0 : Space n))
    (O : OrdinaryRoom (n + 1) 0) : ListRequest m (n + 1) k v (0 : Space (n + 1)) :=
  ⟨(thickenPacketRequest R'.controls).withRoom O, fun e => liftItems (W.items e) (R'.items e)⟩

variable {W W' : ListRequest m (n + 1) k v (0 : Space (n + 1))} {R' : ListRequest m n k v (0 : Space n)}
  {O : OrdinaryRoom (n + 1) 0}

/-- A later restricted member gives a later old member inside the old room. -/
theorem later_liftList {e : Fin v} (h : LaterRequestExtension ((sectionList W).member e) (R'.member e))
    (hs : O.smaller ⊆ W.controls.ordinary.smaller) (hl : O.larger ⊆ W.controls.ordinary.larger) :
    LaterRequestExtension (W.member e) ((liftList W R' O).member e) := by
  obtain ⟨⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -⟩, hjoin, hbuf, hsafe, hcollar, hnorm, hkeep⟩ := h
  exact ⟨⟨h1, h2, Finset.subset_union_left, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl,
    fun _ hU => List.mem_append_left _ hU⟩, hjoin, hbuf, hsafe, hcollar, hnorm, hkeep⟩

/-- A later restricted member refines the restriction of the old one. -/
theorem refines_section_liftList (e : Fin v)
    (hs : complexOrdinarySection n ⁻¹' O.smaller ⊆ R'.controls.ordinary.smaller)
    (hl : complexOrdinarySection n ⁻¹' O.larger ⊆ R'.controls.ordinary.larger) :
    (R'.member e).Refines (sectionItems ((liftList W R' O).member e)) := by
  classical
  refine ⟨fun _ h => h, fun _ h => h, fun w hw => ?_, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    fun _ h => h, le_rfl, le_rfl, le_rfl, hs, hl, fun U hU => ?_⟩
  · change w ∈ pullbackDerivativeWords n k
      ((W.items e).derivatives ∪ (thickenPacketRequest (R'.items e)).derivatives)
    exact (mem_pullbackDerivativeWords _ w).2
      (Finset.mem_union_right _ ((mem_thicken_derivatives (R'.items e) w).2 hw))
  · change U ∈ sectionReqs ((liftItems (W.items e) (R'.items e)).ordinaryDomainRequirements)
    by_cases hk : U ∈ sectionReqs (W.items e).ordinaryDomainRequirements
    · obtain ⟨V, hV, hkV, rfl⟩ := mem_sectionReqs.mp hk
      exact mem_sectionReqs.mpr ⟨V, List.mem_append_left _ hV, hkV, rfl⟩
    · refine mem_sectionReqs.mpr ⟨complexOrdinaryProjection n ⁻¹' U, List.mem_append_right _ ?_, kept_thicken U,
        section_preimage_projection U⟩
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hU, by simpa using hk⟩)

/-- What pays the old later member restricts to what pays the later restricted member. -/
theorem pays_liftList {Y : PacketRequest m (n + 1) k (0 : Space (n + 1))} (e : Fin v)
    (hs : complexOrdinarySection n ⁻¹' O.smaller ⊆ R'.controls.ordinary.smaller)
    (hl : complexOrdinarySection n ⁻¹' O.larger ⊆ R'.controls.ordinary.larger)
    (h : PaysFiniteRequest ((liftList W R' O).member e) Y) : PaysFiniteRequest (R'.member e) (sectionItems Y) :=
  PaysFiniteRequest.trans ⟨refines_section_liftList e hs hl, fun _ h => h, le_rfl, le_rfl⟩ (pays_section h)

/-! ### Fits -/

section Fits

variable {K : PacketCore Tag F (n + 1) 0}

/-- The fit of an old room with an old later request restricts to the fit of a section room whose section image
lies in the old room. -/
theorem fits_restrict {X Y : PacketRequest m (n + 1) k (0 : Space (n + 1))} {Rr : OrdinaryRoom n 0}
    (h : OrdinaryRoomFits K (X.withRoom O) Y) (inside : Rr.larger ⊆ complexOrdinarySection n ⁻¹' O.larger) :
    OrdinaryRoomFits (sectionCore K) ((sectionItems X).withRoom Rr) (sectionItems Y) := by
  have hc : closure Rr.larger ⊆ complexOrdinarySection n ⁻¹' closure O.larger :=
    (closure_mono inside).trans ((complexOrdinarySection n).continuous.closure_preimage_subset _)
  refine ⟨fun sign α hα hnew => hc.trans (preimage_mono (h.1 sign α hα hnew)), fun U hU hnot => ?_, fun U hU => ?_⟩
  · obtain ⟨V, hV, hk, rfl⟩ := mem_sectionReqs.mp hU
    have hV' : V ∉ (X.withRoom O).ordinaryDomainRequirements := fun hmem =>
      hnot ((mem_sectionReqs (L := X.ordinaryDomainRequirements)).mpr ⟨V, hmem, hk, rfl⟩)
    exact hc.trans (preimage_mono (h.2.1 V hV hV'))
  · obtain ⟨U₀, hnew, hopen, rfl⟩ := newItemDomain_section (K := K) (R := X.withRoom O) (R' := Y)
      rfl rfl rfl rfl rfl rfl hU
    rw [hopen.interior_eq]
    exact hc.trans (preimage_mono (h.2.2 U₀ hnew))

/-- A new item domain of an old later request restricts to a new item domain of the section core. -/
theorem newItemDomain_lift {R R₁ : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {S S₁ : PacketRequest m n k (0 : Space n)} (labels : S₁.labels = R₁.labels) (labelsR : S.labels = R.labels)
    (uses : S₁.domainUses = R₁.domainUses) (usesR : S.domainUses = R.domainUses)
    (transitions : S₁.transitions = R₁.transitions) (transitionsR : S.transitions = R.transitions)
    {U : Set (ComplexSpace (n + 1))} (h : PacketRequest.NewItemDomain K R R₁ U) :
    PacketRequest.NewItemDomain (sectionCore K) S S₁ (complexOrdinarySection n ⁻¹' interior U) := by
  rcases h with ⟨t, ht, hnt, hmem⟩ | ⟨x, hx, hnx, hmem⟩ | ⟨u, hu, hnu, hmem⟩
  · refine Or.inl ⟨t, by rw [transitions]; exact ht, by rw [transitionsR]; exact hnt, ?_⟩
    exact List.mem_map_of_mem hmem
  · refine Or.inr (Or.inl ⟨x, by rw [labels]; exact hx, by rw [labelsR]; exact hnx, ?_⟩)
    exact List.mem_map_of_mem hmem
  · refine Or.inr (Or.inr ⟨u, by rw [uses]; exact hu, by rw [usesR]; exact hnu, ?_⟩)
    exact List.mem_map_of_mem hmem

/-- The fit of a later restricted room gives the fit of the slab room with the old later member. -/
theorem fits_liftList {e : Fin v}
    (hproj : closure O.larger ⊆ complexOrdinaryProjection n ⁻¹' closure R'.controls.ordinary.larger)
    (hslab : ∀ D ∈ fitDomains K (W.member e) (liftItems (W.items e) (R'.items e)),
      (∀ y ∈ closure R'.controls.ordinary.larger, complexOrdinarySection n y ∈ D) → closure O.larger ⊆ D)
    (h : OrdinaryRoomFits (sectionCore K) (((sectionList W).member e).withRoom R'.controls.ordinary) (R'.member e)) :
    OrdinaryRoomFits K ((W.member e).withRoom O) ((liftList W R' O).member e) := by
  classical
  refine ⟨fun sign α hα hnew => hslab _ (Or.inl ⟨sign, α, hα, hnew, rfl⟩) fun y hy => h.1 sign α hα hnew hy,
    fun U hU hnot => ?_, fun U hU => ?_⟩
  · rcases List.mem_append.mp hU with hU | hU
    · exact absurd hU hnot
    · obtain ⟨U', hU', rfl⟩ := List.mem_map.mp hU
      obtain ⟨hU'R, hk⟩ := List.mem_filter.mp hU'
      have hk' : U' ∉ sectionReqs (W.items e).ordinaryDomainRequirements := by simpa using hk
      exact hproj.trans (preimage_mono (h.2.1 U' hU'R hk'))
  · refine hslab U (Or.inr hU) fun y hy => ?_
    have hsec := h.2.2 _ (newItemDomain_lift (K := K) (R := (W.member e).withRoom O)
      (R₁ := (liftList W R' O).member e) (S := ((sectionList W).member e).withRoom R'.controls.ordinary)
      (S₁ := R'.member e) rfl rfl rfl rfl rfl rfl hU) hy
    exact interior_subset hsec

end Fits

/-! ### The slab room of a later restricted request -/

/-- The old room of a later restricted list request. -/
structure LiftRoom (K : Fin v → PacketCore Tag F (n + 1) 0) (W : ListRequest m (n + 1) k v (0 : Space (n + 1)))
    (R' : ListRequest m n k v (0 : Space n)) (O : OrdinaryRoom (n + 1) 0) : Prop where
  smaller : O.smaller ⊆ W.controls.ordinary.smaller
  larger : O.larger ⊆ W.controls.ordinary.larger
  section_smaller : complexOrdinarySection n ⁻¹' O.smaller ⊆ R'.controls.ordinary.smaller
  section_larger : complexOrdinarySection n ⁻¹' O.larger ⊆ R'.controls.ordinary.larger
  contains : R'.controls.ordinary.larger ⊆ complexOrdinarySection n ⁻¹' W.controls.ordinary.larger →
    R'.controls.ordinary.larger ⊆ complexOrdinarySection n ⁻¹' O.larger
  projection : closure O.larger ⊆ complexOrdinaryProjection n ⁻¹' closure R'.controls.ordinary.larger
  slab : ∀ e, ∀ D ∈ fitDomains (K e) (W.member e) (liftItems (W.items e) (R'.items e)),
    (∀ y ∈ closure R'.controls.ordinary.larger, complexOrdinarySection n y ∈ D) → closure O.larger ⊆ D

/-- Every later restricted list request has an old room. -/
theorem exists_liftRoom (K : Fin v → PacketCore Tag F (n + 1) 0) (W : ListRequest m (n + 1) k v (0 : Space (n + 1)))
    (R' : ListRequest m n k v (0 : Space n)) : ∃ O, LiftRoom K W R' O := by
  let Kc := closure R'.controls.ordinary.larger
  let Ds : Set (Set (ComplexSpace (n + 1))) :=
    {D | (∃ e, D ∈ fitDomains (K e) (W.member e) (liftItems (W.items e) (R'.items e))) ∧
      ∀ y ∈ Kc, complexOrdinarySection n y ∈ D}
  have fin : Ds.Finite :=
    (Set.finite_iUnion fun e => fitDomains_finite (K e) (W.member e) (liftItems (W.items e) (R'.items e))).subset
      fun D hD => mem_iUnion.mpr hD.1
  have hopen : ∀ D ∈ Ds, IsOpen D := fun D hD => by
    obtain ⟨e, he⟩ := hD.1
    exact fitDomains_open _ _ _ D he
  obtain ⟨δ, hδ, hsub⟩ := exists_slab_subset_finite R'.controls.ordinary.larger_compact_closure fin hopen
    fun D hD => hD.2
  have hW0 : (0 : ComplexSpace (n + 1)) ∈ W.controls.ordinary.smaller := by
    have := W.controls.ordinary.contains_germ
    rwa [show (fun j => ((0 : Space (n + 1)) j : ℂ)) = 0 from complexify_zero_eq] at this
  obtain ⟨r, hr, hW, hR, hrδ⟩ := exists_slab_radius R'.controls.ordinary W.controls.ordinary hδ hW0
  exact ⟨slabRoom hr hW hR hrδ, slabRoom_smaller hr hW hR hrδ, slabRoom_larger hr hW hR hrδ,
    slabRoom_section_smaller hr hW hR hrδ, slabRoom_section_larger hr hW hR hrδ,
    fun hWl => section_mem_slabRoom hr hW hR hrδ hWl, (closure_slabRoom_subset hr hW hR hrδ).trans inter_subset_left,
    fun e D hD hin => (closure_slabRoom_subset hr hW hR hrδ).trans (hsub D ⟨⟨e, hD⟩, hin⟩)⟩

/-! ### Later answers -/

/-- What a later answer reaches for a later request: it pays the request for the members, it is later than the
answer, it has the selected joins of the request, and when the room of the request fits the request it keeps the
room and fits the answer. -/
def LaterReached {b : Space n} (K : Fin v → PacketCore Tag F n b) (P : Set (Fin v)) (W W₁ R : ListRequest m n k v b) :
    Prop :=
  (∀ e ∈ P, PaysFiniteRequest (R.member e) (W₁.member e) ∧ LaterRequestExtension (W.member e) (W₁.member e)) ∧
    W₁.controls.retainedJoins = R.controls.retainedJoins ∧
    ((∀ e ∈ P, OrdinaryRoomFits (K e) ((W.member e).withRoom R.controls.ordinary) (R.member e)) →
      R.controls.ordinary.larger ⊆ W₁.controls.ordinary.larger ∧
      ∀ e ∈ P, OrdinaryRoomFits (K e) ((W.member e).withRoom R.controls.ordinary) (W₁.member e))

/-- An old later answer for the lifted request restricts to a later answer for the restricted request. -/
theorem laterReached_section {K : Fin v → PacketCore Tag F (n + 1) 0} {P : Set (Fin v)} (hP : P.Nonempty)
    (hO : LiftRoom K W R' O) (later : ∀ e ∈ P, LaterRequestExtension ((sectionList W).member e) (R'.member e))
    (h : LaterReached K P W W' (liftList W R' O)) :
    LaterReached (fun e => sectionCore (K e)) P (sectionList W) (sectionList W') R' := by
  obtain ⟨e₀, he₀⟩ := hP
  have hWl : R'.controls.ordinary.larger ⊆ complexOrdinarySection n ⁻¹' W.controls.ordinary.larger := by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩, -⟩ := later e₀ he₀
    exact hl
  obtain ⟨hpl, hret, hcond⟩ := h
  refine ⟨fun e he => ⟨pays_liftList e hO.section_smaller hO.section_larger (hpl e he).1,
    later_section (hpl e he).2⟩, hret, fun hfit => ?_⟩
  obtain ⟨hsub, hfits⟩ := hcond fun e he => fits_liftList hO.projection (hO.slab e) (hfit e he)
  have hin := hO.contains hWl
  exact ⟨hin.trans (preimage_mono hsub), fun e he => fits_restrict (hfits e he) hin⟩

#print axioms later_liftList
#print axioms pays_liftList
#print axioms fits_restrict
#print axioms fits_liftList
#print axioms exists_liftRoom
#print axioms laterReached_section

end Hilbert16.CleanRoom.SectionLaw
