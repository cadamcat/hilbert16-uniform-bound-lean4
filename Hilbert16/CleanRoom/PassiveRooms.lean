import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.PassiveChart
import Hilbert16.CleanRoom.PassiveCoherence
import Hilbert16.CleanRoom.PassiveCut
import Hilbert16.CleanRoom.PassiveReply
import Hilbert16.CleanRoom.PassiveServed
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
import Hilbert16.Retest.FormalArray
/-! # Rooms, requests and curves of a list under a passive extension

The projection forgetting the passive coordinates is surjective, continuous and does not increase distances; a
neighbourhood of the extended germ which is a cylinder is the cylinder over a neighbourhood of the old germ. A room
cut by the cylinder over an old room closes inside the cylinder over the closed old room; the projected room of a
room closes inside the projection of the closed room. The new demands of a working request in a room over an old
request are those of the old request read through the projection, so the room fits of the old request give those
of the working request, and conversely the fits of the working request give those of the old request in the
projected room, as long as the named domains of the new request project to named domains of the old one. Later
requests, payments and equal demands pass between a working request and its old request, and so do slow real
curves: their projections are slow real curves of the old chart.
Source: `03-separation.tex:91–112,132–172`; `04-calculus.tex:34–77,101–127,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### The projection and the passive slice -/

theorem projection_insert (r : Space q) (t : ComplexSpace n) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q (passiveInsertC r t) = t := by
  funext i
  simp [passiveOrdinaryProjection, passiveInsertC]

theorem image_preimage_projection (V : Set (ComplexSpace n)) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q '' (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' V) = V :=
  image_preimage_eq V fun t => ⟨passiveInsertC (0 : Space q) t, projection_insert 0 t⟩

theorem continuous_passiveInsertC (r : Space q) : Continuous (passiveInsertC (n := n) r) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [passiveInsertC, Fin.append_left]
    exact continuous_apply j
  · simp only [passiveInsertC, Fin.append_right]
    exact continuous_const

theorem insert_complexify (b : Space n) (r : Space q) :
    passiveInsertC r (Hilbert16.Blueprint.complexify b) = Hilbert16.Blueprint.complexify (Fin.append b r) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [passiveInsertC, Hilbert16.Blueprint.complexify, Fin.append_left]
  · simp [passiveInsertC, Hilbert16.Blueprint.complexify, Fin.append_right]

/-- A cylinder which is a neighbourhood of the extended germ lies over a neighbourhood of the old germ. -/
theorem mem_nhds_of_preimage {U : Set (ComplexSpace n)}
    (h : passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U ∈ 𝓝 (Hilbert16.Blueprint.complexify (Fin.append b r))) :
    U ∈ 𝓝 (Hilbert16.Blueprint.complexify b) := by
  rw [← insert_complexify b r] at h
  have h' := (continuous_passiveInsertC r).continuousAt.preimage_mem_nhds h
  have e : passiveInsertC r ⁻¹' (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) = U := by
    ext t
    simp only [mem_preimage, projection_insert]
  rwa [e] at h'

/-! ### Closures of cut and projected rooms -/

theorem closure_cut_larger (O : OrdinaryRoom (n + q) (Fin.append b r)) (W : OrdinaryRoom n b) :
    closure (cutRoom O W).larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' closure W.larger := by
  rw [cutRoom_larger]
  exact (closure_mono inter_subset_right).trans
    ((passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.closure_preimage_subset _)

theorem projectedRoom_larger (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    (passiveProjectedRoom r O).larger = passiveOrdinaryProjection (𝕜 := ℂ) n q '' O.larger :=
  rfl

theorem closure_projected (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    closure (passiveProjectedRoom r O).larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q '' closure O.larger := by
  rw [projectedRoom_larger]
  exact closure_minimal (image_mono subset_closure)
    (O.larger_compact_closure.image (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous).isClosed

theorem closure_subset_projected (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    closure O.larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' closure (passiveProjectedRoom r O).larger := by
  have h : O.larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' (passiveProjectedRoom r O).larger :=
    fun x hx => mem_image_of_mem _ hx
  exact (closure_mono h).trans ((passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.closure_preimage_subset _)

/-! ### Room fits -/

section Fits

variable {P : RealPacketField Tag F n b} {R R' : PacketRequest m (n + q) k (Fin.append b r)}
  {S S' : PacketRequest m n k b}

theorem newLabel_passive_iff (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions) {sign : Bool}
    {α : PacketLabel m} :
    PacketRequest.NewLabel (passiveCore P q r) R R' sign α ↔ PacketRequest.NewLabel P.core S S' sign α := by
  unfold PacketRequest.NewLabel
  rw [labels, labels', uses, uses', trans, trans']
  rfl

theorem newItemDomain_passive (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    {U : Set (ComplexSpace (n + q))} (h : PacketRequest.NewItemDomain (passiveCore P q r) R R' U) :
    ∃ U₀, PacketRequest.NewItemDomain P.core S S' U₀ ∧ U = passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U₀ := by
  unfold PacketRequest.NewItemDomain at h
  rw [labels, labels', uses, uses', trans, trans'] at h
  rcases h with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact ⟨U₀, Or.inl ⟨t, ht, hnot, hU₀⟩, rfl⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact ⟨U₀, Or.inr (Or.inl ⟨x, hx, hnot, hU₀⟩), rfl⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact ⟨U₀, Or.inr (Or.inr ⟨u, hu, hnot, hU₀⟩), rfl⟩

theorem newItemDomain_passive_of (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    {U : Set (ComplexSpace n)} (h : PacketRequest.NewItemDomain P.core S S' U) :
    PacketRequest.NewItemDomain (passiveCore P q r) R R' (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U) := by
  unfold PacketRequest.NewItemDomain
  rw [labels, labels', uses, uses', trans, trans']
  rcases h with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
  · exact Or.inl ⟨t, ht, hnot, List.mem_map.mpr ⟨U, hU, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨x, hx, hnot, List.mem_map.mpr ⟨U, hU, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hnot, List.mem_map.mpr ⟨U, hU, rfl⟩⟩)

/-- Room fits of old requests give those of requests with the same demands in a room over the old room. -/
theorem ordinaryRoomFits_passive (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    (room : closure R.ordinary.larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' closure S.ordinary.larger)
    (reqs : ∀ U ∈ R'.ordinaryDomainRequirements, U ∉ R.ordinaryDomainRequirements → closure R.ordinary.larger ⊆ U)
    (h : OrdinaryRoomFits P.core S S') : OrdinaryRoomFits (passiveCore P q r) R R' := by
  refine ⟨fun sign α hα new => ?_, reqs, fun U new => ?_⟩
  · have hS := h.1 sign α hα ((newLabel_passive_iff labels labels' uses uses' trans trans').mp new)
    exact room.trans (preimage_mono hS)
  · obtain ⟨U₀, new₀, rfl⟩ := newItemDomain_passive labels labels' uses uses' trans trans' new
    exact room.trans (preimage_mono (h.2.2 U₀ new₀))

theorem newBackgroundLabel_passive (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions) {l : Fin m} {sign : Bool}
    {α : PacketLabel m} (h : NewBackgroundLabel (passiveCore P q r) R R' l sign α) :
    NewBackgroundLabel P.core S S' l sign α := by
  unfold NewBackgroundLabel PacketRequest.ActivatesBackgroundTransition at h ⊢
  rw [uses, uses', trans, trans'] at h
  exact h

theorem backgroundRoomFits_passive (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    (room : closure R.ordinary.larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' closure S.ordinary.larger)
    (h : BackgroundRoomFits P.core S S') : BackgroundRoomFits (passiveCore P q r) R R' :=
  fun l sign α hα new => room.trans (preimage_mono (h l sign α hα (newBackgroundLabel_passive uses uses' trans trans' new)))

end Fits

/-- The working request in a room inside the room of the new request and over the old room lies in its named
neighbourhoods when both requests do. -/
theorem roomInRequirements_working {N : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {O : OrdinaryRoom (n + q) (Fin.append b r)} (hO : O.larger ⊆ N.ordinary.larger)
    (hOW : closure O.larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' closure W.ordinary.larger)
    (hN : RoomInRequirements N) (hW : RoomInRequirements W) : RoomInRequirements (roomRequest r N W O) := by
  intro U hU near
  rcases List.mem_append.mp hU with hU | hU
  · exact (closure_mono hO).trans (hN U hU near)
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact hOW.trans (preimage_mono (hW U₀ hU₀ (mem_nhds_of_preimage near)))

/-- The fits of a working request in a room give those of the old request in the projected room, when the named
domains of the new request project to named domains of the old one. -/
theorem fits_project {P : RealPacketField Tag F n b} {N Q : PacketRequest m (n + q) k (Fin.append b r)}
    {W : PacketRequest m n k b} {O Rr : OrdinaryRoom (n + q) (Fin.append b r)}
    (hN : ∀ U ∈ N.ordinaryDomainRequirements,
      passiveOrdinaryProjection (𝕜 := ℂ) n q '' U ∈ W.ordinaryDomainRequirements)
    (h : OrdinaryRoomFits (passiveCore P q r) ((roomRequest r N W O).withRoom Rr) Q) :
    OrdinaryRoomFits P.core (W.withRoom (passiveProjectedRoom r Rr)) (projectRequest r Q) := by
  refine ⟨fun sign α hα new => ?_, fun U hU hnot => ?_, fun U new => ?_⟩
  · have hp : closure Rr.larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹'
        (P.core.coefficient sign (α.terminalExponent hα)).domain :=
      h.1 sign α hα ((newLabel_passive_iff (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)).mpr new)
    exact (closure_projected Rr).trans (image_subset_iff.mpr hp)
  · obtain ⟨U₁, hU₁, rfl⟩ := List.mem_map.mp hU
    have hnot₁ : U₁ ∉ ((roomRequest r N W O).withRoom Rr).ordinaryDomainRequirements := by
      intro hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnot (hN U₁ hmem)
      · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hmem
        apply hnot
        change passiveOrdinaryProjection (𝕜 := ℂ) n q '' (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U₀) ∈
          W.ordinaryDomainRequirements
        rw [image_preimage_projection]
        exact hU₀
    exact (closure_projected Rr).trans (image_mono (h.2.1 U₁ hU₁ hnot₁))
  · have hp : closure Rr.larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U :=
      h.2.2 _ (newItemDomain_passive_of (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) new)
    exact (closure_projected Rr).trans (image_subset_iff.mpr hp)

/-! ### Requests -/

/-- The projection of a list request of the extended germ: the projections of its controls and of its items. -/
def projectList {v : ℕ} (R : ListRequest m (n + q) k v (Fin.append b r)) : ListRequest m n k v b :=
  ⟨projectRequest r R.controls, fun e => projectRequest r (R.items e)⟩

/-- The named domains of all members of a list request, as the named domains of its controls. -/
def allRequirements {v N : ℕ} {c : Space N} (R : ListRequest m N k v c) : PacketRequest m N k c :=
  { R.controls with
    ordinaryDomainRequirements := (List.finRange v).flatMap fun e => (R.items e).ordinaryDomainRequirements }

theorem mem_allRequirements {v N : ℕ} {c : Space N} {R : ListRequest m N k v c} {e : Fin v} {U : Set (ComplexSpace N)}
    (h : U ∈ (R.items e).ordinaryDomainRequirements) : U ∈ (allRequirements R).ordinaryDomainRequirements :=
  List.mem_flatMap.mpr ⟨e, List.mem_finRange e, h⟩

theorem sameItems_project {R R' : PacketRequest m (n + q) k (Fin.append b r)} (h : R.SameItems R') :
    (projectRequest r R).SameItems (projectRequest r R') where
  labels := h.labels
  retainedJoins := h.retainedJoins
  domainUses := h.domainUses
  transitions := h.transitions
  normalizations := h.normalizations
  ordinary := by
    show passiveProjectedRoom r R'.ordinary = passiveProjectedRoom r R.ordinary
    rw [h.ordinary]
  ordinaryDomainRequirements := by
    show R'.ordinaryDomainRequirements.map _ = R.ordinaryDomainRequirements.map _
    rw [h.ordinaryDomainRequirements]

theorem sameBeforeCeiling_working {R R' : PacketRequest m (n + q) k (Fin.append b r)} {W W' : PacketRequest m n k b}
    (hR : R.SameBeforeCeiling R') (hW : W.SameBeforeCeiling W') (small : OrdinaryRoom (n + q) (Fin.append b r)) :
    (roomRequest r (R.withRoom small) W (cutRoom small W.ordinary)).SameBeforeCeiling
      (roomRequest r (R'.withRoom small) W' (cutRoom small W'.ordinary)) where
  labels := hW.labels
  retainedJoins := hW.retainedJoins
  domainUses := hW.domainUses
  derivatives := by
    show passivePullWords W'.derivatives ∪ R'.derivatives = passivePullWords W.derivatives ∪ R.derivatives
    rw [hW.derivatives, hR.derivatives]
  transitions := hW.transitions
  normalizations := hW.normalizations
  jetOrder := hW.jetOrder
  taylorOrder := hW.taylorOrder
  angularBufferPowers := hW.angularBufferPowers
  safeIntervalLength := hW.safeIntervalLength
  collarWindowConstant := hW.collarWindowConstant
  ordinary := by
    show cutRoom small W'.ordinary = cutRoom small W.ordinary
    rw [hW.ordinary]
  ordinaryDomainRequirements := by
    show R'.ordinaryDomainRequirements ++ W'.ordinaryDomainRequirements.map _ =
      R.ordinaryDomainRequirements ++ W.ordinaryDomainRequirements.map _
    rw [hW.ordinaryDomainRequirements, hR.ordinaryDomainRequirements]

/-- A later extension of a working request in a room over the old request is, projected, a later extension of the
old request. -/
theorem later_project {N Q : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {O : OrdinaryRoom (n + q) (Fin.append b r)}
    (hs : O.smaller ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.ordinary.smaller)
    (hl : O.larger ⊆ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' W.ordinary.larger)
    (h : LaterRequestExtension (roomRequest r N W O) Q) : LaterRequestExtension W (projectRequest r Q) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, rest⟩ := h
  refine ⟨⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, ?_⟩, rest⟩
  · intro v hv
    have hpull : passiveLiftWord n q k v ∈ passivePullWords (q := q) W.derivatives :=
      ((passiveWordFacts n q k).2.2.1 _ _).mpr ⟨v, hv, rfl⟩
    have hlift : passiveLiftWord n q k v ∈ Q.derivatives := h3 (Finset.mem_union_left _ hpull)
    exact ((passiveWordFacts n q k).2.1 _ _).mpr hlift
  · rintro _ ⟨x, hx, rfl⟩
    exact hs (h12 hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact hl (h13 hx)
  · intro U hU
    have hpre := h14 (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U)
      (List.mem_append_right _ (List.mem_map.mpr ⟨U, hU, rfl⟩))
    exact List.mem_map.mpr ⟨_, hpre, image_preimage_projection U⟩

/-- A request extends to the working request over a later extension of its projection, in a room inside its own. -/
theorem later_working {R' : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {O room : OrdinaryRoom (n + q) (Fin.append b r)} (h : LaterRequestExtension (projectRequest r R') W)
    (hs : O.smaller ⊆ R'.ordinary.smaller) (hl : O.larger ⊆ R'.ordinary.larger) :
    LaterRequestExtension R' (roomRequest r (R'.withRoom room) W O) := by
  obtain ⟨⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -⟩, rest⟩ := h
  exact ⟨⟨h1, h2, fun v hv => Finset.mem_union_right _ hv, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl,
    fun U hU => List.mem_append_left _ hU⟩, rest⟩

/-- A request pays the working request over an old request which its projection pays, in a room inside its own,
when the new request asks its words and named domains. -/
theorem pays_working {Q N : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {O : OrdinaryRoom (n + q) (Fin.append b r)} (h : PaysFiniteRequest (projectRequest r Q) W)
    (hd : Q.derivatives ⊆ N.derivatives)
    (hreq : ∀ U ∈ Q.ordinaryDomainRequirements, U ∈ N.ordinaryDomainRequirements)
    (hs : O.smaller ⊆ Q.ordinary.smaller) (hl : O.larger ⊆ Q.ordinary.larger) :
    PaysFiniteRequest Q (roomRequest r N W O) := by
  obtain ⟨⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -⟩, hb, hsafe, hcollar⟩ := h
  exact ⟨⟨h1, h2, fun v hv => Finset.mem_union_right _ (hd hv), h4, h5, h6, h7, h8, h9, h10, h11, hs, hl,
    fun U hU => List.mem_append_left _ (hreq U hU)⟩, hb, hsafe, hcollar⟩

/-- Working requests extend along later old requests, more words and named domains and a smaller room. -/
theorem later_roomRequest {N N' : PacketRequest m (n + q) k (Fin.append b r)} {W W' : PacketRequest m n k b}
    {O O' : OrdinaryRoom (n + q) (Fin.append b r)} (h : LaterRequestExtension W W')
    (hd : N.derivatives ⊆ N'.derivatives)
    (hreq : ∀ U ∈ N.ordinaryDomainRequirements, U ∈ N'.ordinaryDomainRequirements)
    (hs : O'.smaller ⊆ O.smaller) (hl : O'.larger ⊆ O.larger) :
    LaterRequestExtension (roomRequest r N W O) (roomRequest r N' W' O') := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, h14⟩, rest⟩ := h
  refine ⟨⟨h1, h2, Finset.union_subset_union ((passiveWordFacts n q k).2.2.2.2.2.2.2.2.1 _ _ h3) hd, h4, h5, h6,
    h7, h8, h9, h10, h11, hs, hl, fun U hU => ?_⟩, rest⟩
  rcases List.mem_append.mp hU with hU | hU
  · exact List.mem_append_left _ (hreq U hU)
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact List.mem_append_right _ (List.mem_map.mpr ⟨U₀, h14 U₀ hU₀, rfl⟩)

/-! ### Slow real curves -/

theorem norm_passiveProjection_real_le (y : Space (n + q)) :
    ‖passiveOrdinaryProjection (𝕜 := ℝ) n q y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm y (Fin.castAdd q j)

theorem iteratedDeriv_passiveProjection {x : ℝ → Space (n + q)} {u : ℝ} {a : ℕ} (h : ContDiffAt ℝ a x u) :
    iteratedDeriv a (fun s => passiveOrdinaryProjection (𝕜 := ℝ) n q (x s)) u =
      passiveOrdinaryProjection (𝕜 := ℝ) n q (iteratedDeriv a x u) := by
  have key := (passiveOrdinaryProjection (𝕜 := ℝ) n q).iteratedFDeriv_comp_left h (i := a) le_rfl
  have value := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin a => ℝ) (Space n) =>
    T fun _ => (1 : ℝ)) key
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at value
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact value

/-- A slow real curve of the passive chart projects to a slow real curve of the chart. -/
theorem realCurve_passive {K : PacketCore Tag F n b} {P : FreePath F} {x : ℝ → Space (n + q)}
    {box : Set (ComplexSpace (n + q))} {order : ℕ} {M u : ℝ} (h : RealCurveAt (passiveChart K q r) P x box order M u) :
    RealCurveAt K P (fun s => passiveOrdinaryProjection (𝕜 := ℝ) n q (x s))
      (passiveOrdinaryProjection (𝕜 := ℂ) n q '' box) order M u where
  smooth := (passiveOrdinaryProjection (𝕜 := ℝ) n q).contDiff.contDiffAt.comp u h.smooth
  inside := ⟨Hilbert16.Blueprint.complexify (x u), h.inside, (complexify_passiveProjection (x u)).symm⟩
  jets a ha hle := by
    rw [iteratedDeriv_passiveProjection (h.smooth.of_le (by exact_mod_cast hle))]
    exact (norm_passiveProjection_real_le _).trans (h.jets a ha hle)
  real_room := by
    rw [← freePathInput_passive P x u]
    exact h.real_room
  background := by
    rw [← freePathInput_passive P x u]
    exact h.background

/-- Good inputs which every old curve meets are met, through the projection, by every curve of the passive chart. -/
theorem meetsCurves_passive {K : PacketCore Tag F n b}
    {Good : (ℂ → Fin k → ℂ) → Option (Fin m) → Set (Space (n + k))}
    {near : Set (ComplexSpace n)} {order : ℕ} {length Cw : ℝ} (h : MeetsCurves K Good near order length Cw) :
    MeetsCurves (passiveChart K q r) (fun f o => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹' Good f o)
      (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near) order length Cw := by
  intro n₁ b₁ R₁ ι A hj ht htuned box hbox hsub M
  obtain ⟨far, hfar, hmeet⟩ := h A hj ht htuned (passiveOrdinaryProjection (𝕜 := ℂ) n q '' box)
    (hbox.image (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy) M
  refine ⟨far, hfar, fun i x a hstart hcurve => ?_⟩
  obtain ⟨u, hu, good⟩ := hmeet i (fun s => passiveOrdinaryProjection (𝕜 := ℝ) n q (x s)) a hstart
    (fun v hv => ⟨(hcurve v hv).1, realCurve_passive (hcurve v hv).2⟩)
  refine ⟨u, hu, ⟨?_, fun j hj active v hv window => ?_⟩⟩
  · have hv' := good.column
    rw [← freePathInput_passive (A.test i).path x u] at hv'
    exact hv'
  · have hv' := good.window j hj active v hv window
    rw [← freePathInput_passive (A.test i).path x v] at hv'
    exact hv'

/-- The sweeps of a chart read through the passive projection. -/
def passiveSweeps {K : PacketCore Tag F n b} {σ : Type} (S : CurveSweeps K σ) :
    CurveSweeps (passiveChart K q r) σ where
  value c x := S.value c (passiveInputProjection (𝕜 := ℝ) n q k x)
  owner := S.owner
  offset := S.offset
  period := S.period
  period_positive := S.period_positive
  near := passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' S.near
  near_open := S.near_open.preimage (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  near_mem := complexify_passive_mem S.near_mem
  order := S.order
  far A hj ht htuned box hbox hsub M := by
    obtain ⟨constant, hc, hcurves⟩ := S.far A hj ht htuned (passiveOrdinaryProjection (𝕜 := ℂ) n q '' box)
      (hbox.image (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy) M
    refine ⟨constant, hc, fun X V => ?_⟩
    obtain ⟨H, hH, hpaths⟩ := hcurves X V
    refine ⟨H, hH, fun i x a L hstart hcurve c s t hs ht' => ?_⟩
    obtain ⟨y, hy, hy', data⟩ := hpaths i (fun u => passiveOrdinaryProjection (𝕜 := ℝ) n q (x u)) a L hstart
      (fun u hu => ⟨(hcurve u hu).1, realCurve_passive (hcurve u hu).2⟩) c s t hs ht'
    refine ⟨y, hy, hy', fun u hu => ?_⟩
    obtain ⟨value, rest⟩ := data u hu
    refine ⟨?_, rest⟩
    rw [value, ← freePathInput_passive (A.test i).path x u]

/-- The good sweeps of a chart read through the passive projection. -/
def passiveGoodSweeps {K : PacketCore Tag F n b} (S : GoodSweeps K) : GoodSweeps (passiveChart K q r) :=
  ⟨S.index, S.finite, passiveSweeps S.sweeps⟩

/-- The good sets of the sweeps read through the projection are the preimages of the old ones. -/
theorem passiveGoodSweeps_sets {K : PacketCore Tag F n b} (S : GoodSweeps K) (δ : ℝ) (o : Option (Fin m)) :
    (passiveGoodSweeps (q := q) (r := r) S).sets δ o = passiveInputProjection (𝕜 := ℝ) n q k ⁻¹' S.sets δ o := by
  cases o <;> rfl

#print axioms mem_nhds_of_preimage
#print axioms ordinaryRoomFits_passive
#print axioms backgroundRoomFits_passive
#print axioms roomInRequirements_working
#print axioms fits_project
#print axioms sameBeforeCeiling_working
#print axioms later_project
#print axioms later_working
#print axioms pays_working
#print axioms later_roomRequest
#print axioms meetsCurves_passive

end Hilbert16.CleanRoom.PassiveLaw
