import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineReply
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The answers of a list carried by an affine change

The answers of a list over a served chart give answers of the list of the affine changes over the affine served chart.
An answer is kept; its working request is pulled back, with its truncations. Its rooms and fits pull back along the
complex affine change, which is a homeomorphism. A finite request of the new point is paid through its push; a later
request through the old working request with the derivative words of the pushed later request added. Every slow curve
of the new chart is carried to an old slow curve, with the jet bound times the norm of the linear part, so the good
inputs pulled back meet it. A family which the new chart carries pushes to a family which the old chart carries in the
same angular rooms, and the old reply on the pushed family pulls back (`pull_listReply`). The growth constant of a new
request is the pulled constant of the old growth constant of its push.
Source: `03-separation.tex:91–112,132–172,187–205,1146–1162`;
`04-calculus.tex:34–77,95–134,223–241,280–313,407–429,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

/-! ### The complex affine change on rooms -/

theorem closure_preimage_affine (U : Set (ComplexSpace n)) :
    closure (complexAffineOrdinary b c L ⁻¹' U) = complexAffineOrdinary b c L ⁻¹' closure U :=
  ((complexAffineHomeomorph b c L).preimage_closure U).symm

theorem preimage_preimage_inverse (U : Set (ComplexSpace n)) :
    complexAffineOrdinary c b L.symm ⁻¹' (complexAffineOrdinary b c L ⁻¹' U) = U := by
  ext z
  simp only [mem_preimage, complexAffineOrdinary_right_inv]

theorem preimage_inverse_preimage (U : Set (ComplexSpace n)) :
    complexAffineOrdinary b c L ⁻¹' (complexAffineOrdinary c b L.symm ⁻¹' U) = U := by
  ext z
  simp only [mem_preimage, complexAffineOrdinary_left_inv]

theorem mem_nhds_of_affine_preimage {U : Set (ComplexSpace n)}
    (h : complexAffineOrdinary b c L ⁻¹' U ∈ 𝓝 (Hilbert16.Blueprint.complexify c)) :
    U ∈ 𝓝 (Hilbert16.Blueprint.complexify b) := by
  have hc : ContinuousAt (complexAffineOrdinary c b L.symm) (Hilbert16.Blueprint.complexify b) :=
    (complexAffineOrdinary_continuous c b L.symm).continuousAt
  have hb : complexAffineOrdinary c b L.symm (Hilbert16.Blueprint.complexify b) =
      Hilbert16.Blueprint.complexify c := complexAffineOrdinary_base c b L.symm
  have h' : complexAffineOrdinary b c L ⁻¹' U ∈ 𝓝 (complexAffineOrdinary c b L.symm
      (Hilbert16.Blueprint.complexify b)) := by
    rw [hb]
    exact h
  have := hc.preimage_mem_nhds h'
  rwa [preimage_preimage_inverse] at this

/-! ### Room fits -/

section Fits

variable {K : PacketCore Tag F n b} {R R' : PacketRequest m n k c} {S S' : PacketRequest m n k b}

theorem newLabel_affine_iff (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions) {sign : Bool}
    {α : PacketLabel m} :
    PacketRequest.NewLabel (affineCore b c L K) R R' sign α ↔ PacketRequest.NewLabel K S S' sign α := by
  unfold PacketRequest.NewLabel
  rw [labels, labels', uses, uses', trans, trans']
  rfl

theorem newItemDomain_affine (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    {U : Set (ComplexSpace n)} (h : PacketRequest.NewItemDomain (affineCore b c L K) R R' U) :
    ∃ U₀, PacketRequest.NewItemDomain K S S' U₀ ∧ U = complexAffineOrdinary b c L ⁻¹' U₀ := by
  unfold PacketRequest.NewItemDomain at h
  rw [labels, labels', uses, uses', trans, trans'] at h
  rcases h with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact ⟨U₀, Or.inl ⟨t, ht, hnot, hU₀⟩, rfl⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact ⟨U₀, Or.inr (Or.inl ⟨x, hx, hnot, hU₀⟩), rfl⟩
  · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact ⟨U₀, Or.inr (Or.inr ⟨u, hu, hnot, hU₀⟩), rfl⟩

theorem newItemDomain_affine_of (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    {U : Set (ComplexSpace n)} (h : PacketRequest.NewItemDomain K S S' U) :
    PacketRequest.NewItemDomain (affineCore b c L K) R R' (complexAffineOrdinary b c L ⁻¹' U) := by
  unfold PacketRequest.NewItemDomain
  rw [labels, labels', uses, uses', trans, trans']
  rcases h with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
  · exact Or.inl ⟨t, ht, hnot, List.mem_map.mpr ⟨U, hU, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨x, hx, hnot, List.mem_map.mpr ⟨U, hU, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hnot, List.mem_map.mpr ⟨U, hU, rfl⟩⟩)

/-- Room fits of old requests give those of new requests with the same demands in a room over the old room. -/
theorem ordinaryRoomFits_affine (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    (room : closure R.ordinary.larger ⊆ complexAffineOrdinary b c L ⁻¹' closure S.ordinary.larger)
    (reqs : ∀ U ∈ R'.ordinaryDomainRequirements, U ∉ R.ordinaryDomainRequirements → closure R.ordinary.larger ⊆ U)
    (h : OrdinaryRoomFits K S S') : OrdinaryRoomFits (affineCore b c L K) R R' := by
  refine ⟨fun sign α hα new => ?_, reqs, fun U new => ?_⟩
  · have hS := h.1 sign α hα ((newLabel_affine_iff L labels labels' uses uses' trans trans').mp new)
    exact room.trans (preimage_mono hS)
  · obtain ⟨U₀, new₀, rfl⟩ := newItemDomain_affine L labels labels' uses uses' trans trans' new
    exact room.trans (preimage_mono (h.2.2 U₀ new₀))

/-- Room fits of new requests give those of old requests with the same demands in a room over the new room. -/
theorem ordinaryRoomFits_push (labels : R.labels = S.labels) (labels' : R'.labels = S'.labels)
    (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    (room : closure S.ordinary.larger ⊆ complexAffineOrdinary c b L.symm ⁻¹' closure R.ordinary.larger)
    (reqs : ∀ U ∈ S'.ordinaryDomainRequirements, U ∉ S.ordinaryDomainRequirements → closure S.ordinary.larger ⊆ U)
    (h : OrdinaryRoomFits (affineCore b c L K) R R') : OrdinaryRoomFits K S S' := by
  refine ⟨fun sign α hα new => ?_, reqs, fun U new => ?_⟩
  · have hR := h.1 sign α hα ((newLabel_affine_iff L labels labels' uses uses' trans trans').mpr new)
    refine room.trans fun z hz => ?_
    have := hR hz
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈
      (K.coefficient sign (α.terminalExponent hα)).domain at this
    rwa [complexAffineOrdinary_right_inv] at this
  · have hR := h.2.2 _ (newItemDomain_affine_of L labels labels' uses uses' trans trans' new)
    refine room.trans fun z hz => ?_
    have := hR hz
    simpa only [mem_preimage, complexAffineOrdinary_right_inv] using this

theorem newBackgroundLabel_affine (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions) {l : Fin m} {sign : Bool}
    {α : PacketLabel m} (h : NewBackgroundLabel (affineCore b c L K) R R' l sign α) :
    NewBackgroundLabel K S S' l sign α := by
  unfold NewBackgroundLabel PacketRequest.ActivatesBackgroundTransition at h ⊢
  rw [uses, uses', trans, trans'] at h
  exact h

theorem backgroundRoomFits_affine (uses : R.domainUses = S.domainUses) (uses' : R'.domainUses = S'.domainUses)
    (trans : R.transitions = S.transitions) (trans' : R'.transitions = S'.transitions)
    (room : closure R.ordinary.larger ⊆ complexAffineOrdinary b c L ⁻¹' closure S.ordinary.larger)
    (h : BackgroundRoomFits K S S') : BackgroundRoomFits (affineCore b c L K) R R' :=
  fun l sign α hα new => room.trans (preimage_mono (h l sign α hα (newBackgroundLabel_affine L uses uses' trans trans'
    new)))

end Fits

theorem roomInRequirements_pull {W : PacketRequest m n k b} (h : RoomInRequirements W) :
    RoomInRequirements (pullRequest b c L W) := by
  intro U hU near
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
  have hV' := h V hV (mem_nhds_of_affine_preimage L near)
  change closure (complexAffineOrdinary b c L ⁻¹' W.ordinary.larger) ⊆ _
  rw [closure_preimage_affine]
  exact preimage_mono hV'

/-! ### Requests -/

theorem sameItems_push {R R' : PacketRequest m n k c} (h : R.SameItems R') :
    (pushRequest b c L R).SameItems (pushRequest b c L R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations,
    congrArg (affineRoom c b L.symm) h.ordinary,
    congrArg (List.map (complexAffineOrdinary c b L.symm ⁻¹' ·)) h.ordinaryDomainRequirements⟩

theorem sameBeforeCeiling_pull {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (pullRequest b c L R).SameBeforeCeiling (pullRequest b c L R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, congrArg (pullWords L) h.derivatives, h.transitions, h.normalizations,
    h.jetOrder, h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant,
    congrArg (affineRoom b c L) h.ordinary,
    congrArg (List.map (complexAffineOrdinary b c L ⁻¹' ·)) h.ordinaryDomainRequirements⟩

theorem later_pull {R R' : PacketRequest m n k b} (h : LaterRequestExtension R R') :
    LaterRequestExtension (pullRequest b c L R) (pullRequest b c L R') :=
  ⟨pullRequest_refines h.1, h.2⟩

theorem later_pull_push {R' : PacketRequest m n k c} {W : PacketRequest m n k b}
    (h : LaterRequestExtension (pushRequest b c L R') W) : LaterRequestExtension R' (pullRequest b c L W) :=
  ⟨(refines_pull_push R').trans (pullRequest_refines h.1), h.2⟩

/-- An old request with the demands of a pushed new request and the derivative words of an old request added. -/
def liftRequest (W₀ : PacketRequest m n k b) (R : PacketRequest m n k c) : PacketRequest m n k b :=
  { pushRequest b c L R with
    derivatives := W₀.derivatives ∪ pushWords L R.derivatives
    derivatives_sublist := fun w hw v hv => by
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ (W₀.derivatives_sublist w h v hv)
      · exact Finset.mem_union_right _ (pushWords_sublistClosed L R.derivatives_sublist w h v hv) }

/-- The lifted list request. -/
def liftList {v : ℕ} (W : ListRequest m n k v b) (R : ListRequest m n k v c) : ListRequest m n k v b :=
  ⟨liftRequest L W.controls R.controls, fun e => liftRequest L (W.items e) (R.items e)⟩

theorem liftList_member {v : ℕ} (W : ListRequest m n k v b) (R : ListRequest m n k v c) (e : Fin v) :
    (liftList L W R).member e = liftRequest L (W.member e) (R.member e) := rfl

theorem later_lift {W₀ : PacketRequest m n k b} {R : PacketRequest m n k c}
    (h : LaterRequestExtension (pullRequest b c L W₀) R) : LaterRequestExtension W₀ (liftRequest L W₀ R) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩, rest⟩ := h
  refine ⟨⟨h1, h2, Finset.subset_union_left, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, ?_⟩, rest⟩
  · intro z hz
    have := hs (show complexAffineOrdinary c b L.symm z ∈ R.ordinary.smaller from hz)
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈ W₀.ordinary.smaller at this
    rwa [complexAffineOrdinary_right_inv] at this
  · intro z hz
    have := hl (show complexAffineOrdinary c b L.symm z ∈ R.ordinary.larger from hz)
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈ W₀.ordinary.larger at this
    rwa [complexAffineOrdinary_right_inv] at this
  · intro U hU
    have := hreq _ (List.mem_map_of_mem hU)
    change U ∈ R.ordinaryDomainRequirements.map (complexAffineOrdinary c b L.symm ⁻¹' ·)
    exact List.mem_map.mpr ⟨_, this, preimage_preimage_inverse L U⟩

theorem push_refines_lift (W₀ : PacketRequest m n k b) (R : PacketRequest m n k c) :
    (pushRequest b c L R).Refines (liftRequest L W₀ R) :=
  ⟨subset_rfl, subset_rfl, Finset.subset_union_right, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

theorem pays_lift {W₀ W' : PacketRequest m n k b} {R : PacketRequest m n k c}
    (h : PaysFiniteRequest (liftRequest L W₀ R) W') : PaysFiniteRequest R (pullRequest b c L W') :=
  ⟨(refines_pull_push R).trans (pullRequest_refines ((push_refines_lift L W₀ R).trans h.refines)), h.buffers,
    h.safe, h.collar⟩

theorem fits_lift {K : PacketCore Tag F n b} {W₀ : PacketRequest m n k b} {R : PacketRequest m n k c}
    {O : OrdinaryRoom n c} (h : OrdinaryRoomFits (affineCore b c L K) ((pullRequest b c L W₀).withRoom O) R) :
    OrdinaryRoomFits K (W₀.withRoom (affineRoom c b L.symm O)) (liftRequest L W₀ R) := by
  refine ordinaryRoomFits_push L (R := (pullRequest b c L W₀).withRoom O) (R' := R) rfl rfl rfl rfl rfl rfl ?_ ?_ h
  · change closure (complexAffineOrdinary c b L.symm ⁻¹' O.larger) ⊆
      complexAffineOrdinary c b L.symm ⁻¹' closure O.larger
    exact (closure_preimage_affine (b := c) (c := b) L.symm O.larger).subset
  · intro U hU hnot
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    have hV' : V ∉ ((pullRequest b c L W₀).withRoom O).ordinaryDomainRequirements := by
      intro hin
      obtain ⟨U', hU', rfl⟩ := List.mem_map.mp hin
      apply hnot
      change complexAffineOrdinary c b L.symm ⁻¹' (complexAffineOrdinary b c L ⁻¹' U') ∈
        W₀.ordinaryDomainRequirements
      rw [preimage_preimage_inverse]
      exact hU'
    have := h.2.1 V hV hV'
    change closure (complexAffineOrdinary c b L.symm ⁻¹' O.larger) ⊆ complexAffineOrdinary c b L.symm ⁻¹' V
    exact (closure_preimage_affine (b := c) (c := b) L.symm O.larger).subset.trans (preimage_mono this)

theorem fits_pull {K : PacketCore Tag F n b} {W₀ W' : PacketRequest m n k b} {O : OrdinaryRoom n c}
    (h : OrdinaryRoomFits K (W₀.withRoom (affineRoom c b L.symm O)) W') :
    OrdinaryRoomFits (affineCore b c L K) ((pullRequest b c L W₀).withRoom O) (pullRequest b c L W') := by
  have room : closure O.larger ⊆ complexAffineOrdinary b c L ⁻¹'
      closure (W₀.withRoom (affineRoom c b L.symm O)).ordinary.larger := by
    change _ ⊆ complexAffineOrdinary b c L ⁻¹' closure (complexAffineOrdinary c b L.symm ⁻¹' O.larger)
    rw [closure_preimage_affine, preimage_inverse_preimage]
  refine ordinaryRoomFits_affine L (S := W₀.withRoom (affineRoom c b L.symm O)) (S' := W') rfl rfl rfl rfl rfl rfl
    room ?_ h
  intro U hU hnot
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
  have hV' : V ∉ W₀.ordinaryDomainRequirements := fun hin => hnot (List.mem_map_of_mem hin)
  exact room.trans (preimage_mono (h.2.1 V hV hV'))

theorem larger_lift {O : OrdinaryRoom n c} {W' : PacketRequest m n k b}
    (h : (affineRoom c b L.symm O).larger ⊆ W'.ordinary.larger) :
    O.larger ⊆ (pullRequest b c L W').ordinary.larger := fun z hz =>
  h (show complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L z) ∈ O.larger by
    rw [complexAffineOrdinary_left_inv]
    exact hz)

/-! ### Slow curves -/

theorem iteratedDeriv_affine {x : ℝ → Space n} {u : ℝ} {a : ℕ} (ha : 0 < a) (h : ContDiffAt ℝ a x u) :
    iteratedDeriv a (fun s => affineOrdinaryMap b c L (x s)) u =
      L.toContinuousLinearMap (iteratedDeriv a x u) := by
  have hfun : (fun s => affineOrdinaryMap b c L (x s)) = fun s => (b - L c) + L.toContinuousLinearMap (x s) := rfl
  rw [hfun, iteratedDeriv_const_add ha]
  have key := L.toContinuousLinearMap.iteratedFDeriv_comp_left h (i := a) le_rfl
  have value := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin a => ℝ) (Space n) =>
    T fun _ => (1 : ℝ)) key
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at value
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact value

/-- A slow real curve of the affine chart is carried to a slow real curve of the chart. -/
theorem realCurve_affine {K : PacketCore Tag F n b} {P : FreePath F} {x : ℝ → Space n}
    {box : Set (ComplexSpace n)} {order : ℕ} {M u : ℝ} (h : RealCurveAt (affineCore b c L K) P x box order M u) :
    RealCurveAt K P (fun s => affineOrdinaryMap b c L (x s)) (complexAffineOrdinary b c L '' box) order
      (‖L.toContinuousLinearMap‖ * M) u where
  smooth := (contDiff_const.add L.toContinuousLinearMap.contDiff).contDiffAt.comp u h.smooth
  inside := ⟨Hilbert16.Blueprint.complexify (x u), h.inside, complexAffineOrdinary_real b c L (x u)⟩
  jets a ha hle := by
    rw [iteratedDeriv_affine L ha (h.smooth.of_le (by exact_mod_cast hle))]
    exact (L.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.jets a ha hle) (norm_nonneg _))
  real_room := by
    rw [← freePathInput_affine L P x u]
    exact h.real_room
  background := by
    rw [← freePathInput_affine L P x u]
    exact h.background

/-- Good inputs which every old curve meets are met, pulled back, by every curve of the affine chart. -/
theorem meetsCurves_affine {K : PacketCore Tag F n b}
    {Good : (ℂ → Fin k → ℂ) → Option (Fin m) → Set (Space (n + k))}
    {near : Set (ComplexSpace n)} {order : ℕ} {length Cw : ℝ} (h : MeetsCurves K Good near order length Cw) :
    MeetsCurves (affineCore b c L K) (fun f o => affinePacketInput k b c L ⁻¹' Good f o)
      (complexAffineOrdinary b c L ⁻¹' near) order length Cw := by
  intro n₁ b₁ R₁ ι A hj ht htuned box hbox hsub M
  obtain ⟨far, hfar, hmeet⟩ := h A hj ht htuned (complexAffineOrdinary b c L '' box)
    (hbox.image (complexAffineOrdinary_continuous b c L)) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    (‖L.toContinuousLinearMap‖ * M)
  refine ⟨far, hfar, fun i x a hstart hcurve => ?_⟩
  obtain ⟨u, hu, good⟩ := hmeet i (fun s => affineOrdinaryMap b c L (x s)) a hstart
    (fun v hv => ⟨(hcurve v hv).1, realCurve_affine L (hcurve v hv).2⟩)
  refine ⟨u, hu, ⟨?_, fun j hj active v hv window => ?_⟩⟩
  · have hv' := good.column
    rw [← freePathInput_affine L (A.test i).path x u] at hv'
    exact hv'
  · have hv' := good.window j hj active v hv window
    rw [← freePathInput_affine L (A.test i).path x v] at hv'
    exact hv'

/-- The sweeps of a chart read through the affine change. -/
def affineSweeps {K : PacketCore Tag F n b} {σ : Type} (S : CurveSweeps K σ) :
    CurveSweeps (affineCore b c L K) σ where
  value c' x := S.value c' (affinePacketInput k b c L x)
  owner := S.owner
  offset := S.offset
  period := S.period
  period_positive := S.period_positive
  near := complexAffineOrdinary b c L ⁻¹' S.near
  near_open := S.near_open.preimage (complexAffineOrdinary_continuous b c L)
  near_mem := complexify_affine_mem L S.near_mem
  order := S.order
  far A hj ht htuned box hbox hsub M := by
    obtain ⟨constant, hc, hcurves⟩ := S.far A hj ht htuned (complexAffineOrdinary b c L '' box)
      (hbox.image (complexAffineOrdinary_continuous b c L)) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
      (‖L.toContinuousLinearMap‖ * M)
    refine ⟨constant, hc, fun X V => ?_⟩
    obtain ⟨H, hH, hpaths⟩ := hcurves X V
    refine ⟨H, hH, fun i x a len hstart hcurve c' s t hs ht' => ?_⟩
    obtain ⟨y, hy, hy', data⟩ := hpaths i (fun u => affineOrdinaryMap b c L (x u)) a len hstart
      (fun u hu => ⟨(hcurve u hu).1, realCurve_affine L (hcurve u hu).2⟩) c' s t hs ht'
    refine ⟨y, hy, hy', fun u hu => ?_⟩
    obtain ⟨value, rest⟩ := data u hu
    refine ⟨?_, rest⟩
    rw [value, ← freePathInput_affine L (A.test i).path x u]

/-- The good sweeps of a chart read through the affine change. -/
def affineGoodSweeps {K : PacketCore Tag F n b} (S : GoodSweeps K) : GoodSweeps (affineCore b c L K) :=
  ⟨S.index, S.finite, affineSweeps L S.sweeps⟩

/-- The good sets of the sweeps read through the affine change are the preimages of the old ones. -/
theorem affineGoodSweeps_sets {K : PacketCore Tag F n b} (S : GoodSweeps K) (δ : ℝ) (o : Option (Fin m)) :
    (affineGoodSweeps (b := b) (c := c) L S).sets δ o = affinePacketInput k b c L ⁻¹' S.sets δ o := by
  cases o <;> rfl

/-! ### Carried families -/

theorem push_sourcePath {W : PacketRequest m n k b} (T : PacketTest F n c (pullRequest b c L W)) (t : ℝ) :
    affinePacketInput k b c L (packetRealSourcePath T t) = packetRealSourcePath (pushPacketTest b c L T) t :=
  affinePacketInput_append L _ _

theorem inAngularRooms_push {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F c (pullRequest b c L W) ι} (h : A.InAngularRooms) :
    (pushControlled b c L A).InAngularRooms :=
  h

theorem carries_push {C : PacketCore Tag F n b} {V : ServedChart C} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F c (pullRequest b c L W) ι} (h : (affineServedChart (c := c) L V).carrier.Carries A) :
    V.carrier.Carries (pushControlled b c L A) := by
  have h' := (affineServedChart (c := c) L V).carrier_carries.mp h
  refine V.carrier_carries.mpr ⟨fun i => h'.tuned i, fun i => h'.side_power i, fun i t ht => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h'.references i t ht
    have hs := push_sourcePath L (A.test i) t
    change affinePacketInput k b c L (packetRealSourcePath (A.test i) t) ∈ V.chart.realDomain at h1
    change (A.test i).path.referenceBackground t =
      V.chart.realBackgroundFunction (affinePacketInput k b c L (packetRealSourcePath (A.test i) t)) at h2
    rw [hs] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨T⟩ := h'.taylor
    exact ⟨affinePushTaylorControl L A V.chart.firstBand V.chart.firstBand_zero _ T⟩

/-! ### The answers -/

section Answers

variable {C : PacketCore Tag F n b} {v : ℕ}

theorem pulledGrowth_shape {G : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e P P', P.SameGrowthShape P' → G e P = G e P') :
    ∀ e (P P' : PacketRequest m n k c), P.SameGrowthShape P' →
      pulledGrowth c L P (G e (pushRequest b c L P)) = pulledGrowth c L P' (G e (pushRequest b c L P')) := by
  intro e P P' h
  have hpush : (pushRequest b c L P).SameGrowthShape (pushRequest b c L P') :=
    ⟨h.1, h.2.1, h.2.2.1, congrArg (pushWords L) h.2.2.2⟩
  unfold pulledGrowth
  rw [shape e _ _ hpush, h.2.2.2]

/-- The answers of a list carried to the affine change. -/
def affineAnswers {V : ServedChart C} {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (X : ListAnswers V Y G) :
    ListAnswers (affineServedChart (c := c) L V) (fun e => affineFrameAtom L (Y e))
      (fun e Q => pulledGrowth c L Q (G e (pushRequest b c L Q))) where
  Answer := X.Answer
  working a := pullList (c := c) L (X.working a)
  On := X.On
  on_subset := X.on_subset
  cuts a e h := affineCuts L (X.cuts a e h)
  cuts_canonical a e h t ht := X.cuts_canonical a e h t ht
  ordinary a e h t ht := by
    have ht' : (fun j => (affineOrdinaryMap b c L t j : ℂ)) ∈ (X.working a).controls.ordinary.larger := by
      have e1 := complexAffineOrdinary_real b c L t
      change complexAffineOrdinary b c L (fun j => (t j : ℂ)) ∈ (X.working a).controls.ordinary.larger at ht
      rw [e1] at ht
      exact ht
    exact X.ordinary a e h _ ht'
  fits a e h := by
    obtain ⟨h1, h2, h3⟩ := X.fits a e h
    have room : closure (complexAffineOrdinary b c L ⁻¹' (X.working a).controls.ordinary.larger) ⊆
        complexAffineOrdinary b c L ⁻¹' closure (X.working a).controls.ordinary.larger := by
      rw [closure_preimage_affine]
    exact ⟨ordinaryRoomFits_affine L (S := PacketRequest.empty (X.working a).controls.ordinary)
        (S' := { (X.working a).member e with ordinaryDomainRequirements := [] }) rfl rfl rfl rfl rfl rfl room
        (fun U hU => absurd hU List.not_mem_nil) h1,
      backgroundRoomFits_affine L (S := PacketRequest.empty (X.working a).controls.ordinary)
        (S' := (X.working a).member e) rfl rfl rfl rfl room h2, roomInRequirements_pull L h3⟩
  initial R := by
    obtain ⟨ceiling, hceil, serve⟩ := X.initial (pushRequest b c L R)
    refine ⟨ceiling, hceil, fun Rw hsame => ?_⟩
    obtain ⟨room, hopen, hmem, bound, W₀, h⟩ := serve (pushRequest b c L Rw) (sameItems_push L hsame)
    refine ⟨complexAffineOrdinary b c L ⁻¹' room, hopen.preimage (complexAffineOrdinary_continuous b c L),
      complexify_affine_mem L hmem, bound, pullRequest b c L W₀, fun R' hR' hle => ?_⟩
    obtain ⟨a, W, hOn, hW, hlater, hret, hroom, hj, ht, hW₀⟩ :=
      h (pushRequest b c L R') (sameBeforeCeiling_push L hR') hle
    exact ⟨a, pullRequest b c L W, hOn, fun e => congrArg (pullRequest b c L) (hW e), later_pull_push L hlater, hret,
      preimage_mono hroom, hj, ht, sameBeforeCeiling_pull L hW₀⟩
  later a P R hP hOn hlater := by
    obtain ⟨a', hOn', h1, h2, h3⟩ := X.later a P (liftList L (X.working a) R) hP hOn
      (fun e he => later_lift L (W₀ := (X.working a).member e) (hlater e he))
    refine ⟨a', hOn', fun e he => ⟨pays_lift L (W₀ := (X.working a).member e) (R := R.member e) (h1 e he).1, later_pull L (h1 e he).2⟩, h2, fun hfit => ?_⟩
    obtain ⟨hl, hf⟩ := h3 (fun e he => fits_lift L (W₀ := (X.working a).member e) (hfit e he))
    exact ⟨larger_lift L (O := R.controls.ordinary) hl,
      fun e he => fits_pull L (W₀ := (X.working a).member e) (O := R.controls.ordinary) (hf e he)⟩
  later_bounded a P hP hOn hret R₀ T := by
    obtain ⟨bound, hb⟩ := X.later_bounded a P hP hOn hret (liftList L (X.working a) R₀) T
    refine ⟨bound, fun R hR hitems hj ht hlater => ?_⟩
    obtain ⟨a', hOn', h1, h2, h3, hj', ht'⟩ := hb (liftList L (X.working a) R) hR
      (fun e he => by
        change liftRequest L ((X.working a).items e) (R.items e) = liftRequest L ((X.working a).items e) (R₀.items e)
        rw [hitems e he]) hj ht
      (fun e he => later_lift L (W₀ := (X.working a).member e) (hlater e he))
    refine ⟨a', hOn', fun e he => ⟨pays_lift L (W₀ := (X.working a).member e) (R := R.member e) (h1 e he).1, later_pull L (h1 e he).2⟩, h2, fun hfit => ?_, hj', ht'⟩
    obtain ⟨hl, hf⟩ := h3 (fun e he => fits_lift L (W₀ := (X.working a).member e) (hfit e he))
    exact ⟨larger_lift L (O := R.controls.ordinary) hl,
      fun e he => fits_pull L (W₀ := (X.working a).member e) (O := R.controls.ordinary) (hf e he)⟩
  good a := affineGoodSweeps (b := b) (c := c) L (X.good a)
  reply a u index on ι A hA hcarry seed hseed δ hδ := by
    have h := X.reply a index on ι (pushControlled b c L A) (inAngularRooms_push L hA) (carries_push L hcarry)
      (fun e i => Hilbert16.OrdinaryPacketPackages.pushFlagEvaluation b c L
        (W := ((X.working a).select index).member e)
        (T := (A.withItems (pullRequest b c L ((X.working a).items (index e)))).test i) (seed e i)) hseed δ hδ
    have key := pull_listReply L (W := (X.working a).select index) seed h
    have same : (fun _ : Bool → Fin m → Tag => (affineGoodSweeps (b := b) (c := c) L (X.good a)).sets δ) =
        fun lift o => affinePacketInput k b c L ⁻¹' (fun _ : Bool → Fin m → Tag => (X.good a).sets δ) lift o := by
      funext lift o
      exact affineGoodSweeps_sets L (X.good a) δ o
    first
      | (rw [same]; exact key)
      | exact same ▸ key
      | exact same.symm ▸ key

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft in
/-- Push the selected admission through the affine change and read its literal working family. -/
def affinePreparedAnswers {V : ServedChart C} {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (X : PreparedListAnswers V Y G) :
    PreparedListAnswers (affineServedChart (c := c) L V) (fun e => affineFrameAtom L (Y e))
      (fun e Q => pulledGrowth c L Q (G e (pushRequest b c L Q))) where
  Answer := X.Answer
  working a := pullList (c := c) L (X.working a)
  On := X.On
  on_subset := X.on_subset
  cuts a e h := affineCuts L (X.cuts a e h)
  cuts_canonical a e h t ht := X.cuts_canonical a e h t ht
  ordinary a e h t ht := by
    have ht' : (fun j => (affineOrdinaryMap b c L t j : ℂ)) ∈ (X.working a).controls.ordinary.larger := by
      have e1 := complexAffineOrdinary_real b c L t
      change complexAffineOrdinary b c L (fun j => (t j : ℂ)) ∈ (X.working a).controls.ordinary.larger at ht
      rw [e1] at ht
      exact ht
    exact X.ordinary a e h _ ht'
  fits a e h := by
    obtain ⟨h1, h2, h3⟩ := X.fits a e h
    have room : closure (complexAffineOrdinary b c L ⁻¹' (X.working a).controls.ordinary.larger) ⊆
        complexAffineOrdinary b c L ⁻¹' closure (X.working a).controls.ordinary.larger := by
      rw [closure_preimage_affine]
    exact ⟨ordinaryRoomFits_affine L (S := PacketRequest.empty (X.working a).controls.ordinary)
        (S' := { (X.working a).member e with ordinaryDomainRequirements := [] }) rfl rfl rfl rfl rfl rfl room
        (fun U hU => absurd hU List.not_mem_nil) h1,
      backgroundRoomFits_affine L (S := PacketRequest.empty (X.working a).controls.ordinary)
        (S' := (X.working a).member e) rfl rfl rfl rfl room h2, roomInRequirements_pull L h3⟩
  initial R := by
    obtain ⟨ceiling, hceil, serve⟩ := X.initial (pushRequest b c L R)
    refine ⟨ceiling, hceil, fun Rw hsame => ?_⟩
    obtain ⟨room, hopen, hmem, bound, W₀, h⟩ := serve (pushRequest b c L Rw) (sameItems_push L hsame)
    refine ⟨complexAffineOrdinary b c L ⁻¹' room, hopen.preimage (complexAffineOrdinary_continuous b c L),
      complexify_affine_mem L hmem, bound, pullRequest b c L W₀, fun R' hR' hle => ?_⟩
    obtain ⟨a, W, hOn, hW, hlater, hret, hroom, hj, ht, hW₀⟩ :=
      h (pushRequest b c L R') (sameBeforeCeiling_push L hR') hle
    exact ⟨a, pullRequest b c L W, hOn, fun e => congrArg (pullRequest b c L) (hW e), later_pull_push L hlater, hret,
      preimage_mono hroom, hj, ht, sameBeforeCeiling_pull L hW₀⟩
  later a P R hP hOn hlater := by
    obtain ⟨a', hOn', h1, h2, h3⟩ := X.later a P (liftList L (X.working a) R) hP hOn
      (fun e he => later_lift L (W₀ := (X.working a).member e) (hlater e he))
    refine ⟨a', hOn', fun e he => ⟨pays_lift L (W₀ := (X.working a).member e) (R := R.member e) (h1 e he).1, later_pull L (h1 e he).2⟩, h2, fun hfit => ?_⟩
    obtain ⟨hl, hf⟩ := h3 (fun e he => fits_lift L (W₀ := (X.working a).member e) (hfit e he))
    exact ⟨larger_lift L (O := R.controls.ordinary) hl,
      fun e he => fits_pull L (W₀ := (X.working a).member e) (O := R.controls.ordinary) (hf e he)⟩
  later_bounded a P hP hOn hret R₀ T := by
    obtain ⟨bound, hb⟩ := X.later_bounded a P hP hOn hret (liftList L (X.working a) R₀) T
    refine ⟨bound, fun R hR hitems hj ht hlater => ?_⟩
    obtain ⟨a', hOn', h1, h2, h3, hj', ht'⟩ := hb (liftList L (X.working a) R) hR
      (fun e he => by
        change liftRequest L ((X.working a).items e) (R.items e) = liftRequest L ((X.working a).items e) (R₀.items e)
        rw [hitems e he]) hj ht
      (fun e he => later_lift L (W₀ := (X.working a).member e) (hlater e he))
    refine ⟨a', hOn', fun e he => ⟨pays_lift L (W₀ := (X.working a).member e) (R := R.member e) (h1 e he).1, later_pull L (h1 e he).2⟩, h2, fun hfit => ?_, hj', ht'⟩
    obtain ⟨hl, hf⟩ := h3 (fun e he => fits_lift L (W₀ := (X.working a).member e) (hfit e he))
    exact ⟨larger_lift L (O := R.controls.ordinary) hl,
      fun e he => fits_pull L (W₀ := (X.working a).member e) (O := R.controls.ordinary) (hf e he)⟩
  good a := affineGoodSweeps (b := b) (c := c) L (X.good a)
  reserve := X.reserve
  reserve_nonnegative := X.reserve_nonnegative
  reply a u index on ι B hB hcarry seed hseed δ hδ := by
    let W := (X.working a).controls
    let A := B.weaken (refines_replyReference (pullRequest b c L W) (X.reserve_nonnegative a)) rfl
    let Wₑ := replyReferenceRequest W (X.reserve a) (X.reserve_nonnegative a)
    have h := X.reply a index on ι (pushControlled b c L (W := Wₑ) B)
      (inAngularRooms_push L hB) (carries_push L hcarry)
      (fun e i => Hilbert16.OrdinaryPacketPackages.pushFlagEvaluation b c L
        (W := ((X.working a).select index).member e)
        (T := (A.withItems (pullRequest b c L ((X.working a).items (index e)))).test i) (seed e i)) hseed δ hδ
    have key := pull_listReply L (W := (X.working a).select index) seed h
    have same : (fun _ : Bool → Fin m → Tag => (affineGoodSweeps (b := b) (c := c) L (X.good a)).sets δ) =
        fun lift o => affinePacketInput k b c L ⁻¹' (fun _ : Bool → Fin m → Tag => (X.good a).sets δ) lift o := by
      funext lift o
      exact affineGoodSweeps_sets L (X.good a) δ o
    first
      | (rw [same]; exact key)
      | exact same ▸ key
      | exact same.symm ▸ key

#print axioms affinePreparedAnswers

end Answers

#print axioms ordinaryRoomFits_affine
#print axioms fits_lift
#print axioms fits_pull
#print axioms meetsCurves_affine
#print axioms carries_push
#print axioms affineAnswers

end Hilbert16.CleanRoom.AffineListed
