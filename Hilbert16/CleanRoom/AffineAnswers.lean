import Hilbert16.CleanRoom.AffineReply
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

end Answers

end Hilbert16.CleanRoom.AffineListed
