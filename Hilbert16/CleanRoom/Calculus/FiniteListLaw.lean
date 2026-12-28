import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The law of a finite list

One statement for everything which the calculus carries about a finite list of scalars over one frame.
The frame has a served chart, which serves every finite request in one neighbourhood of the ordinary point. A finite
request of the list has common numerical controls, selected joins and ordinary room, and every member has its own
finite labels, words, transitions and domains. It is answered by a larger request of the same kind, whose
truncations are fixed before the families. The answers of all requests with the same labels, uses and transitions hold
in one ordinary room, which is fixed before the numerical controls and the derivative words. On every controlled family of an answer which the chart carries in its
angular rooms, the members of the answer have joint estimates, each at its own demands: common thresholds, the losses
of each member at the sources of every other member, simultaneous safe columns, and no exceptional growth above the
good real inputs. A later finite request on the same path keeps the selected joins and is answered again; its
ordinary room is kept when it fits the new demands of each member. The growth constants depend on the shape of the
smaller request alone. The germs of every member are determined by finitely many real jets.
Source: `03-separation.tex:78–205,1107–1115,1146–1162,1211–1254`;
`04-calculus.tex:34–77,90–158,223–241,280–313,407–429,663–713,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- A request with the items of a request with the same items is itself. -/
theorem PacketRequest.withItems_eq_self {Q S : PacketRequest m n k b} (labels : S.labels = Q.labels)
    (uses : S.domainUses = Q.domainUses) (words : S.derivatives = Q.derivatives) (transitions : S.transitions = Q.transitions)
    (normalizations : S.normalizations = Q.normalizations)
    (named : S.ordinaryDomainRequirements = Q.ordinaryDomainRequirements) : Q.withItems S = Q := by
  cases Q
  cases S
  dsimp only at labels uses words transitions normalizations named
  subst labels uses words transitions normalizations named
  rfl

theorem PacketRequest.SameItems.refl (R : PacketRequest m n k b) : R.SameItems R := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PacketRequest.SameItems.trans {R R' R'' : PacketRequest m n k b} (h : R.SameItems R') (h' : R'.SameItems R'') :
    R.SameItems R'' :=
  ⟨h'.labels.trans h.labels, h'.retainedJoins.trans h.retainedJoins, h'.domainUses.trans h.domainUses,
    h'.transitions.trans h.transitions, h'.normalizations.trans h.normalizations, h'.ordinary.trans h.ordinary,
    h'.ordinaryDomainRequirements.trans h.ordinaryDomainRequirements⟩

/-- Requests which agree before the ceiling have the same items. -/
theorem PacketRequest.SameBeforeCeiling.sameItems {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    R.SameItems R' :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩

theorem PacketRequest.SameItems.withRoom {R R' : PacketRequest m n k b} (h : R.SameItems R') (room : OrdinaryRoom n b) :
    (R.withRoom room).SameItems (R'.withRoom room) :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, rfl, h.ordinaryDomainRequirements⟩

variable {F : FlagSignature m k} {Q : PacketRequest m n k b} {ι : Type}

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

theorem ServedChart.carrier_carries (V : ServedChart C) {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} : V.carrier.Carries A ↔ V.Carries A :=
  ⟨fun h => ⟨h.tuned, h.side_power, h.references, h.taylor⟩, fun h => ⟨h.tuned, h.side_power, h.references, h.taylor⟩⟩

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

/-! ### Requests with the demands of each member -/

namespace ListRequest

/-- One request for all members. -/
def common (v : ℕ) (W : PacketRequest m n k b) : ListRequest m n k v b := ⟨W, fun _ => W⟩

theorem member_common (W : PacketRequest m n k b) (e : Fin v) : (common v W).member e = W := rfl

end ListRequest

/-! ### Joint estimates at the demands of each member -/

theorem crossLossBetween_iff {K K' : PacketCore Tag F n b} {Q : PacketRequest m n k b} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation K (A.test i)} {E' : ∀ i, PacketEvaluation K' (A.test i)}
    (B : DifferentiatedPacketBounds A E) (B' : DifferentiatedPacketBounds A E')
    (src : PacketSourceIndex B'.toUniformPacketBounds) (H : RateThreshold m) (ε c w : ℝ) :
    CrossLossBetween (Q := Q) (S := Q) (S' := Q) (A := A) (E := E) (E' := E') B B' src H ε c w ↔
      NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData src H ε c w := Iff.rfl

/-! ### Background labels of the demands -/

/-- A room which fits the background labels of all demands fits those of fewer demands, and a smaller room fits them. -/
theorem BackgroundRoomFits.demands {K : PacketCore Tag F n b} {room room' : OrdinaryRoom n b}
    {R S : PacketRequest m n k b} (fit : BackgroundRoomFits K (PacketRequest.empty room) R)
    (larger : closure room'.larger ⊆ closure room.larger) (uses : ∀ u ∈ S.domainUses, u ∈ R.domainUses)
    (transitions : ∀ t ∈ S.transitions, t ∈ R.transitions) : BackgroundRoomFits K (PacketRequest.empty room') S := by
  intro l sign α h new
  refine larger.trans (fit l sign α h ?_)
  rcases new with ⟨t, ht, rest⟩ | ⟨u, hu, rest⟩ | ⟨t, ht, rest⟩ |
    ⟨t, ht, ⟨side, u, hu, fresh, activation⟩, rest⟩
  · exact Or.inl ⟨t, transitions t ht, rest⟩
  · exact Or.inr (Or.inl ⟨u, uses u hu, rest⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, transitions t ht, rest⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨t, transitions t ht, ⟨side, u, uses u hu, fresh, activation⟩, rest⟩))

/-- Two cores with the same background atlases have the same background fits. -/
theorem BackgroundRoomFits.ofAtlas {K K' : PacketCore Tag F n b} (same : K.backgroundAtlas = K'.backgroundAtlas)
    {R R' : PacketRequest m n k b} (fit : BackgroundRoomFits K R R') : BackgroundRoomFits K' R R' := by
  intro l sign α h new
  have new' : NewBackgroundLabel K R R' l sign α := by
    unfold NewBackgroundLabel at new ⊢
    rw [same]
    exact new
  have := fit l sign α h new'
  rw [same] at this
  exact this

/-- Every ordinary room contains one whose closure lies in those named requirements of a request which are neighbourhoods
of the ordinary point: they are finitely many. -/
theorem exists_roomInRequirements (R : PacketRequest m n k b) (room : OrdinaryRoom n b) :
    ∃ small : OrdinaryRoom n b, small.smaller ⊆ room.smaller ∧ small.larger ⊆ room.larger ∧
      ∀ U ∈ R.ordinaryDomainRequirements, U ∈ nhds (complexify b) → closure small.larger ⊆ U := by
  let s : Set (Set (ComplexSpace n)) := {U | U ∈ R.ordinaryDomainRequirements ∧ U ∈ nhds (complexify b)}
  have fin : s.Finite := R.ordinaryDomainRequirements.finite_toSet.subset fun _ h => h.1
  have near : (⋂ U ∈ s, U) ∈ nhds (complexify b) := (Filter.biInter_mem fin).mpr fun _ h => h.2
  have germ : (fun j => (b j : ℂ)) ∈ interior (⋂ U ∈ s, U) := mem_interior_iff_mem_nhds.mpr near
  obtain ⟨middle, first, inside, _⟩ := room.bounded_refinement_within _ isOpen_interior germ
  obtain ⟨small, second, _, _⟩ := middle.bounded_refinement_within _ isOpen_interior germ
  have closed : closure small.larger ⊆ interior (⋂ U ∈ s, U) :=
    (closure_mono second).trans (middle.closure_inside.trans inside)
  have wide (r : OrdinaryRoom n b) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  refine ⟨small, (wide small).trans (second.trans ((wide middle).trans first)),
    second.trans ((wide middle).trans (first.trans (wide room))), fun U listed near => ?_⟩
  exact closed.trans (interior_subset.trans (biInter_subset_of_mem (show U ∈ s from ⟨listed, near⟩)))

/-! ### Answered requests -/

/-- A later request pays the earlier one. -/
theorem pays_of_later {U W : PacketRequest m n k b} (h : LaterRequestExtension U W) : PaysFiniteRequest U W :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The same finite demands on a smaller ordinary room are a later request. -/
theorem later_withRoom (R : PacketRequest m n k b) {room : OrdinaryRoom n b} (smaller : room.smaller ⊆ R.ordinary.smaller)
    (larger : room.larger ⊆ R.ordinary.larger) : LaterRequestExtension R (R.withRoom room) :=
  ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl, le_rfl, le_rfl,
    le_rfl, smaller, larger, fun _ h => h⟩, fun _ _ => le_rfl, fun _ h => h, le_rfl, le_rfl,
    fun _ here new => (new here).elim, fun _ here _ => here⟩

theorem _root_.Hilbert16.Blueprint.PacketRequest.sameItems_lowerAngles (R : PacketRequest m n k b)
    (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) : R.SameItems (R.lowerAngles ceiling positive) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem _root_.Hilbert16.Blueprint.PacketRequest.sameBeforeCeiling_lowerAngles (R : PacketRequest m n k b)
    (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) : R.SameBeforeCeiling (R.lowerAngles ceiling positive) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lower angles pay a request. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.pays_lowerAngles (R : PacketRequest m n k b)
    (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) :
    PaysFiniteRequest R (R.lowerAngles ceiling positive) :=
  ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => min_le_left _ _, fun _ h => h, subset_rfl,
    le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩, fun _ h => h, le_rfl, le_rfl⟩

/-- One answer of a finite request for the whole list at common demands, at angles below the ceiling of its items.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,494–537`. -/
theorem ListAnswers.exists_answer {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L G) (R : PacketRequest m n k b) : ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧
      PaysFiniteRequest R W ∧ W.retainedJoins = R.retainedJoins := by
  obtain ⟨ceiling, positive, serveAll⟩ := S.initial R
  obtain ⟨_, _, _, _, _, serve⟩ := serveAll R (PacketRequest.SameItems.refl R)
  obtain ⟨a, W, on, same, later, joins, _⟩ := serve (R.lowerAngles ceiling positive)
    (R.sameBeforeCeiling_lowerAngles ceiling positive) fun j _ => R.lowerAngles_below ceiling positive j
  exact ⟨a, W, on, same, (R.pays_lowerAngles ceiling positive).trans (pays_of_later later), joins⟩

/-- Packet data of a frame over its served chart. Their families are those which the chart carries, and they keep their
continuation at the marks of the free paths.
Source: `03-separation.tex:78–112,1211–1218`; `04-calculus.tex:46–77,95–158,223–241,663–713,751–817`. -/
structure FrameDatum (V : ServedChart C) (context : PacketData C) : Prop where
  carrier : context.carrier = V.carrier
  receipts : DatumReceipts context
  continued : RetainedContinuation context V.mark
  /-- The anchor families of the datum's own histories are carried by its chart.
  Source: `03-separation.tex:78–112`. -/
  anchors : ∀ (R : PacketRequest m n k b) (T : PacketTargets C (context.plan R).working),
    ∃ I : IndependentAnchorTests T (context.plan R).comparisons, context.carrier.Carries I.family ∧
      ∃ history : ℕ → context.availability.History, ∀ q,
        (context.availability.state (history q)).request = (context.plan R).working ∧
        HEq ((context.availability.state (history q)).family.test ()) (I.family.test q) ∧
        ((context.availability.state (history q)).evaluation ()).lift = (I.evaluation q).lift
  /-- The orders of the working requests are bounded on the requests which agree with a given one before the ceiling
  of its angles. Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,494–537`. -/
  orders : ∀ R : PacketRequest m n k b, ∃ bound : ℕ, ∀ R', R.SameBeforeCeiling R' →
    (context.plan R').working.jetOrder ≤ bound ∧ (context.plan R').working.taylorOrder ≤ bound
  /-- The working requests of the requests which agree with a given one before the ceiling of its angles agree with one
  request before the ceiling: what is planned depends, before the ceiling, only on the data before it.
  Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–43,417–425,494–537`. -/
  agree : ∀ R : PacketRequest m n k b, ∃ W₀ : PacketRequest m n k b, ∀ R', R.SameBeforeCeiling R' →
    W₀.SameBeforeCeiling (context.plan R').working

/-- A reply on good sets holds on smaller good sets. -/
theorem ListReply.anti {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin v → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ}
    {Good Good' : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (reply : ListReply W A L cuts seed G Good) (sub : ∀ l o, Good' l o ⊆ Good l o) :
    ListReply W A L cuts seed G Good' := by
  obtain ⟨J, lifts, cutoffs, truncations, backgrounds, growth, far, common, ready, good⟩ := reply
  exact ⟨J, lifts, cutoffs, truncations, backgrounds, growth, far, common, ready,
    fun e i u start target windows => good e i u start target (windows.mono (sub _))⟩

/-- **The columns of the answers.** Every slow real curve in the neighbourhood of the sweeps of an answer meets its
good sets, band by band, at every detuning up to one fixed with the answer and at every length.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
theorem ListAnswers.columns {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L G) (a : S.Answer) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, δ ≤ δ₀ → ∀ length : ℝ, 0 < length →
      MeetsCurves V.chart (fun _ => (S.good a).sets δ) (S.good a).sweeps.near (S.good a).sweeps.order length
        (S.working a).controls.collarWindowConstant := by
  obtain ⟨δ₀, pos, meets⟩ := (S.good a).meetsCurves
  exact ⟨δ₀, pos, fun δ hδ length hlen => meets δ hδ _ subset_rfl length _ hlen
    (S.working a).controls.collarWindowConstant_positive.le⟩

/-! ### Parts of a list -/

/-- The answered requests of a list answer every part of it, in any order.
Source: `03-separation.tex:91–112,1211–1254`. -/
def ListAnswers.select {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V L G) {u : ℕ} (index : Fin u ↪ Fin v) :
    ListAnswers V (fun e => L (index e)) fun e => G (index e) where
  Answer := S.Answer
  working a := (S.working a).select index
  On a P := S.On a (index '' P)
  on_subset a P P' sub on := S.on_subset a _ _ (image_mono sub) on
  cuts a e on := S.cuts a (index e) (by simpa only [image_singleton] using on)
  cuts_canonical a e on := S.cuts_canonical a (index e) _
  ordinary a e on := S.ordinary a (index e) (by simpa only [image_singleton] using on)
  fits a e on := S.fits a (index e) (by simpa only [image_singleton] using on)
  initial R := by
    obtain ⟨ceiling, positive, serveAll⟩ := S.initial R
    refine ⟨ceiling, positive, fun Rw alikeW => ?_⟩
    obtain ⟨room, opened, inside, bound, W₀, serve⟩ := serveAll Rw alikeW
    refine ⟨room, opened, inside, bound, W₀, fun R' alike below => ?_⟩
    obtain ⟨a, W, on, same, later, joins, fits⟩ := serve R' alike below
    exact ⟨a, W, S.on_subset a _ _ (subset_univ _) on, fun e => same (index e), later, joins, fits⟩
  later a P R some on extension := by
    classical
    let old : ListRequest m n k v b :=
      ⟨R.controls, fun l => if h : ∃ e, index e = l then R.items h.choose else (S.working a).items l⟩
    have items (e : Fin u) : old.items (index e) = R.items e := by
      have h : ∃ e', index e' = index e := ⟨e, rfl⟩
      change (if h : ∃ e', index e' = index e then R.items h.choose else _) = _
      rw [dite_eq_left h]
      exact congrArg R.items (index.injective h.choose_spec)
    have member (e : Fin u) : old.member (index e) = R.member e :=
      congrArg (PacketRequest.withItems R.controls) (items e)
    obtain ⟨a', on', paid, joins, room⟩ := S.later a (index '' P) old (some.image _) on (by
      rintro _ ⟨e, he, rfl⟩
      rw [member]
      exact extension e he)
    refine ⟨a', on', fun e he => ?_, joins, fun fits => ?_⟩
    · have h := paid (index e) (mem_image_of_mem index he)
      rw [member] at h
      exact h
    · obtain ⟨kept, fit⟩ := room (by
        rintro _ ⟨e, he, rfl⟩
        rw [member]
        exact fits e he)
      exact ⟨kept, fun e he => fit (index e) (mem_image_of_mem index he)⟩
  later_bounded a P some on joinless R₀ T := by
    classical
    let oldOf (Q : ListRequest m n k u b) : ListRequest m n k v b :=
      ⟨Q.controls, fun l => if h : ∃ e, index e = l then Q.items h.choose else (S.working a).items l⟩
    have itemsOf (Q : ListRequest m n k u b) (e : Fin u) : (oldOf Q).items (index e) = Q.items e := by
      have h : ∃ e', index e' = index e := ⟨e, rfl⟩
      change (if h : ∃ e', index e' = index e then Q.items h.choose else _) = _
      rw [dite_eq_left h]
      exact congrArg Q.items (index.injective h.choose_spec)
    obtain ⟨bound, serve⟩ := S.later_bounded a (index '' P) (some.image _) on joinless (oldOf R₀) T
    refine ⟨bound, fun R joinsR same jet taylor extension => ?_⟩
    let old := oldOf R
    have member (e : Fin u) : old.member (index e) = R.member e :=
      congrArg (PacketRequest.withItems R.controls) (itemsOf R e)
    obtain ⟨a', on', paid, joins, room, jetA, taylorA⟩ := serve old joinsR (by
      rintro _ ⟨e, he, rfl⟩
      rw [itemsOf, itemsOf]
      exact same e he) jet taylor (by
      rintro _ ⟨e, he, rfl⟩
      rw [member]
      exact extension e he)
    refine ⟨a', on', fun e he => ?_, joins, fun fits => ?_, jetA, taylorA⟩
    · have h := paid (index e) (mem_image_of_mem index he)
      rw [member] at h
      exact h
    · obtain ⟨kept, fit⟩ := room (by
        rintro _ ⟨e, he, rfl⟩
        rw [member]
        exact fits e he)
      exact ⟨kept, fun e he => fit (index e) (mem_image_of_mem index he)⟩
  good := S.good
  reply a w part on ι A angular carried seed marks δ hδ := by
    have on' : S.On a (range fun e => index (part e)) := by
      rw [show (fun e => index (part e)) = index ∘ part from rfl, range_comp]
      exact on
    exact S.reply a (fun e => index (part e)) on' ι A angular carried seed marks δ hδ

/-- The law passes to every part of a list. -/
theorem FiniteListLaw.select {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ} {L : Fin v → FrameAtom C}
    (law : FiniteListLaw V near order L) {u : ℕ} (index : Fin u ↪ Fin v) :
    FiniteListLaw V near order fun e => L (index e) := by
  obtain ⟨G, shape, ⟨S⟩⟩ := law.answered
  exact ⟨law.service, law.background_marks, fun e => law.marks (index e), ⟨law.reads.1, fun e => law.reads.2 (index e)⟩,
    fun e => law.coherent (index e),
    ⟨fun e => G (index e), fun e => shape (index e), ⟨S.select index⟩⟩, fun e => law.inside (index e),
    fun e => law.zero_pruned (index e)⟩

#print axioms Hilbert16.CleanRoom.ServedChart.carrier
#print axioms Hilbert16.CleanRoom.ServedChart.carrier_carries
#print axioms crossLossBetween_iff
#print axioms PacketRequest.pays_lowerAngles
#print axioms ListAnswers.exists_answer
#print axioms ListAnswers.select
#print axioms FiniteListLaw.select

end Hilbert16.CleanRoom.JointGrowth
