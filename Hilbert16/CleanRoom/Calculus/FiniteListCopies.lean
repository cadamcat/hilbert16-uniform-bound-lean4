import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Copies of members of a list

The answered requests of a list answer every list of its members, also with repetitions (`ListAnswers.comap`). A later
request of the new list asks its own demands of each copy; the old member is asked the demands of its old working
request together with those of all its copies (`allItems`). Each copy pays its own request from the joined working
member, and the later extension keeps the join. So the law of a finite list passes to every list of its members
(`FiniteListLaw.comap`), in particular to the list with a copy of a member appended (`FiniteListLaw.snoc_member`).
Source: `03-separation.tex:91–112,1211–1254`; `04-calculus.tex:34–77,223–241,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v u : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-! ### Joined demands -/

open Classical in
/-- The demands of two requests together, at the numerical controls of the first. -/
def bothItems (S S' : PacketRequest m n k b) : PacketRequest m n k b :=
  { S with
    labels := S.labels ∪ S'.labels
    domainUses := S.domainUses ++ S'.domainUses
    derivatives := S.derivatives ∪ S'.derivatives
    derivatives_sublist := S.derivatives_sublist.union S'.derivatives_sublist
    transitions := S.transitions ++ S'.transitions
    normalizations := S.normalizations ∪ S'.normalizations
    ordinaryDomainRequirements := S.ordinaryDomainRequirements ++ S'.ordinaryDomainRequirements }

/-- The demands of a base request and of a list of requests together. -/
def allItems (base : PacketRequest m n k b) : List (PacketRequest m n k b) → PacketRequest m n k b
  | [] => base
  | S :: rest => bothItems S (allItems base rest)

/-- An item of the joined demands is one of the base or of a request of the list. -/
theorem allItems_iff {α : Type} (f : PacketRequest m n k b → α → Prop)
    (both : ∀ S S' x, f (bothItems S S') x ↔ f S x ∨ f S' x) (base : PacketRequest m n k b) (x : α) :
    ∀ L : List (PacketRequest m n k b), f (allItems base L) x ↔ f base x ∨ ∃ S ∈ L, f S x
  | [] => by simp [allItems]
  | S :: rest => by
    rw [allItems, both, allItems_iff f both base x rest]
    constructor
    · rintro (h | h | ⟨S', hS', h⟩)
      · exact Or.inr ⟨S, List.mem_cons.mpr (Or.inl rfl), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨S', List.mem_cons.mpr (Or.inr hS'), h⟩
    · rintro (h | ⟨S', hS', h⟩)
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp hS' with rfl | hS'
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨S', hS', h⟩)

variable (base : PacketRequest m n k b) (L : List (PacketRequest m n k b))

theorem allItems_labels (x : Bool × PacketLabel m) :
    x ∈ (allItems base L).labels ↔ x ∈ base.labels ∨ ∃ S ∈ L, x ∈ S.labels :=
  allItems_iff (fun S x => x ∈ S.labels) (fun _ _ _ => Finset.mem_union) base x L

theorem allItems_derivatives (x : List (ComplexDerivativeSlot (n + k))) :
    x ∈ (allItems base L).derivatives ↔ x ∈ base.derivatives ∨ ∃ S ∈ L, x ∈ S.derivatives :=
  allItems_iff (fun S x => x ∈ S.derivatives) (fun _ _ _ => Finset.mem_union) base x L

open Classical in
theorem allItems_normalizations (x : NormalizationRequest m) :
    x ∈ (allItems base L).normalizations ↔ x ∈ base.normalizations ∨ ∃ S ∈ L, x ∈ S.normalizations :=
  allItems_iff (fun S x => x ∈ S.normalizations) (fun _ _ _ => Finset.mem_union) base x L

theorem allItems_domainUses (x : PacketDomainUse m) :
    x ∈ (allItems base L).domainUses ↔ x ∈ base.domainUses ∨ ∃ S ∈ L, x ∈ S.domainUses :=
  allItems_iff (fun S x => x ∈ S.domainUses) (fun _ _ _ => List.mem_append) base x L

theorem allItems_transitions (x : TransitionRequest m) :
    x ∈ (allItems base L).transitions ↔ x ∈ base.transitions ∨ ∃ S ∈ L, x ∈ S.transitions :=
  allItems_iff (fun S x => x ∈ S.transitions) (fun _ _ _ => List.mem_append) base x L

theorem allItems_named (x : Set (ComplexSpace n)) :
    x ∈ (allItems base L).ordinaryDomainRequirements ↔
      x ∈ base.ordinaryDomainRequirements ∨ ∃ S ∈ L, x ∈ S.ordinaryDomainRequirements :=
  allItems_iff (fun S x => x ∈ S.ordinaryDomainRequirements) (fun _ _ _ => List.mem_append) base x L

/-- More demands at the same numerical controls refine. -/
theorem withItems_refines_items (O : PacketRequest m n k b) {S J : PacketRequest m n k b}
    (labels : S.labels ⊆ J.labels) (derivatives : S.derivatives ⊆ J.derivatives)
    (uses : ∀ u ∈ S.domainUses, u ∈ J.domainUses) (transitions : ∀ t ∈ S.transitions, t ∈ J.transitions)
    (normalizations : S.normalizations ⊆ J.normalizations)
    (named : ∀ U ∈ S.ordinaryDomainRequirements, U ∈ J.ordinaryDomainRequirements) :
    (O.withItems S).Refines (O.withItems J) :=
  ⟨labels, subset_rfl, derivatives, uses, le_rfl, fun _ => le_rfl, transitions, normalizations, le_rfl, le_rfl,
    le_rfl, subset_rfl, subset_rfl, named⟩

variable {base L}

/-- Each request of the list refines the joined demands. -/
theorem refines_allItems (O : PacketRequest m n k b) {S : PacketRequest m n k b} (mem : S ∈ L) :
    (O.withItems S).Refines (O.withItems (allItems base L)) :=
  withItems_refines_items O (fun x h => (allItems_labels base L x).mpr (Or.inr ⟨S, mem, h⟩))
    (fun x h => (allItems_derivatives base L x).mpr (Or.inr ⟨S, mem, h⟩))
    (fun x h => (allItems_domainUses base L x).mpr (Or.inr ⟨S, mem, h⟩))
    (fun x h => (allItems_transitions base L x).mpr (Or.inr ⟨S, mem, h⟩))
    (fun x h => (allItems_normalizations base L x).mpr (Or.inr ⟨S, mem, h⟩))
    (fun x h => (allItems_named base L x).mpr (Or.inr ⟨S, mem, h⟩))

/-- A request which pays the joined demands pays each request of the list. -/
theorem pays_of_allItems {O X S : PacketRequest m n k b} (mem : S ∈ L)
    (pays : PaysFiniteRequest (O.withItems (allItems base L)) X) : PaysFiniteRequest (O.withItems S) X :=
  ⟨(refines_allItems O mem).trans pays.refines, pays.buffers, pays.safe, pays.collar⟩

/-- A later extension of a request to each request of a nonempty list at common controls extends it to their demands
joined with its own. -/
theorem later_allItems (Q O : PacketRequest m n k b) {S₀ : PacketRequest m n k b} (mem₀ : S₀ ∈ L)
    (later : ∀ S ∈ L, LaterRequestExtension (Q.withItems base) (O.withItems S)) :
    LaterRequestExtension (Q.withItems base) (O.withItems (allItems base L)) := by
  obtain ⟨⟨_, joins, _, _, side, eps, _, _, jet, taylor, back, smaller, larger, _⟩, angles, buffers, safe, collar,
    _, _⟩ := later S₀ mem₀
  refine ⟨⟨fun x h => (allItems_labels base L x).mpr (Or.inl h), joins,
    fun x h => (allItems_derivatives base L x).mpr (Or.inl h),
    fun x h => (allItems_domainUses base L x).mpr (Or.inl h), side, eps,
    fun x h => (allItems_transitions base L x).mpr (Or.inl h),
    fun x h => (allItems_normalizations base L x).mpr (Or.inl h), jet, taylor, back, smaller, larger,
    fun x h => (allItems_named base L x).mpr (Or.inl h)⟩, angles, buffers, safe, collar, ?_, ?_⟩
  · intro r hr fresh j hj l hl
    rcases (allItems_normalizations base L r).mp hr with old | ⟨S, mem, hS⟩
    · exact absurd old fresh
    · exact (later S mem).2.2.2.2.2.1 r hS fresh j hj l hl
  · intro t ht held
    rcases (allItems_transitions base L t).mp ht with old | ⟨S, mem, hS⟩
    · exact old
    · exact (later S mem).2.2.2.2.2.2 t hS held

/-- A room which fits each request of the list at a request with the base demands fits their joined demands. -/
theorem fits_allItems (K : PacketCore Tag F n b) (Q O : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (fits : ∀ S ∈ L, OrdinaryRoomFits K ((Q.withItems base).withRoom room) (O.withItems S)) :
    OrdinaryRoomFits K ((Q.withItems base).withRoom room) (O.withItems (allItems base L)) := by
  refine ⟨fun sign α h fresh => ?_, fun U hU fresh => ?_, fun U fresh => ?_⟩
  · unfold PacketRequest.NewLabel at fresh
    rcases fresh with ⟨hl, hnot⟩ | ⟨w, hw, hnot, hs, hα⟩ | ⟨t, ht, hnot, rest⟩
    · rcases (allItems_labels base L _).mp hl with old | ⟨S, mem, hS⟩
      · exact absurd old hnot
      · exact (fits S mem).1 sign α h (Or.inl ⟨hS, hnot⟩)
    · rcases (allItems_domainUses base L w).mp hw with old | ⟨S, mem, hS⟩
      · exact absurd old hnot
      · exact (fits S mem).1 sign α h (Or.inr (Or.inl ⟨w, hS, hnot, hs, hα⟩))
    · rcases (allItems_transitions base L t).mp ht with old | ⟨S, mem, hS⟩
      · exact absurd old hnot
      · exact (fits S mem).1 sign α h (Or.inr (Or.inr ⟨t, hS, hnot, rest⟩))
  · rcases (allItems_named base L U).mp hU with old | ⟨S, mem, hS⟩
    · exact absurd old fresh
    · exact (fits S mem).2.1 U hS fresh
  · unfold PacketRequest.NewItemDomain at fresh
    rcases fresh with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨w, hw, hnot, hU⟩
    · rcases (allItems_transitions base L t).mp ht with old | ⟨S, mem, hS⟩
      · exact absurd old hnot
      · exact (fits S mem).2.2 U (Or.inl ⟨t, hS, hnot, hU⟩)
    · rcases (allItems_labels base L x).mp hx with old | ⟨S, mem, hS⟩
      · exact absurd old hnot
      · exact (fits S mem).2.2 U (Or.inr (Or.inl ⟨x, hS, hnot, hU⟩))
    · rcases (allItems_domainUses base L w).mp hw with old | ⟨S, mem, hS⟩
      · exact absurd old hnot
      · exact (fits S mem).2.2 U (Or.inr (Or.inr ⟨w, hS, hnot, hU⟩))

/-! ### Lists of members -/

open Classical in
/-- The demands, in a request, of the members of a part which an index map sends to one member. -/
def fibreItems (index : Fin u → Fin v) (P : Set (Fin u)) (R : ListRequest m n k u b) (l : Fin v) :
    List (PacketRequest m n k b) :=
  ((Finset.univ.filter fun e => e ∈ P ∧ index e = l).toList).map R.items

theorem mem_fibreItems {index : Fin u → Fin v} {P : Set (Fin u)} {R : ListRequest m n k u b} {l : Fin v}
    {S : PacketRequest m n k b} : S ∈ fibreItems index P R l ↔ ∃ e ∈ P, index e = l ∧ R.items e = S := by
  unfold fibreItems
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨he, hl⟩, rfl⟩
    exact ⟨e, he, hl, rfl⟩
  · rintro ⟨e, he, hl, rfl⟩
    exact ⟨e, ⟨he, hl⟩, rfl⟩

/-- The request of the old list for a request of a list of its members: on each old member the demands of its working
request together with those of its copies in the part. -/
def pullItems (W : ListRequest m n k v b) (index : Fin u → Fin v) (P : Set (Fin u)) (R : ListRequest m n k u b) :
    ListRequest m n k v b :=
  ⟨R.controls, fun l => allItems (W.items l) (fibreItems index P R l)⟩

open Classical in
/-- The answered requests of a list answer every list of its members, also with repetitions.
Source: `03-separation.tex:91–112,1211–1254`; `04-calculus.tex:223–241,407–432`. -/
def ListAnswers.comap {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V L G) (index : Fin u → Fin v) :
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
    have member (e : Fin u) (he : e ∈ P) : R.items e ∈ fibreItems index P R (index e) :=
      mem_fibreItems.mpr ⟨e, he, rfl, rfl⟩
    have pulled : ∀ l ∈ index '' P, LaterRequestExtension ((S.working a).member l)
        ((pullItems (S.working a) index P R).member l) := by
      rintro _ ⟨e, he, rfl⟩
      refine later_allItems (S.working a).controls R.controls (member e he) ?_
      intro T hT
      obtain ⟨e', he', same, rfl⟩ := mem_fibreItems.mp hT
      rw [← same]
      exact extension e' he'
    obtain ⟨a', on', paid, joins, room⟩ :=
      S.later a (index '' P) (pullItems (S.working a) index P R) (some.image _) on pulled
    refine ⟨a', on', fun e he => ⟨pays_of_allItems (member e he) (paid (index e) (mem_image_of_mem index he)).1,
      (paid (index e) (mem_image_of_mem index he)).2⟩, joins, fun fit => ?_⟩
    obtain ⟨kept, fitted⟩ := room (by
      rintro _ ⟨e, he, rfl⟩
      refine fits_allItems (L (index e)).core (S.working a).controls R.controls R.controls.ordinary ?_
      intro T hT
      obtain ⟨e', he', same, rfl⟩ := mem_fibreItems.mp hT
      rw [← same]
      exact fit e' he')
    exact ⟨kept, fun e he => fitted (index e) (mem_image_of_mem index he)⟩
  later_bounded a P some on joinless R₀ T := by
    obtain ⟨bound, serve⟩ := S.later_bounded a (index '' P) (some.image _) on joinless
      (pullItems (S.working a) index P R₀) T
    refine ⟨bound, fun R joinsR same jet taylor extension => ?_⟩
    have member (e : Fin u) (he : e ∈ P) : R.items e ∈ fibreItems index P R (index e) :=
      mem_fibreItems.mpr ⟨e, he, rfl, rfl⟩
    have pulled : ∀ l ∈ index '' P, LaterRequestExtension ((S.working a).member l)
        ((pullItems (S.working a) index P R).member l) := by
      rintro _ ⟨e, he, rfl⟩
      refine later_allItems (S.working a).controls R.controls (member e he) ?_
      intro T hT
      obtain ⟨e', he', same, rfl⟩ := mem_fibreItems.mp hT
      rw [← same]
      exact extension e' he'
    have sameItems : ∀ l ∈ index '' P,
        (pullItems (S.working a) index P R).items l = (pullItems (S.working a) index P R₀).items l := by
      rintro _ ⟨e, he, rfl⟩
      show allItems _ (fibreItems index P R (index e)) = allItems _ (fibreItems index P R₀ (index e))
      congr 1
      unfold fibreItems
      refine List.map_congr_left fun e' he' => same e' ?_
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp he')).2.1
    obtain ⟨a', on', paid, joins, room, jetA, taylorA⟩ :=
      serve (pullItems (S.working a) index P R) joinsR sameItems jet taylor pulled
    refine ⟨a', on', fun e he => ⟨pays_of_allItems (member e he) (paid (index e) (mem_image_of_mem index he)).1,
      (paid (index e) (mem_image_of_mem index he)).2⟩, joins, fun fit => ?_, jetA, taylorA⟩
    obtain ⟨kept, fitted⟩ := room (by
      rintro _ ⟨e, he, rfl⟩
      refine fits_allItems (L (index e)).core (S.working a).controls R.controls R.controls.ordinary ?_
      intro T hT
      obtain ⟨e', he', same, rfl⟩ := mem_fibreItems.mp hT
      rw [← same]
      exact fit e' he')
    exact ⟨kept, fun e he => fitted (index e) (mem_image_of_mem index he)⟩
  good := S.good
  reply a w part on ι A angular carried seed marks δ hδ := by
    have on' : S.On a (range fun e => index (part e)) := by
      rw [show (fun e => index (part e)) = index ∘ part from rfl, range_comp]
      exact on
    exact S.reply a (fun e => index (part e)) on' ι A angular carried seed marks δ hδ

/-- The law of a finite list passes to every list of its members, also with repetitions. -/
theorem FiniteListLaw.comap {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ} {L : Fin v → FrameAtom C}
    (law : FiniteListLaw V near order L) (index : Fin u → Fin v) :
    FiniteListLaw V near order fun e => L (index e) := by
  obtain ⟨G, shape, ⟨S⟩⟩ := law.answered
  exact ⟨law.service, law.background_marks, fun e => law.marks (index e), ⟨law.reads.1, fun e => law.reads.2 (index e)⟩,
    fun e => law.coherent (index e),
    ⟨fun e => G (index e), fun e => shape (index e), ⟨S.comap index⟩⟩, fun e => law.inside (index e),
    fun e => law.zero_pruned (index e)⟩

/-- The law of a finite list passes to the list with a copy of a member appended.
Source: `04-calculus.tex:223–241,407–432`. -/
theorem FiniteListLaw.snoc_member {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
    {L : Fin v → FrameAtom C} (law : FiniteListLaw V near order L) (i : Fin v) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom C) L (L i)) := by
  have same : (Fin.snoc (α := fun _ => FrameAtom C) L (L i) : Fin (v + 1) → FrameAtom C) =
      fun e => L (Fin.snoc (α := fun _ => Fin v) (fun j => j) i e) := by
    funext e
    induction e using Fin.lastCases with
    | last => rw [Fin.snoc_last (α := fun _ => FrameAtom C), Fin.snoc_last (α := fun _ => Fin v)]
    | cast e =>
      rw [Fin.snoc_castSucc (α := fun _ => FrameAtom C), Fin.snoc_castSucc (α := fun _ => Fin v)]
  rw [same]
  exact law.comap _

#print axioms allItems_iff
#print axioms later_allItems
#print axioms fits_allItems
#print axioms ListAnswers.comap
#print axioms FiniteListLaw.comap
#print axioms FiniteListLaw.snoc_member

end Hilbert16.CleanRoom.JointGrowth
