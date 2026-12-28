import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PrunedMembers
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawLaterDomainSlack
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
/-! # The finite demands of one member of a list

A finite request consists of numerical controls with an ordinary room, and of finite demands. The members of a list have
common controls and their own demands. A later request keeps the controls and the demands of a member at the selected
joins. An ordinary room fits new demands independently of the controls. Demands are closed when they contain the uses of
the children of their transitions.
Source: `03-separation.tex:91–112,132–147,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

open private laterDomains laterDomains_finite from Hilbert16.CleanRoom.Tools.JointLawLaterDomainSlack
open private sourceGeneratedUses sourcePlanLabels mem_sourcePlanUses mem_sourcePlanLabels from
  Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans

variable {Tag : Type} {m n k w : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
  {O O' R S U V W : PacketRequest m n k b}

/-! ### Controls and demands -/

/-- The finite demands of the first request are among those of the second one. -/
structure DemandsIn (R S : PacketRequest m n k b) : Prop where
  labels : R.labels ⊆ S.labels
  words : R.derivatives ⊆ S.derivatives
  uses : ∀ u ∈ R.domainUses, u ∈ S.domainUses
  transitions : ∀ t ∈ R.transitions, t ∈ S.transitions
  normalizations : R.normalizations ⊆ S.normalizations
  named : ∀ A ∈ R.ordinaryDomainRequirements, A ∈ S.ordinaryDomainRequirements

theorem DemandsIn.refl (R : PacketRequest m n k b) : DemandsIn R R :=
  ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩

theorem DemandsIn.trans (first : DemandsIn R S) (second : DemandsIn S U) : DemandsIn R U :=
  ⟨first.labels.trans second.labels, first.words.trans second.words, fun u h => second.uses u (first.uses u h),
    fun t h => second.transitions t (first.transitions t h), first.normalizations.trans second.normalizations,
    fun A h => second.named A (first.named A h)⟩

/-- The numerical controls, the joins and the ordinary room of the first request are kept by the second one. -/
structure ControlsIn (R S : PacketRequest m n k b) : Prop where
  joins : R.retainedJoins ⊆ S.retainedJoins
  side : R.minimumSideWeight ≤ S.minimumSideWeight
  angle : ∀ j, S.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j
  jet : R.jetOrder ≤ S.jetOrder
  taylor : R.taylorOrder ≤ S.taylorOrder
  backstep : R.backstep ≤ S.backstep
  smaller : S.ordinary.smaller ⊆ R.ordinary.smaller
  larger : S.ordinary.larger ⊆ R.ordinary.larger

theorem ControlsIn.trans (first : ControlsIn R S) (second : ControlsIn S U) : ControlsIn R U :=
  ⟨first.joins.trans second.joins, first.side.trans second.side, fun j => (second.angle j).trans (first.angle j),
    first.jet.trans second.jet, first.taylor.trans second.taylor, first.backstep.trans second.backstep,
    second.smaller.trans first.smaller, second.larger.trans first.larger⟩

theorem refines_iff : R.Refines S ↔ ControlsIn R S ∧ DemandsIn R S := by
  constructor
  · rintro ⟨labels, joins, words, uses, side, angle, transitions, normalizations, jet, taylor, backstep, smaller,
      larger, named⟩
    exact ⟨⟨joins, side, angle, jet, taylor, backstep, smaller, larger⟩,
      ⟨labels, words, uses, transitions, normalizations, named⟩⟩
  · rintro ⟨c, d⟩
    exact ⟨d.labels, c.joins, d.words, d.uses, c.side, c.angle, d.transitions, d.normalizations, c.jet, c.taylor,
      c.backstep, c.smaller, c.larger, d.named⟩

/-- The demands do not enter the controls. -/
theorem controls_withItems : ControlsIn (O.withItems R) (O'.withItems S) ↔ ControlsIn O O' :=
  ⟨fun h => ⟨h.joins, h.side, h.angle, h.jet, h.taylor, h.backstep, h.smaller, h.larger⟩,
    fun h => ⟨h.joins, h.side, h.angle, h.jet, h.taylor, h.backstep, h.smaller, h.larger⟩⟩

/-- A request on a smaller ordinary room contains the same demands. -/
theorem refines_withRoom {room : OrdinaryRoom n b} (h : R.Refines S) (smaller : room.smaller ⊆ S.ordinary.smaller)
    (larger : room.larger ⊆ S.ordinary.larger) : R.Refines (S.withRoom room) := by
  obtain ⟨c, d⟩ := refines_iff.mp h
  exact refines_iff.mpr ⟨⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, smaller.trans c.smaller,
    larger.trans c.larger⟩, ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩⟩

/-- The controls do not enter the demands. -/
theorem demands_withItems : DemandsIn (O.withItems R) (O'.withItems S) ↔ DemandsIn R S :=
  ⟨fun h => ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩,
    fun h => ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩⟩

theorem DemandsIn.refines (h : DemandsIn R S) : (O.withItems R).Refines (O.withItems S) :=
  ⟨h.labels, subset_rfl, h.words, h.uses, le_rfl, fun _ => le_rfl, h.transitions, h.normalizations, le_rfl, le_rfl,
    le_rfl, subset_rfl, subset_rfl, h.named⟩

/-- The controls of a payment. -/
structure PaysControls (U V : PacketRequest m n k b) : Prop where
  controls : ControlsIn U V
  buffers : ∀ p ∈ U.angularBufferPowers, p ∈ V.angularBufferPowers
  safe : V.safeIntervalLength ≤ U.safeIntervalLength
  collar : U.collarWindowConstant ≤ V.collarWindowConstant

theorem pays_iff : PaysFiniteRequest U V ↔ PaysControls U V ∧ DemandsIn U V :=
  ⟨fun h => ⟨⟨(refines_iff.mp h.refines).1, h.buffers, h.safe, h.collar⟩, (refines_iff.mp h.refines).2⟩,
    fun h => ⟨refines_iff.mpr ⟨h.1.controls, h.2⟩, h.1.buffers, h.1.safe, h.1.collar⟩⟩

theorem PaysControls.withItems (h : PaysControls O O') : PaysControls (O.withItems R) (O'.withItems S) :=
  ⟨controls_withItems.mpr h.controls, h.buffers, h.safe, h.collar⟩

theorem PaysControls.of_withItems (h : PaysControls (O.withItems R) (O'.withItems S)) : PaysControls O O' :=
  ⟨controls_withItems.mp h.controls, h.buffers, h.safe, h.collar⟩

theorem PaysControls.trans (first : PaysControls R S) (second : PaysControls S U) : PaysControls R U :=
  ⟨first.controls.trans second.controls, fun p h => second.buffers p (first.buffers p h), second.safe.trans first.safe,
    first.collar.trans second.collar⟩

/-- The controls of a later request keep the ceilings of the selected joins. -/
structure LaterControls (U V : PacketRequest m n k b) : Prop extends PaysControls U V where
  ceilings : ∀ j ∈ U.retainedJoins, U.maximumJoinEpsilon j ≤ V.maximumJoinEpsilon j

/-- The later demands of a member at the selected joins: new normalizations read later rates only, and no transition is
added at a selected join. Source: `03-separation.tex:106–112,1107–1115`; `04-calculus.tex:34–42,504–534`. -/
structure LaterDemands (joins : Finset (Fin m)) (R S : PacketRequest m n k b) : Prop extends DemandsIn R S where
  new_normalizations : ∀ r ∈ S.normalizations, r ∉ R.normalizations → ∀ j ∈ joins, ∀ l, l ≤ j → r.exponent l = 0
  joined : ∀ t ∈ S.transitions, t.band ∈ joins → t ∈ R.transitions

theorem later_iff : LaterRequestExtension U V ↔ LaterControls U V ∧ LaterDemands U.retainedJoins U V := by
  constructor
  · rintro ⟨refines, ceilings, buffers, safe, collar, normalizations, joined⟩
    exact ⟨⟨⟨(refines_iff.mp refines).1, buffers, safe, collar⟩, ceilings⟩,
      ⟨(refines_iff.mp refines).2, normalizations, joined⟩⟩
  · rintro ⟨c, d⟩
    exact ⟨refines_iff.mpr ⟨c.controls, d.toDemandsIn⟩, c.ceilings, c.buffers, c.safe, c.collar, d.new_normalizations,
      d.joined⟩

/-- A later request of one member, from the common controls and from its own demands. -/
theorem later_withItems :
    LaterRequestExtension (O.withItems R) (O'.withItems S) ↔ LaterControls O O' ∧ LaterDemands O.retainedJoins R S := by
  rw [later_iff]
  constructor
  · rintro ⟨c, d⟩
    exact ⟨⟨c.toPaysControls.of_withItems, c.ceilings⟩, ⟨demands_withItems.mp d.toDemandsIn, d.new_normalizations, d.joined⟩⟩
  · rintro ⟨c, d⟩
    exact ⟨⟨c.toPaysControls.withItems, c.ceilings⟩, ⟨demands_withItems.mpr d.toDemandsIn, d.new_normalizations, d.joined⟩⟩

open Classical in
/-- The demands of both requests. -/
def joinDemands (R X : PacketRequest m n k b) : PacketRequest m n k b :=
  { X with
    labels := X.labels ∪ R.labels
    domainUses := X.domainUses ++ R.domainUses
    derivatives := X.derivatives ∪ R.derivatives
    derivatives_sublist := X.derivatives_sublist.union R.derivatives_sublist
    transitions := X.transitions ++ R.transitions
    normalizations := X.normalizations ∪ R.normalizations
    ordinaryDomainRequirements := X.ordinaryDomainRequirements ++ R.ordinaryDomainRequirements }

theorem demands_join_right (R X : PacketRequest m n k b) : DemandsIn X (joinDemands R X) :=
  ⟨Finset.subset_union_left, Finset.subset_union_left, fun _ h => List.mem_append_left _ h,
    fun _ h => List.mem_append_left _ h, Finset.subset_union_left, fun _ h => List.mem_append_left _ h⟩

theorem demands_join_left (R X : PacketRequest m n k b) : DemandsIn R (joinDemands R X) :=
  ⟨Finset.subset_union_right, Finset.subset_union_right, fun _ h => List.mem_append_right _ h,
    fun _ h => List.mem_append_right _ h, Finset.subset_union_right, fun _ h => List.mem_append_right _ h⟩

/-- New demands of two origins. -/
theorem LaterDemands.join {joins : Finset (Fin m)} {X : PacketRequest m n k b} (first : LaterDemands joins R X)
    (normalizations : ∀ r ∈ S.normalizations, r ∉ R.normalizations → ∀ j ∈ joins, ∀ l, l ≤ j → r.exponent l = 0)
    (joined : ∀ t ∈ S.transitions, t.band ∈ joins → t ∈ R.transitions) : LaterDemands joins R (joinDemands S X) :=
  { first.toDemandsIn.trans (demands_join_right S X) with
    new_normalizations := fun r h fresh => (Finset.mem_union.mp h).elim (fun h => first.new_normalizations r h fresh)
      fun h => normalizations r h fresh
    joined := fun t h held => (List.mem_append.mp h).elim (fun h => first.joined t h held) fun h => joined t h held }

/-! ### Ordinary rooms and new demands -/

theorem newLabel_anti (sub : DemandsIn O O') {sign : Bool} {α : PacketLabel m}
    (new : PacketRequest.NewLabel K O' R sign α) : PacketRequest.NewLabel K O R sign α := by
  rcases new with ⟨h, fresh⟩ | ⟨u, h, fresh, rest⟩ | ⟨t, h, fresh, rest⟩
  · exact Or.inl ⟨h, fun old => fresh (sub.labels old)⟩
  · exact Or.inr (Or.inl ⟨u, h, fun old => fresh (sub.uses u old), rest⟩)
  · exact Or.inr (Or.inr ⟨t, h, fun old => fresh (sub.transitions t old), rest⟩)

theorem newItem_anti (sub : DemandsIn O O') {A : Set (ComplexSpace n)}
    (new : PacketRequest.NewItemDomain K O' R A) : PacketRequest.NewItemDomain K O R A := by
  rcases new with ⟨t, h, fresh, rest⟩ | ⟨x, h, fresh, rest⟩ | ⟨u, h, fresh, rest⟩
  · exact Or.inl ⟨t, h, fun old => fresh (sub.transitions t old), rest⟩
  · exact Or.inr (Or.inl ⟨x, h, fun old => fresh (sub.labels old), rest⟩)
  · exact Or.inr (Or.inr ⟨u, h, fun old => fresh (sub.uses u old), rest⟩)

/-- A room which fits new demands over some old ones fits them over more old ones, also when it is smaller.
Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–77`. -/
theorem fits_base (fit : OrdinaryRoomFits K O R) (sub : DemandsIn O O')
    (room : closure O'.ordinary.larger ⊆ closure O.ordinary.larger) : OrdinaryRoomFits K O' R :=
  ⟨fun sign α last new => room.trans (fit.1 sign α last (newLabel_anti sub new)),
    fun A h fresh => room.trans (fit.2.1 A h fun old => fresh (sub.named A old)),
    fun A new => room.trans (fit.2.2 A (newItem_anti sub new))⟩

/-- A room which fits new demands fits a part of them. -/
theorem fits_demands (fit : OrdinaryRoomFits K O S) (sub : DemandsIn R S) : OrdinaryRoomFits K O R := by
  refine ⟨fun sign α last new => fit.1 sign α last ?_, fun A h => fit.2.1 A (sub.named A h),
    fun A new => fit.2.2 A ?_⟩
  · rcases new with ⟨h, fresh⟩ | ⟨u, h, rest⟩ | ⟨t, h, rest⟩
    · exact Or.inl ⟨sub.labels h, fresh⟩
    · exact Or.inr (Or.inl ⟨u, sub.uses u h, rest⟩)
    · exact Or.inr (Or.inr ⟨t, sub.transitions t h, rest⟩)
  · rcases new with ⟨t, h, rest⟩ | ⟨x, h, rest⟩ | ⟨u, h, rest⟩
    · exact Or.inl ⟨t, sub.transitions t h, rest⟩
    · exact Or.inr (Or.inl ⟨x, sub.labels h, rest⟩)
    · exact Or.inr (Or.inr ⟨u, sub.uses u h, rest⟩)

/-- The room lies in the coefficient domains and in the item domains of all demands. The domains which the caller names
are not read. Source: `04-calculus.tex:46–57`. -/
abbrev FitsAll (K : PacketCore Tag F n b) (room : OrdinaryRoom n b) (R : PacketRequest m n k b) : Prop :=
  OrdinaryRoomFits K (PacketRequest.empty room) { R with ordinaryDomainRequirements := [] }

theorem FitsAll.demands {room room' : OrdinaryRoom n b} (fit : FitsAll K room S)
    (larger : closure room'.larger ⊆ closure room.larger) (labels : R.labels ⊆ S.labels)
    (uses : ∀ u ∈ R.domainUses, u ∈ S.domainUses) (transitions : ∀ t ∈ R.transitions, t ∈ S.transitions) :
    FitsAll K room' R := by
  refine ⟨fun sign α last new => larger.trans (fit.1 sign α last ?_), fun A h => (List.not_mem_nil h).elim,
    fun A new => larger.trans (fit.2.2 A ?_)⟩
  · rcases new with ⟨h, fresh⟩ | ⟨u, h, rest⟩ | ⟨t, h, rest⟩
    · exact Or.inl ⟨labels h, fresh⟩
    · exact Or.inr (Or.inl ⟨u, uses u h, rest⟩)
    · exact Or.inr (Or.inr ⟨t, transitions t h, rest⟩)
  · rcases new with ⟨t, h, rest⟩ | ⟨x, h, rest⟩ | ⟨u, h, rest⟩
    · exact Or.inl ⟨t, transitions t h, rest⟩
    · exact Or.inr (Or.inl ⟨x, labels h, rest⟩)
    · exact Or.inr (Or.inr ⟨u, uses u h, rest⟩)

/-- A room fits all demands when it fits the old ones and the new ones. -/
theorem FitsAll.union {room : OrdinaryRoom n b} (old : FitsAll K room O)
    (new : OrdinaryRoomFits K (O.withRoom room) R) : FitsAll K room R := by
  refine ⟨fun sign α last h => ?_, fun A h => (List.not_mem_nil h).elim, fun A h => ?_⟩
  · rcases h with ⟨h, _⟩ | ⟨u, h, _, rest⟩ | ⟨t, h, _, rest⟩
    · by_cases before : (sign, α) ∈ O.labels
      · exact old.1 sign α last (Or.inl ⟨before, Finset.notMem_empty _⟩)
      · exact new.1 sign α last (Or.inl ⟨h, before⟩)
    · by_cases before : u ∈ O.domainUses
      · exact old.1 sign α last (Or.inr (Or.inl ⟨u, before, List.not_mem_nil, rest⟩))
      · exact new.1 sign α last (Or.inr (Or.inl ⟨u, h, before, rest⟩))
    · by_cases before : t ∈ O.transitions
      · exact old.1 sign α last (Or.inr (Or.inr ⟨t, before, List.not_mem_nil, rest⟩))
      · exact new.1 sign α last (Or.inr (Or.inr ⟨t, h, before, rest⟩))
  · rcases h with ⟨t, h, _, rest⟩ | ⟨x, h, _, rest⟩ | ⟨u, h, _, rest⟩
    · by_cases before : t ∈ O.transitions
      · exact old.2.2 A (Or.inl ⟨t, before, List.not_mem_nil, rest⟩)
      · exact new.2.2 A (Or.inl ⟨t, h, before, rest⟩)
    · by_cases before : x ∈ O.labels
      · exact old.2.2 A (Or.inr (Or.inl ⟨x, before, Finset.notMem_empty _, rest⟩))
      · exact new.2.2 A (Or.inr (Or.inl ⟨x, h, before, rest⟩))
    · by_cases before : u ∈ O.domainUses
      · exact old.2.2 A (Or.inr (Or.inr ⟨u, before, List.not_mem_nil, rest⟩))
      · exact new.2.2 A (Or.inr (Or.inr ⟨u, h, before, rest⟩))

/-- A room which fits all demands fits them over the old ones, except for the domains which the caller names. -/
theorem FitsAll.over {room : OrdinaryRoom n b} (fit : FitsAll K room R)
    (named : ∀ A ∈ R.ordinaryDomainRequirements, A ∉ O.ordinaryDomainRequirements → closure room.larger ⊆ A) :
    OrdinaryRoomFits K (O.withRoom room) R := by
  refine ⟨fun sign α last new => fit.1 sign α last ?_, named, fun A new => fit.2.2 A ?_⟩
  · rcases new with ⟨h, _⟩ | ⟨u, h, _, rest⟩ | ⟨t, h, _, rest⟩
    · exact Or.inl ⟨h, Finset.notMem_empty _⟩
    · exact Or.inr (Or.inl ⟨u, h, List.not_mem_nil, rest⟩)
    · exact Or.inr (Or.inr ⟨t, h, List.not_mem_nil, rest⟩)
  · rcases new with ⟨t, h, _, rest⟩ | ⟨x, h, _, rest⟩ | ⟨u, h, _, rest⟩
    · exact Or.inl ⟨t, h, List.not_mem_nil, rest⟩
    · exact Or.inr (Or.inl ⟨x, h, Finset.notMem_empty _, rest⟩)
    · exact Or.inr (Or.inr ⟨u, h, List.not_mem_nil, rest⟩)

/-- Every ordinary room contains one which fits given demands.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–57`. -/
theorem exists_fittingRoom (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b) :
    ∃ small : OrdinaryRoom n b, small.smaller ⊆ room.smaller ∧ small.larger ⊆ room.larger ∧ FitsAll K small R := by
  let Q : PacketRequest m n k b := { R with ordinaryDomainRequirements := [] }
  let D := laterDomains K (PacketRequest.empty room) Q
  have opened : IsOpen (⋂₀ D) := (laterDomains_finite K (PacketRequest.empty room) Q).isOpen_sInter (by
    intro A new
    rcases new with ⟨sign, α, last, _, rfl⟩ | ⟨listed, _⟩ | new
    · exact (K.coefficient sign (α.terminalExponent last)).domain_open
    · exact (List.not_mem_nil listed).elim
    · rcases new with ⟨t, _, _, present⟩ | ⟨x, _, _, present⟩ | ⟨u, _, _, present⟩
      · exact K.transitionDomains_open t A present
      · exact K.labelDomains_open x A present
      · exact K.useDomains_open u A present)
  have germ : (fun j => (b j : ℂ)) ∈ ⋂₀ D := by
    refine mem_sInter.mpr fun A new => ?_
    rcases new with ⟨sign, α, last, _, rfl⟩ | ⟨listed, _⟩ | new
    · exact (K.coefficient sign (α.terminalExponent last)).contains_germ
    · exact (List.not_mem_nil listed).elim
    · rcases new with ⟨t, _, _, present⟩ | ⟨x, _, _, present⟩ | ⟨u, _, _, present⟩
      · exact mem_of_mem_nhds (K.transitionDomains_nhds t A present)
      · exact mem_of_mem_nhds (K.labelDomains_nhds x A present)
      · exact mem_of_mem_nhds (K.useDomains_nhds u A present)
  obtain ⟨middle, first, inside, _⟩ := room.bounded_refinement_within (⋂₀ D) opened germ
  obtain ⟨small, second, _, _⟩ := middle.bounded_refinement_within (⋂₀ D) opened germ
  have closed : closure small.larger ⊆ ⋂₀ D := (closure_mono second).trans (middle.closure_inside.trans inside)
  have wide (r : OrdinaryRoom n b) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  refine ⟨small, (wide small).trans (second.trans ((wide middle).trans first)),
    second.trans ((wide middle).trans (first.trans (wide room))), fun sign α last new => ?_, fun A h _ => ?_, fun A new => ?_⟩
  · exact fun z hz => mem_sInter.mp (closed hz) _ (Or.inl ⟨sign, α, last, new, rfl⟩)
  · exact (List.not_mem_nil h).elim
  · exact fun z hz => mem_sInter.mp (closed hz) A (Or.inr (Or.inr new))

/-! ### Closed demands and their truncations -/

/-- The demands contain the uses which the source plan of a scalar generates from them: the children of each transition
in the tree of the scalar and in the background trees, and the parents.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158`. -/
structure ClosedDemands (K : PacketCore Tag F n b) (R : PacketRequest m n k b) : Prop where
  uses : ∀ u ∈ (fittedSourcePlan K R 1 one_pos).working.domainUses, u ∈ R.domainUses
  labels : (fittedSourcePlan K R 1 one_pos).working.labels ⊆ R.labels

/-- The plan of closed demands adds nothing to them. -/
theorem ClosedDemands.demands (h : ClosedDemands K R) : DemandsIn (fittedSourcePlan K R 1 one_pos).working R :=
  ⟨h.labels, subset_rfl, h.uses, fun _ h => h, subset_rfl, fun _ h => h⟩

/-- Demands are closed when they contain the fixed zeros of the scalar, the children of their transitions and the band
uses of their labels, and announce the zero prefixes and the parents of their transitions.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158`. -/
theorem closedDemands_of_generated (uses : ∀ u ∈ sourceGeneratedUses K R, u ∈ R.domainUses)
    (zeros : fixedZeroLabels m ⊆ R.labels)
    (parents : ∀ t ∈ R.transitions, (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈ R.labels) :
    ClosedDemands K R where
  uses u hu := ((mem_sourcePlanUses K R u).mp hu).elim id (uses u)
  labels x hx := by
    rcases mem_sourcePlanLabels.mp hx with (old | ⟨u, zero, rfl⟩) | ⟨t, ht, rfl⟩
    · exact old
    · exact zeros (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, zero, rfl⟩))
    · exact parents t ht

/-- The plan of a request has closed demands. -/
theorem closedDemands_plan (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b) :
    ClosedDemands K ((fittedSourcePlan K R 1 one_pos).working.withRoom room) := by
  obtain ⟨labels, uses⟩ := buildInitialSourcePlan_items_idempotent K R
  exact ⟨fun u h => (congrArg (u ∈ ·) uses).mp h, labels.subset⟩

open Classical in
/-- One request whose demands are closed for finitely many scalars.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158`. -/
def closeDemands (L : Fin w → PacketCore Tag F n b) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := sourcePlanLabels R
    domainUses := R.domainUses ++
      (List.finRange w).flatMap fun e => sourceGeneratedUses (L e) { R with labels := sourcePlanLabels R } }

theorem demands_closeDemands (L : Fin w → PacketCore Tag F n b) (R : PacketRequest m n k b) :
    DemandsIn R (closeDemands L R) :=
  ⟨fun _ h => mem_sourcePlanLabels.mpr (Or.inl (Or.inl h)), subset_rfl, fun _ h => List.mem_append_left _ h,
    fun _ h => h, subset_rfl, fun _ h => h⟩

/-- The closed demands do not depend on the numerical controls and the derivative words.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/
theorem closeDemands_items (L : Fin w → PacketCore Tag F n b) {R R' : PacketRequest m n k b} (h : R.SameItems R') :
    (closeDemands L R).SameItems (closeDemands L R') := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, room, named⟩ := h
  dsimp only at labels joins uses transitions normalizations room named
  subst labels joins uses transitions normalizations room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closeDemands_before (L : Fin w → PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') : (closeDemands L R).SameBeforeCeiling (closeDemands L R') := by
    cases R
    cases R'
    obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
    dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closeDemands_closed (L : Fin w → PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (e : Fin w) : ClosedDemands (L e) ((closeDemands L R).withRoom room) :=
  closedDemands_of_generated
    (fun u h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, h⟩))
    (fun x h => by
      obtain ⟨u, zero, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact mem_sourcePlanLabels.mpr (Or.inl (Or.inr ⟨u, zero, rfl⟩)))
    (fun t ht => mem_sourcePlanLabels.mpr (Or.inr ⟨t, ht, rfl⟩))

/-- The demands contain the uses of the children which given truncations retain at their transitions. -/
structure CutsClosed (c : WorkingCuts K W) (R : PacketRequest m n k b) : Prop where
  main : ∀ t (ht : t ∈ W.transitions), t ∈ R.transitions → ∀ a ∈ (c.truncation t ht).terms,
    ({ sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
       owner := t.band, region := .fringe } : PacketDomainUse m) ∈ R.domainUses
  background : ∀ l sign j t (ht : t ∈ W.transitions) matchAt, t ∈ R.transitions →
    ∀ a ∈ (c.backgroundTruncation l sign j t ht matchAt).terms,
    ({ sign := sign, label := PacketLabel.child j 0 a, backgroundNode := some l, owner := j,
       region := .fringe } : PacketDomainUse m) ∈ R.domainUses

/-- Closed demands contain the uses of every truncation. -/
theorem ClosedDemands.cutsClosed (closed : ClosedDemands K R) (c : WorkingCuts K W) : CutsClosed c R where
  main t ht used a ha := by
    refine closed.uses _ ((fittedSourcePlan K R 1 one_pos).child_use t used a ?_)
    exact ((sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mpr
      ⟨(((c.truncation t ht).exact_terms a).mp ha).1, c.truncation_terms t ht a ha⟩
  background l sign j t ht matchAt used a ha := by
    refine closed.uses _ ((fittedSourcePlan K R 1 one_pos).background_child_use l sign j t used matchAt a ?_)
    exact ((sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mpr
      ⟨(((c.backgroundTruncation l sign j t ht matchAt).exact_terms a).mp ha).1,
        c.backgroundTruncation_terms l sign j t ht matchAt a ha⟩

/-- Demands with all uses of the given request are closed for its truncations. -/
theorem cutsClosed_of_uses (c : WorkingCuts K W) (uses : ∀ u ∈ W.domainUses, u ∈ R.domainUses) : CutsClosed c R where
  main t ht _ a ha := uses _ (c.child_use t ht a ha)
  background l sign j t ht matchAt _ a ha := uses _ (c.background_child_use l sign j t ht matchAt a ha)

/-- Given truncations at a part of the transitions. -/
def CutsClosed.cuts {c : WorkingCuts K W} (closed : CutsClosed c R) (small : ∀ t ∈ R.transitions, t ∈ W.transitions) :
    WorkingCuts K (O.withItems R) where
  truncation t ht := c.truncation t (small t ht)
  truncation_terms t ht := c.truncation_terms t (small t ht)
  child_use t ht a ha := closed.main t (small t ht) ht a ha
  backgroundTruncation l sign j t ht matchAt := c.backgroundTruncation l sign j t (small t ht) matchAt
  backgroundTruncation_terms l sign j t ht matchAt := c.backgroundTruncation_terms l sign j t (small t ht) matchAt
  background_child_use l sign j t ht matchAt a ha := closed.background l sign j t (small t ht) matchAt ht a ha

/-- The canonical truncations of closed demands. -/
def ClosedDemands.cuts (closed : ClosedDemands K R) : WorkingCuts K (O.withItems R) where
  truncation t _ := sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget
  truncation_terms t _ a ha :=
    (((sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha).2
  child_use t ht a ha := closed.uses _ ((fittedSourcePlan K R 1 one_pos).child_use t ht a ha)
  backgroundTruncation l sign j t _ _ := sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget
  backgroundTruncation_terms l sign j t _ _ a ha :=
    (((sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mp ha).2
  background_child_use l sign j t ht matchAt a ha :=
    closed.uses _ ((fittedSourcePlan K R 1 one_pos).background_child_use l sign j t ht matchAt a ha)

#print axioms refines_iff
#print axioms later_withItems
#print axioms FitsAll.union
#print axioms exists_fittingRoom
#print axioms closedDemands_plan
#print axioms closeDemands_closed
#print axioms ClosedDemands.cutsClosed

end Hilbert16.CleanRoom.JointGrowth
