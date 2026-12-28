import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawTerminalMarks
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The law of a list with one more scalar

A rule computes a new scalar from finitely many members of a list. A finite request of the longer list is answered by
an answer of the old list. The operands receive the prepared demands of the new scalar besides their own. The other
members keep their demands. A later request adds the later prepared demands, at the same selected joins. If the ordinary
room of the later request fits the new demands of each member, then it fits the prepared demands and is kept.
Source: `03-separation.tex:91–112,132–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,95–158,223–241,245–354,356–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-! ### Demands which several members ask of one -/

section Gather

variable {α : Type} {K : PacketCore Tag F n b} {base O R S : PacketRequest m n k b}

/-- The demands of a request together with finitely many others. -/
def gatherDemands (base : PacketRequest m n k b) (need : α → PacketRequest m n k b) (l : List α) : PacketRequest m n k b :=
  l.foldr (fun e rest => joinDemands (need e) rest) base

/-- Joining the demands of a request reads only its items. -/
theorem joinDemands_congr {R R' : PacketRequest m n k b} (X : PacketRequest m n k b) (same : R.SameListItems R')
    (words : R'.derivatives = R.derivatives) : joinDemands R' X = joinDemands R X := by
  obtain ⟨labels, -, uses, transitions, normalizations, named⟩ := same
  cases R
  cases R'
  dsimp only at labels uses words transitions normalizations named
  subst labels uses words transitions normalizations named
  rfl

/-- Gathering demands reads only their items. -/
theorem gatherDemands_congr (base : PacketRequest m n k b) {need need' : α → PacketRequest m n k b} (l : List α)
    (same : ∀ e ∈ l, ∀ X, joinDemands (need e) X = joinDemands (need' e) X) :
    gatherDemands base need l = gatherDemands base need' l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change joinDemands (need e) (gatherDemands base need l) = joinDemands (need' e) (gatherDemands base need' l)
    rw [ih fun e' h => same e' (List.mem_cons_of_mem _ h)]
    exact same e List.mem_cons_self _

theorem gatherDemands_later {joins : Finset (Fin m)} (need : α → PacketRequest m n k b) (l : List α)
    (h : ∀ e ∈ l, (∀ r ∈ (need e).normalizations, r ∉ base.normalizations → ∀ j ∈ joins, ∀ i, i ≤ j → r.exponent i = 0) ∧
      ∀ t ∈ (need e).transitions, t.band ∈ joins → t ∈ base.transitions) :
    LaterDemands joins base (gatherDemands base need l) := by
  induction l with
  | nil => exact ⟨DemandsIn.refl base, fun r present fresh => (fresh present).elim, fun t present _ => present⟩
  | cons e l ih =>
    exact (ih fun e' he' => h e' (List.mem_cons_of_mem _ he')).join (h e List.mem_cons_self).1 (h e List.mem_cons_self).2

theorem gatherDemands_contains (need : α → PacketRequest m n k b) (l : List α) {e : α} (he : e ∈ l) :
    DemandsIn (need e) (gatherDemands base need l) := by
  induction l with
  | nil => exact (List.not_mem_nil he).elim
  | cons e' l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact demands_join_left _ _
    · exact (ih he).trans (demands_join_right _ _)

theorem fits_join (first : OrdinaryRoomFits K O R) (second : OrdinaryRoomFits K O S) :
    OrdinaryRoomFits K O (joinDemands S R) := by
  have labels {x : Bool × PacketLabel m} (h : x ∈ (joinDemands S R).labels) : x ∈ R.labels ∨ x ∈ S.labels :=
    Finset.mem_union.mp h
  have uses {u : PacketDomainUse m} (h : u ∈ (joinDemands S R).domainUses) : u ∈ R.domainUses ∨ u ∈ S.domainUses :=
    List.mem_append.mp h
  have transitions {t : TransitionRequest m} (h : t ∈ (joinDemands S R).transitions) :
      t ∈ R.transitions ∨ t ∈ S.transitions := List.mem_append.mp h
  refine ⟨fun sign α last new => ?_, fun A h fresh => ?_, fun A new => ?_⟩
  · rcases new with ⟨h, rest⟩ | ⟨u, h, rest⟩ | ⟨t, h, rest⟩
    · exact (labels h).elim (fun h => first.1 sign α last (Or.inl ⟨h, rest⟩)) fun h => second.1 sign α last (Or.inl ⟨h, rest⟩)
    · exact (uses h).elim (fun h => first.1 sign α last (Or.inr (Or.inl ⟨u, h, rest⟩)))
        fun h => second.1 sign α last (Or.inr (Or.inl ⟨u, h, rest⟩))
    · exact (transitions h).elim (fun h => first.1 sign α last (Or.inr (Or.inr ⟨t, h, rest⟩)))
        fun h => second.1 sign α last (Or.inr (Or.inr ⟨t, h, rest⟩))
  · exact (List.mem_append.mp (show A ∈ R.ordinaryDomainRequirements ++ S.ordinaryDomainRequirements from h)).elim
      (fun h => first.2.1 A h fresh) fun h => second.2.1 A h fresh
  · rcases new with ⟨t, h, rest⟩ | ⟨x, h, rest⟩ | ⟨u, h, rest⟩
    · exact (transitions h).elim (fun h => first.2.2 A (Or.inl ⟨t, h, rest⟩)) fun h => second.2.2 A (Or.inl ⟨t, h, rest⟩)
    · exact (labels h).elim (fun h => first.2.2 A (Or.inr (Or.inl ⟨x, h, rest⟩)))
        fun h => second.2.2 A (Or.inr (Or.inl ⟨x, h, rest⟩))
    · exact (uses h).elim (fun h => first.2.2 A (Or.inr (Or.inr ⟨u, h, rest⟩)))
        fun h => second.2.2 A (Or.inr (Or.inr ⟨u, h, rest⟩))

theorem gatherDemands_fits (need : α → PacketRequest m n k b) (l : List α) (old : DemandsIn base O)
    (h : ∀ e ∈ l, OrdinaryRoomFits K O (need e)) : OrdinaryRoomFits K O (gatherDemands base need l) := by
  induction l with
  | nil =>
    refine ⟨fun sign α last new => ?_, fun A present fresh => (fresh (old.named A present)).elim, fun A new => ?_⟩
    · rcases new with ⟨h, fresh⟩ | ⟨u, h, fresh, _⟩ | ⟨t, h, fresh, _⟩
      · exact (fresh (old.labels h)).elim
      · exact (fresh (old.uses u h)).elim
      · exact (fresh (old.transitions t h)).elim
    · rcases new with ⟨t, h, fresh, _⟩ | ⟨x, h, fresh, _⟩ | ⟨u, h, fresh, _⟩
      · exact (fresh (old.transitions t h)).elim
      · exact (fresh (old.labels h)).elim
      · exact (fresh (old.uses u h)).elim
  | cons e l ih => exact fits_join (ih fun e' he' => h e' (List.mem_cons_of_mem _ he')) (h e List.mem_cons_self)

end Gather

/-- The controls of a request with a larger side weight, larger orders and a larger backstep. -/
def raiseOrders (R : PacketRequest m n k b) (side : ℝ) (jet taylor : ℕ) (backstep : ℝ) : PacketRequest m n k b :=
  { R.raiseSideWeight side with
    jetOrder := max R.jetOrder jet
    taylorOrder := max R.taylorOrder taylor
    backstep := max R.backstep backstep
    backstep_positive := lt_max_of_lt_left R.backstep_positive }

/-- The controls of a request with its angles outside the selected joins at most a positive ceiling. -/
def capAngles (R : PacketRequest m n k b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) : PacketRequest m n k b :=
  { R with
    maximumJoinEpsilon := fun j =>
      if j ∈ R.retainedJoins then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (cap j)
    maximumJoinEpsilon_positive := fun j => by
      split_ifs
      · exact R.maximumJoinEpsilon_positive j
      · exact lt_min (R.maximumJoinEpsilon_positive j) (positive j) }

theorem capAngles_le (R : PacketRequest m n k b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) (j : Fin m) :
    (capAngles R cap positive).maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j := by
  change (if j ∈ R.retainedJoins then _ else _) ≤ _
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem capAngles_joined (R : PacketRequest m n k b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) {j : Fin m}
    (h : j ∈ R.retainedJoins) : (capAngles R cap positive).maximumJoinEpsilon j = R.maximumJoinEpsilon j := by
  change (if j ∈ R.retainedJoins then _ else _) = _
  rw [if_pos h]

theorem capAngles_free (R : PacketRequest m n k b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) {j : Fin m}
    (h : j ∉ R.retainedJoins) : (capAngles R cap positive).maximumJoinEpsilon j ≤ cap j := by
  change (if j ∈ R.retainedJoins then _ else _) ≤ _
  rw [if_neg h]
  exact min_le_right _ _

/-- The controls of a request with its angles outside a given set of joins at most a positive ceiling. -/
def capAnglesOff (R : PacketRequest m n k b) (keep : Finset (Fin m)) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    PacketRequest m n k b :=
  { R with
    maximumJoinEpsilon := fun j => if j ∈ keep then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (cap j)
    maximumJoinEpsilon_positive := fun j => by
      split_ifs
      · exact R.maximumJoinEpsilon_positive j
      · exact lt_min (R.maximumJoinEpsilon_positive j) (positive j) }

theorem capAnglesOff_le (R : PacketRequest m n k b) (keep : Finset (Fin m)) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) (j : Fin m) :
    (capAnglesOff R keep cap positive).maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j := by
  change (if j ∈ keep then _ else _) ≤ _
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem capAnglesOff_kept (R : PacketRequest m n k b) (keep : Finset (Fin m)) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) {j : Fin m} (h : j ∈ keep) :
    (capAnglesOff R keep cap positive).maximumJoinEpsilon j = R.maximumJoinEpsilon j := by
  change (if j ∈ keep then _ else _) = _
  rw [if_pos h]

theorem capAnglesOff_free (R : PacketRequest m n k b) (keep : Finset (Fin m)) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) {j : Fin m} (h : j ∉ keep) :
    (capAnglesOff R keep cap positive).maximumJoinEpsilon j ≤ cap j := by
  change (if j ∈ keep then _ else _) ≤ _
  rw [if_neg h]
  exact min_le_right _ _

theorem capAngles_before (R : PacketRequest m n k b) (side : ℝ) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    R.SameBeforeCeiling (capAngles (R.raiseSideWeight side) cap positive) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pays_capAngles (R : PacketRequest m n k b) (side : ℝ) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    PaysFiniteRequest R (capAngles (R.raiseSideWeight side) cap positive) :=
  pays_iff.mpr ⟨⟨⟨subset_rfl, le_max_left _ _, fun j => capAngles_le _ cap positive j, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl⟩, fun _ h => h, le_rfl, le_rfl⟩,
    ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩⟩

theorem demands_of_member {U c : PacketRequest m n k b} {x : Fin v} {W : ListRequest m n k v b}
    (h : DemandsIn U (c.withItems (W.items x))) : DemandsIn U (W.items x) :=
  ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩

theorem refines_member {U : PacketRequest m n k b} {x : Fin v} {W : ListRequest m n k v b} (c : ControlsIn U W.controls)
    (d : DemandsIn U (W.items x)) : U.Refines (W.member x) :=
  refines_iff.mpr ⟨⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, c.smaller, c.larger⟩,
    ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩⟩

namespace ListRule

variable {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (rule : ListRule V Y G Z g)

/-! ### Demands of the longer list -/

/-- The old members which are read for a set of members of the longer list. -/
def reads (place : Fin w → Option (Fin v)) (P : Set (Fin w)) : Set (Fin v) :=
  {x | ∃ e ∈ P, ∃ o, rule.member (place e) o = x}

/-- The demands which a later request of one member asks of an old member. -/
def asked (x : Fin v) : Option (Fin v) → PacketRequest m n k b → PacketRequest m n k b
  | some _, R => R
  | none, R => rule.need x (rule.next R)

/-- The members of a part of the longer list which read an old member. -/
def readersOf (place : Fin w → Option (Fin v)) (P : Set (Fin w)) (x : Fin v) : List (Fin w) :=
  (List.finRange w).filter fun e => @decide (e ∈ P ∧ ∃ o, rule.member (place e) o = x) (Classical.propDecidable _)

/-- The asked demands read only the items of the request and its selected joins. -/
theorem asked_join_congr (x : Fin v) (o : Option (Fin v)) {R R' : PacketRequest m n k b} (same : R.SameListItems R')
    (words : R'.derivatives = R.derivatives) (X : PacketRequest m n k b) :
    joinDemands (rule.asked x o R') X = joinDemands (rule.asked x o R) X := by
  cases o with
  | some _ => exact joinDemands_congr X same words
  | none =>
    have nextWords : (rule.next R').derivatives = (rule.next R).derivatives :=
      Finset.Subset.antisymm (rule.next_words words.subset) (rule.next_words words.symm.subset)
    obtain ⟨items, needWords⟩ := rule.need_listItems x (rule.next_listItems same) nextWords
    exact joinDemands_congr X items needWords

/-- The demands of a member in the later answer: the new scalar has its closed demand, and an old member has all uses of
its demands in the later answer of the old list, at its own transitions. -/
def answered (W : ListRequest m n k v b) : Option (Fin v) → PacketRequest m n k b → PacketRequest m n k b
  | some x, R => { W.items x with
      transitions := R.transitions
      normalizations := R.normalizations
      ordinaryDomainRequirements := R.ordinaryDomainRequirements }
  | none, R => rule.next R

variable {rule}

/-- The asked demands add nothing at the selected joins.
Source: `03-separation.tex:132–147,191–205,1107–1115`; `04-calculus.tex:245–285,291–313,494–537`. -/
theorem asked_later {R I B : PacketRequest m n k b} {x : Fin v} {joins : Finset (Fin m)} (later : LaterDemands joins I R) :
    ∀ q : Option (Fin v), DemandsIn I B → (q = none → DemandsIn (rule.need x I) B) →
      (∀ r ∈ (rule.asked x q R).normalizations, r ∉ B.normalizations → ∀ j ∈ joins, ∀ i, i ≤ j → r.exponent i = 0) ∧
      ∀ t ∈ (rule.asked x q R).transitions, t.band ∈ joins → t ∈ B.transitions
  | some _, own, _ => ⟨fun r h fresh => later.new_normalizations r h fun old => fresh (own.normalizations old),
      fun t h held => own.transitions t (later.joined t h held)⟩
  | none, own, source => by
    refine ⟨fun r h fresh => ?_, fun t ht held => ?_⟩
    · have h' : r ∈ R.normalizations := rule.next_normalizations R ▸ rule.need_normalizations x _ h
      exact later.new_normalizations r h' fun old => fresh (own.normalizations old)
    · obtain ⟨u, hu, band, keep⟩ := rule.need_transitions x (rule.next R) I t ht
      rw [rule.next_transitions] at hu
      exact (source rfl).transitions t (keep (later.joined u hu (band ▸ held)))

theorem mem_reads {place : Fin w → Option (Fin v)} {P : Set (Fin w)} {e : Fin w} (he : e ∈ P) {q : Option (Fin v)}
    (at_e : place e = q) (o : rule.Slot) : rule.member q o ∈ rule.reads place P := ⟨e, he, o, by rw [at_e]⟩

theorem reads_mono {place : Fin w → Option (Fin v)} {P P' : Set (Fin w)} (sub : P' ⊆ P) :
    rule.reads place P' ⊆ rule.reads place P := by
  rintro x ⟨e, he, rest⟩
  exact ⟨e, sub he, rest⟩

theorem reads_self {place : Fin w → Option (Fin v)} (e : Fin w) :
    {x | ∃ o, rule.member (place e) o = x} ⊆ rule.reads place {e} := by
  rintro x ⟨o, h⟩
  exact ⟨e, rfl, o, h⟩

theorem reads_index {place : Fin w → Option (Fin v)} {u : ℕ} (index : Fin u → Fin w) :
    {x | ∃ e o, rule.member (place (index e)) o = x} ⊆ rule.reads place (range index) := by
  rintro x ⟨e, o, h⟩
  exact ⟨index e, mem_range_self e, o, h⟩

variable (rule)

/-- Every finite request is answered by common demands of the longer list, over an answer of the old list. One positive
ceiling of the angles is fixed with the items of the request, below the rule's ceilings at its items; then after the
derivative words and orders of a request with these items one room and a bound of the orders are fixed, which serve the
requests which differ from it in their angles, side weight and backstep and whose retained joins have their ceilings below
the ceiling.
Source: `03-separation.tex:91–112,132–172`; `04-calculus.tex:34–77,95–158,223–241,245–354`. -/
theorem extendedInitial (S : ListAnswers V Y G) (R : PacketRequest m n k b) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ Rw : PacketRequest m n k b, R.SameItems Rw →
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
      ∃ (a : S.Answer) (J : PacketRequest m n k b), S.On a univ ∧
        (∀ q, rule.Paid S a J q ∧ rule.Fitted S a q J ∧ rule.Controlled S a q J) ∧
        LaterRequestExtension R' ((S.working a).controls.withItems J) ∧
        (S.working a).controls.retainedJoins = R'.retainedJoins ∧ room ⊆ (S.working a).controls.ordinary.larger ∧
        (S.working a).controls.jetOrder ≤ bound ∧ (S.working a).controls.taylorOrder ≤ bound ∧
        W₀.SameBeforeCeiling ((S.working a).controls.withItems J) := by
  let c₀ := rule.operand rule.top
  let close := closeDemands fun x => (Y x).core
  obtain ⟨σ, smaller, larger, fit⟩ := exists_fittingRoom Z.core (rule.next (close R)) R.ordinary
  obtain ⟨ceiling₀, positive₀, serveAll⟩ := S.initial (rule.need c₀ ((rule.next (close R)).withRoom σ))
  let ceiling (j : Fin m) : ℝ := min (ceiling₀ j) (rule.ceil ((rule.next (close R)).withRoom σ) j)
  refine ⟨ceiling, fun j => lt_min (positive₀ j) (rule.ceil_positive _ j), fun Rw alikeW => ?_⟩
  have alikeW₀ : (rule.next (close R)).SameItems (rule.next (close Rw)) := rule.next_items (closeDemands_items _ alikeW)
  obtain ⟨room, opened, center, bound, W₀, serve⟩ :=
    serveAll (rule.need c₀ ((rule.next (close Rw)).withRoom σ)) (rule.need_items c₀ (alikeW₀.withRoom σ))
  refine ⟨room, opened, center, bound, W₀.withItems ((rule.next (close Rw)).withRoom σ),
    fun R' words below => ?_⟩
  have alike : R.SameItems R' := alikeW.trans words.sameItems
  let R₁ := close R'
  let J₀ := rule.next R₁
  let J := J₀.withRoom σ
  let D₀ := rule.need c₀ J
  let D := capAngles (D₀.raiseSideWeight (rule.side J)) (rule.ceil J) (rule.ceil_positive J)
  have alikeJ₀ : (rule.next (close R)).SameItems J₀ := rule.next_items (closeDemands_items _ alike)
  have paysR : PaysFiniteRequest R' R₁ := ⟨refines_iff.mpr ⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl⟩, demands_closeDemands (fun x => (Y x).core) R'⟩, fun _ h => h, le_rfl, le_rfl⟩
  have paysJ₀ : PaysFiniteRequest R₁ J₀ := rule.next_pays R₁
  have roomJ₀ : J₀.ordinary = R.ordinary := (rule.next_ordinary R₁).trans alike.ordinary
  have paysJ : PaysFiniteRequest J₀ J := ⟨refines_withRoom (PacketRequest.refines_refl J₀)
    (by rw [roomJ₀]; exact smaller) (by rw [roomJ₀]; exact larger), fun _ h => h, le_rfl, le_rfl⟩
  have paysD : PaysFiniteRequest J D :=
    (rule.need_pays c₀ J).trans (pays_capAngles D₀ (rule.side J) (rule.ceil J) (rule.ceil_positive J))
  have joinsD₀ : D₀.retainedJoins = R'.retainedJoins := (rule.need_joins c₀ J).trans (rule.next_joins R₁)
  have joinsD : D.retainedJoins = R'.retainedJoins := joinsD₀
  have ceilingsD₀ : D₀.maximumJoinEpsilon = R'.maximumJoinEpsilon :=
    (rule.need_ceilings c₀ J).trans (rule.next_ceilings R₁)
  have ceilingsD (j : Fin m) (held : j ∈ R'.retainedJoins) : D.maximumJoinEpsilon j = R'.maximumJoinEpsilon j := by
    have h : j ∈ (D₀.raiseSideWeight (rule.side J)).retainedJoins := by
      change j ∈ D₀.retainedJoins
      rw [joinsD₀]
      exact held
    exact (capAngles_joined _ _ (rule.ceil_positive J) h).trans (congrFun ceilingsD₀ j)
  obtain ⟨a, W, on, same, later, joins, wide, jet, taylor, agree⟩ :=
    serve D ((rule.need_before c₀ ((rule.next_before (closeDemands_before _ words)).withRoom σ)).trans
      (capAngles_before D₀ (rule.side J) (rule.ceil J) (rule.ceil_positive J))) fun j held => by
    rw [ceilingsD j (joinsD ▸ held)]
    exact (below j (joinsD ▸ held)).trans (min_le_left _ _)
  have asks (x : Fin v) : PaysFiniteRequest D ((S.working a).member x) := (same x).symm ▸ pays_of_later later
  have inside (x : Fin v) := refines_iff.mp (paysD.trans (asks x)).refines
  have demands (x : Fin v) : DemandsIn J ((S.working a).items x) := demands_of_member (inside x).2
  have children (x : Fin v) : HasChildren (Y x).core J := by
    refine (closeDemands_closed (fun x => (Y x).core) R' R'.ordinary x).children.mono (fun t ht => ?_)
      (refines_iff.mp paysJ₀.refines).2.uses
    exact (rule.next_transitions R₁) ▸ ht
  have joinsA : (S.working a).controls.retainedJoins = R'.retainedJoins :=
    (congrArg PacketRequest.retainedJoins (same c₀)).trans (joins.trans joinsD)
  have ctl := (refines_iff.mp (asks c₀).refines).1
  refine ⟨a, J, on, ?_, ?_, joinsA,
    wide.trans (congrArg (fun W : PacketRequest m n k b => W.ordinary.larger) (same c₀)).ge,
    (congrArg PacketRequest.jetOrder (same c₀)).trans_le jet, (congrArg PacketRequest.taylorOrder (same c₀)).trans_le taylor,
    ?_⟩
  · rintro (_ | x)
    · refine ⟨fun o => (rule.need_top o J).trans
        ((pays_capAngles D₀ (rule.side J) (rule.ceil J) (rule.ceil_positive J)).refines.trans (asks _).refines),
        ⟨rule.next_closed R₁ σ,
        fit.demands (closure_mono (inside c₀).1.larger) alikeJ₀.labels.subset
          (fun u h => alikeJ₀.domainUses ▸ h) fun t h => alikeJ₀.transitions ▸ h⟩, (le_max_right _ _).trans ctl.side,
        fun t _ => ?_⟩
      by_cases held : t.band ∈ R'.retainedJoins
      · have sameBand : ∀ t' : TransitionRequest m, t'.band = t.band →
            (t' ∈ ((rule.next (close R)).withRoom σ).transitions ↔ t' ∈ J.transitions) :=
          fun t' _ => Iff.of_eq (congrArg (t' ∈ ·) alikeJ₀.transitions.symm)
        exact (ctl.angle t.band).trans ((ceilingsD t.band held).le.trans ((below t.band held).trans
          ((min_le_right _ _).trans (le_of_eq (rule.ceil_band _ _ t.band sameBand)))))
      · refine (ctl.angle t.band).trans (capAngles_free _ _ (rule.ceil_positive J) ?_)
        change t.band ∉ D₀.retainedJoins
        rw [joinsD₀]
        exact held
    · exact ⟨(demands x).refines, fun _ => (children x).cutsClosed _, trivial⟩
  · have h := (pays_iff.mp ((((paysR.trans paysJ₀).trans paysJ).trans paysD).trans (asks c₀))).1
    have d := (refines_iff.mp ((paysR.trans paysJ₀).trans paysJ).refines).2
    refine later_iff.mpr ⟨⟨⟨⟨h.controls.joins, h.controls.side, h.controls.angle, h.controls.jet, h.controls.taylor,
      h.controls.backstep, h.controls.smaller, h.controls.larger⟩, h.buffers, h.safe, h.collar⟩, fun j held => ?_⟩,
      ⟨⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩, fun r present fresh => ?_,
        fun t present _ => ?_⟩⟩
    · have ceiling := later.2.1 j (joinsD.symm ▸ held)
      rw [ceilingsD j held, ← same c₀] at ceiling
      exact ceiling
    · exact (fresh (rule.next_normalizations R₁ ▸ present)).elim
    · exact rule.next_transitions R₁ ▸ present
  · have old : W₀.SameBeforeCeiling ((S.working a).member c₀) := by
      rw [same c₀]
      exact agree
    have items : ((rule.next (close Rw)).withRoom σ).SameBeforeCeiling J :=
      (rule.next_before (closeDemands_before _ words)).withRoom σ
    exact ⟨items.labels, old.retainedJoins, items.domainUses, items.derivatives, items.transitions,
      items.normalizations, old.jetOrder, old.taylorOrder, old.angularBufferPowers, old.safeIntervalLength,
      old.collarWindowConstant, old.ordinary, items.ordinaryDomainRequirements⟩

set_option maxHeartbeats 1600000 in
/-- A later request of the longer list has a later answer at the same selected joins. The room of the request is kept
when it fits the new demands of each member.
Source: `03-separation.tex:91–112,132–147,187–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,95–158,223–241,245–354,494–537`. -/
theorem extendedLater (S : ListAnswers V Y G) (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (a : S.Answer) (I : Fin w → PacketRequest m n k b) (P : Set (Fin w)) (R : ListRequest m n k w b) (some : P.Nonempty)
    (on : S.On a (rule.reads place P)) (own : ∀ e ∈ P, rule.Paid S a (I e) (place e))
    (fitted : ∀ e ∈ P, rule.Fitted S a (place e) (I e)) (controlled : ∀ e ∈ P, rule.Controlled S a (place e) (I e))
    (extension : ∀ e ∈ P, LaterRequestExtension ((S.working a).controls.withItems (I e)) (R.member e))
    (good : S.Answer → Prop)
    (serve : ∀ asks : ListRequest m n k v b,
      (∀ x, asks.items x =
        gatherDemands ((S.working a).items x) (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x)) →
      asks.controls.retainedJoins = R.controls.retainedJoins →
      asks.controls.jetOrder ≤ max R.controls.jetOrder R.controls.taylorOrder +
        w * max R.controls.jetOrder R.controls.taylorOrder →
      asks.controls.taylorOrder ≤ max R.controls.jetOrder R.controls.taylorOrder +
        w * max R.controls.jetOrder R.controls.taylorOrder →
      (∀ x ∈ rule.reads place P, LaterRequestExtension ((S.working a).member x) (asks.member x)) →
      ∃ a', S.On a' (rule.reads place P) ∧
        (∀ x ∈ rule.reads place P, PaysFiniteRequest (asks.member x) ((S.working a').member x) ∧
          LaterRequestExtension ((S.working a).member x) ((S.working a').member x)) ∧
        (S.working a').controls.retainedJoins = asks.controls.retainedJoins ∧
        ((∀ x ∈ rule.reads place P,
            OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom asks.controls.ordinary) (asks.member x)) →
          asks.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
          ∀ x ∈ rule.reads place P,
            OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom asks.controls.ordinary)
              ((S.working a').member x)) ∧
        good a') :
    ∃ (a' : S.Answer) (I' : Fin w → PacketRequest m n k b), S.On a' (rule.reads place P) ∧
      (∀ e ∈ P, rule.Paid S a' (I' e) (place e) ∧ rule.Fitted S a' (place e) (I' e) ∧
        rule.Controlled S a' (place e) (I' e)) ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((S.working a').controls.withItems (I' e)) ∧
        LaterRequestExtension ((S.working a).controls.withItems (I e)) ((S.working a').controls.withItems (I' e))) ∧
      (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
          (((S.working a).controls.withItems (I e)).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (S.working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
          (((S.working a).controls.withItems (I e)).withRoom R.controls.ordinary)
          ((S.working a').controls.withItems (I' e))) ∧ good a' := by
  classical
  let O := (S.working a).controls
  let ρ := R.controls.ordinary
  let c₀ := rule.operand rule.top
  let D (e : Fin w) := rule.need c₀ (rule.next (R.member e))
  obtain ⟨e₁, he₁⟩ := some
  have controls : LaterControls O R.controls := (later_withItems.mp (extension e₁ he₁)).1
  have demandsR (e : Fin w) (he : e ∈ P) : LaterDemands O.retainedJoins (I e) (R.member e) := by
    have h := (later_withItems.mp (extension e he)).2
    exact ⟨⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩, h.new_normalizations, h.joined⟩
  have paidNew (e : Fin w) (he : e ∈ P) (h : place e = none) (o : rule.Slot) :
      (rule.need (rule.operand o) (I e)).Refines ((S.working a).member (rule.operand o)) := by
    have h' := own e he
    rw [h] at h'
    exact h' o
  have paidOld (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      (O.withItems (I e)).Refines ((S.working a).member x) := by
    have h' := own e he
    rw [h] at h'
    exact h'
  have closed (e : Fin w) (he : e ∈ P) (h : place e = none) : rule.Closed (I e) ∧ FitsAll Z.core O.ordinary (I e) := by
    have h' := fitted e he
    rw [h] at h'
    exact h'
  have nextLater (e : Fin w) (he : e ∈ P) (h : place e = none) : (I e).Refines (rule.next (R.member e)) := by
    have first := (refines_iff.mp ((rule.need_pays _ (I e)).refines.trans (paidNew e he h rule.top))).1
    have second := (refines_iff.mp (extension e he).1).1
    refine (refines_iff.mpr ⟨?_, (demandsR e he).toDemandsIn⟩).trans (rule.next_pays (R.member e)).refines
    exact ControlsIn.trans (S := O) ⟨first.joins, first.side, first.angle, first.jet, first.taylor, first.backstep,
      first.smaller, first.larger⟩ ⟨second.joins, second.side, second.angle, second.jet, second.taylor, second.backstep,
      second.smaller, second.larger⟩
  -- the room of the later answer
  let Fits : Prop := ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ) (R.member e)
  have nextFits (fits : Fits) (e : Fin w) (he : e ∈ P) (h : place e = none) :
      OrdinaryRoomFits Z.core ((I e).withRoom ρ) (rule.next (R.member e)) := by
    have h' := fits e he
    rw [h] at h'
    exact rule.next_fits (closed e he h).1 (fits_base h' ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h,
      subset_rfl, fun _ h => h⟩ subset_rfl)
  have roomNext (e : Fin w) : (rule.next (R.member e)).ordinary = ρ := rule.next_ordinary (R.member e)
  have roomD (e : Fin w) : (D e).ordinary.smaller ⊆ ρ.smaller ∧ (D e).ordinary.larger ⊆ ρ.larger := by
    have h := (refines_iff.mp (rule.need_pays c₀ (rule.next (R.member e))).refines).1
    rw [← roomNext e]
    exact ⟨h.smaller, h.larger⟩
  obtain ⟨σ, inner, outer, prepared, exact⟩ : ∃ σ : OrdinaryRoom n b, σ.smaller ⊆ ρ.smaller ∧ σ.larger ⊆ ρ.larger ∧
      (∀ e ∈ P, place e = none → σ.smaller ⊆ (D e).ordinary.smaller ∧ σ.larger ⊆ (D e).ordinary.larger ∧
        FitsAll Z.core σ (rule.next (R.member e))) ∧ (Fits → σ = ρ) := by
    by_cases fits : Fits
    · refine ⟨ρ, subset_rfl, subset_rfl, fun e he h => ?_, fun _ => rfl⟩
      have kept := rule.need_keeps (S := rule.next (R.member e)) (paidNew e he h rule.top) (nextLater e he h)
        controls.controls.smaller controls.controls.larger (nextFits fits e he h) (by rw [roomNext e]) (by rw [roomNext e])
      exact ⟨kept.1, kept.2, ((closed e he h).2.demands (closure_mono controls.controls.larger) subset_rfl
        (fun _ h => h) fun _ h => h).union (nextFits fits e he h)⟩
    · by_cases last : ∃ e, place e = none
      · obtain ⟨e₀, h₀⟩ := last
        obtain ⟨σ, small, large, fit⟩ := exists_fittingRoom Z.core (rule.next (R.member e₀)) (D e₀).ordinary
        refine ⟨σ, small.trans (roomD e₀).1, large.trans (roomD e₀).2, fun e _ h => ?_, fun h => (fits h).elim⟩
        obtain rfl : e = e₀ := injective (h.trans h₀.symm)
        exact ⟨small, large, fit⟩
      · exact ⟨ρ, subset_rfl, subset_rfl, fun e _ h => (last ⟨e, h⟩).elim, fun h => (fits h).elim⟩
  -- the later request of the old list
  -- the side weight and the ceilings which the rule asks of the new demands
  let sideT : ℝ := ∑ e, |(D e).minimumSideWeight| + ∑ e, |rule.side (rule.next (R.member e))|
  let cap (j : Fin m) : ℝ :=
    (insert (1 : ℝ) (Finset.univ.image fun e => rule.ceil (rule.next (R.member e)) j)).min' (Finset.insert_nonempty _ _)
  have capPos (j : Fin m) : 0 < cap j := by
    refine (Finset.lt_min'_iff _ _).mpr fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact one_pos
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hy
      exact rule.ceil_positive _ _
  have capLe (e : Fin w) (j : Fin m) : cap j ≤ rule.ceil (rule.next (R.member e)) j :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  let T := (capAnglesOff (raiseOrders R.controls sideT (∑ e, (D e).jetOrder) (∑ e, (D e).taylorOrder)
    (∑ e, |(D e).backstep|)) O.retainedJoins cap capPos).withRoom σ
  have above (f : Fin w → ℝ) (e : Fin w) : f e ≤ ∑ e, |f e| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun e => |f e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  have aboveN (f : Fin w → ℕ) (e : Fin w) : f e ≤ ∑ e, f e :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have toT : PaysControls R.controls T := ⟨⟨subset_rfl, le_max_left _ _, fun j => capAnglesOff_le _ _ cap capPos j,
    le_max_left _ _, le_max_left _ _, le_max_left _ _, inner, outer⟩, fun _ h => h, le_rfl, le_rfl⟩
  have laterT : LaterControls O T := ⟨controls.toPaysControls.trans toT, fun j h =>
    (controls.ceilings j h).trans (capAnglesOff_kept _ _ cap capPos h).ge⟩
  let readers (x : Fin v) : List (Fin w) := rule.readersOf place P x
  have reader {x : Fin v} {e : Fin w} : e ∈ readers x ↔ e ∈ P ∧ ∃ o, rule.member (place e) o = x := by
    simp only [readers, readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  let need (x : Fin v) (e : Fin w) := rule.asked x (place e) (R.member e)
  let asks : ListRequest m n k v b := ⟨T, fun x => gatherDemands ((S.working a).items x) (need x) (readers x)⟩
  have old (x : Fin v) (e : Fin w) (he : e ∈ readers x) : DemandsIn (I e) ((S.working a).items x) ∧
      (place e = none → DemandsIn (rule.need x (I e)) ((S.working a).items x)) := by
    obtain ⟨inP, o, at_x⟩ := reader.mp he
    rcases h : place e with _ | x'
    · rw [h] at at_x
      obtain rfl : rule.operand o = x := at_x
      have contained := demands_of_member (refines_iff.mp (paidNew e inP h o)).2
      exact ⟨(refines_iff.mp (rule.need_pays _ (I e)).refines).2.trans contained, fun _ => contained⟩
    · rw [h] at at_x
      obtain rfl : x' = x := at_x
      have h' := (refines_iff.mp (paidOld e inP x' h)).2
      exact ⟨⟨h'.labels, h'.words, h'.uses, h'.transitions, h'.normalizations, h'.named⟩, fun no => (nomatch no)⟩
  have gathered (x : Fin v) : LaterDemands O.retainedJoins ((S.working a).items x) (asks.items x) := by
    refine gatherDemands_later (need x) (readers x) fun e he => ?_
    obtain ⟨inside, source⟩ := old x e he
    exact asked_later (demandsR e (reader.mp he).1) (place e) inside source
  -- the orders of the asked controls are bounded by those of the request
  have orderD (e : Fin w) : (D e).jetOrder ≤ max R.controls.jetOrder R.controls.taylorOrder ∧
      (D e).taylorOrder ≤ max R.controls.jetOrder R.controls.taylorOrder :=
    ⟨((rule.need_orders c₀ _).1.trans (rule.next_keeps (R.member e)).2.1).trans (le_max_left _ _),
      ((rule.need_orders c₀ _).2.trans (rule.next_keeps (R.member e)).2.2).trans (le_max_right _ _)⟩
  have sumD (f : Fin w → ℕ) (h : ∀ e, f e ≤ max R.controls.jetOrder R.controls.taylorOrder) :
      ∑ e, f e ≤ w * max R.controls.jetOrder R.controls.taylorOrder := by
    simpa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin w)) f _ fun e _ => h e
  have jetAsks : asks.controls.jetOrder ≤ max R.controls.jetOrder R.controls.taylorOrder +
      w * max R.controls.jetOrder R.controls.taylorOrder :=
    max_le ((le_max_left _ _).trans (Nat.le_add_right _ _))
      ((sumD _ fun e => (orderD e).1).trans (Nat.le_add_left _ _))
  have taylorAsks : asks.controls.taylorOrder ≤ max R.controls.jetOrder R.controls.taylorOrder +
      w * max R.controls.jetOrder R.controls.taylorOrder :=
    max_le ((le_max_right _ _).trans (Nat.le_add_right _ _))
      ((sumD _ fun e => (orderD e).2).trans (Nat.le_add_left _ _))
  obtain ⟨a', on', each, joins', kept, goodA⟩ := serve asks (fun _ => rfl) rfl jetAsks taylorAsks
    fun x _ => later_withItems.mpr ⟨laterT, gathered x⟩
  let O' := (S.working a').controls
  have paidT : PaysControls T O' :=
    (pays_iff.mp (each _ (mem_reads he₁ rfl rule.top)).1).1.of_withItems
  have laterO : LaterControls O O' := (later_withItems.mp (each _ (mem_reads he₁ rfl rule.top)).2).1
  have reached (x : Fin v) (e : Fin w) (he : e ∈ readers x) : DemandsIn (need x e) ((S.working a').items x) := by
    obtain ⟨inP, o, at_x⟩ := reader.mp he
    have here : x ∈ rule.reads place P := ⟨e, inP, o, at_x⟩
    exact (gatherDemands_contains (need x) (readers x) he).trans
      (demands_withItems.mp (pays_iff.mp (each x here).1).2)
  -- the demands of the longer list
  let I' (e : Fin w) := rule.answered (S.working a') (place e) (R.member e)
  have ownNew (e : Fin w) (he : e ∈ P) (x : Fin v) (h : place e = Option.some x) :
      DemandsIn (R.member e) ((S.working a').items x) := by
    have h' := reached x e (reader.mpr ⟨he, rule.top, by rw [h]; rfl⟩)
    change DemandsIn (rule.asked x (place e) (R.member e)) _ at h'
    rw [h] at h'
    exact h'
  have contains (e : Fin w) (he : e ∈ P) : DemandsIn (R.member e) (I' e) ∧
      (I' e).transitions = (R.member e).transitions ∧ (I' e).normalizations = (R.member e).normalizations := by
    change DemandsIn _ (rule.answered (S.working a') (place e) _) ∧ (rule.answered _ (place e) _).transitions = _ ∧
      (rule.answered _ (place e) _).normalizations = _
    rcases h : place e with _ | x
    · exact ⟨(refines_iff.mp (rule.next_pays (R.member e)).refines).2, rule.next_transitions _, rule.next_normalizations _⟩
    · have h' := ownNew e he x h
      exact ⟨⟨h'.labels, h'.words, h'.uses, fun _ h => h, subset_rfl, fun _ h => h⟩, rfl, rfl⟩
  have ownAnswer (e : Fin w) (he : e ∈ P) :
      rule.Paid S a' (I' e) (place e) ∧ rule.Fitted S a' (place e) (I' e) ∧ rule.Controlled S a' (place e) (I' e) := by
    change rule.Paid S a' (rule.answered (S.working a') (place e) (R.member e)) (place e) ∧
      rule.Fitted S a' (place e) (rule.answered (S.working a') (place e) (R.member e)) ∧
      rule.Controlled S a' (place e) (rule.answered (S.working a') (place e) (R.member e))
    rcases h : place e with _ | x
    · obtain ⟨small, large, fit⟩ := prepared e he h
      have joinsD : (D e).retainedJoins = R.controls.retainedJoins := (rule.need_joins _ _).trans (rule.next_joins _)
      have ceilingsD : (D e).maximumJoinEpsilon = R.controls.maximumJoinEpsilon :=
        (rule.need_ceilings _ _).trans (rule.next_ceilings _)
      have controlsD : ControlsIn (D e) O' := ControlsIn.trans (S := T)
        ⟨joinsD.subset, ((above (fun e => (D e).minimumSideWeight) e).trans
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans
            (le_max_right R.controls.minimumSideWeight _),
          fun j => (capAnglesOff_le _ _ cap capPos j).trans (congrFun ceilingsD j).ge,
          (aboveN (fun e => (D e).jetOrder) e).trans (le_max_right R.controls.jetOrder _),
          (aboveN (fun e => (D e).taylorOrder) e).trans (le_max_right R.controls.taylorOrder _),
          (above (fun e => (D e).backstep) e).trans (le_max_right R.controls.backstep _), small, large⟩ paidT.controls
      refine ⟨fun o => refines_member ((refines_iff.mp (rule.need_top o (rule.next (R.member e)))).1.trans controlsD) ?_,
        ⟨?_, fit.demands (closure_mono paidT.controls.larger) subset_rfl (fun _ h => h) fun _ h => h⟩,
        (((above (fun e => rule.side (rule.next (R.member e))) e).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans (le_max_right _ _)).trans
          paidT.controls.side, fun t ht => ?_⟩
      · have h' := reached (rule.operand o) e (reader.mpr ⟨he, o, by rw [h]; rfl⟩)
        change DemandsIn (rule.asked (rule.operand o) (place e) (R.member e)) _ at h'
        rw [h] at h'
        exact h'
      · have h' := rule.next_closed (R.member e) (rule.next (R.member e)).ordinary
        exact h'
      · by_cases held : t.band ∈ O.retainedJoins
        · -- a selected join of the old answer: its angle and its transitions at that band are kept
          have old : ∀ t ∈ (I e).transitions, O.maximumJoinEpsilon t.band ≤ rule.ceil (I e) t.band := by
            have h' := controlled e he
            rw [h] at h'
            exact h'.2
          have nextT : (rule.next (R.member e)).transitions = (R.member e).transitions := rule.next_transitions _
          have inR : t ∈ (R.member e).transitions := by
            have ht' : t ∈ (rule.next (R.member e)).transitions := ht
            rwa [nextT] at ht'
          have sameBand : ∀ t' : TransitionRequest m, t'.band = t.band →
              (t' ∈ (I e).transitions ↔ t' ∈ (rule.next (R.member e)).transitions) := by
            intro t' band
            rw [nextT]
            exact ⟨fun h1 => (demandsR e he).toDemandsIn.transitions t' h1,
              fun h1 => (demandsR e he).joined t' h1 (band ▸ held)⟩
          exact (paidT.controls.angle t.band).trans ((capAnglesOff_kept _ _ cap capPos held).le.trans
            ((controls.controls.angle t.band).trans ((old t ((demandsR e he).joined t inR held)).trans
              (le_of_eq (rule.ceil_band _ _ t.band sameBand)))))
        · exact (paidT.controls.angle t.band).trans ((capAnglesOff_free _ _ cap capPos held).trans (capLe e t.band))
    · have h' := ownNew e he x h
      refine ⟨DemandsIn.refines ⟨subset_rfl, subset_rfl, fun _ h => h, h'.transitions, h'.normalizations, h'.named⟩,
        fun single => cutsClosed_of_uses (S.cuts a' x single) fun _ h => h, trivial⟩
  refine ⟨a', I', on', ownAnswer, fun e he => ⟨pays_iff.mpr ⟨(toT.trans paidT).withItems, ?_⟩,
    later_withItems.mpr ⟨laterO, ?_⟩⟩, joins', fun fits => ?_, goodA⟩
  · have h := (contains e he).1
    exact ⟨h.labels, h.words, h.uses, h.transitions, h.normalizations, h.named⟩
  · obtain ⟨h, transitions, normalizations⟩ := contains e he
    refine ⟨(demandsR e he).toDemandsIn.trans h, fun r present fresh => ?_, fun t present held => ?_⟩
    · exact (demandsR e he).new_normalizations r (normalizations ▸ present) fresh
    · exact (demandsR e he).joined t (transitions ▸ present) held
  · obtain rfl : σ = ρ := exact fits
    have fitsAsked : ∀ x ∈ rule.reads place P,
        OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom asks.controls.ordinary) (asks.member x) := by
      intro x _
      have base : OrdinaryRoomFits (Y x).core (((S.working a).member x).withRoom ρ) (asks.items x) := by
        refine gatherDemands_fits (need x) (readers x) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl,
          fun _ h => h⟩ fun e he => ?_
        obtain ⟨inP, o, at_x⟩ := reader.mp he
        have inside := (old x e he).1
        have wider : DemandsIn ((O.withItems (I e)).withRoom ρ) (((S.working a).member x).withRoom ρ) :=
          ⟨inside.labels, inside.words, inside.uses, inside.transitions, inside.normalizations, inside.named⟩
        change OrdinaryRoomFits (Y x).core _ (rule.asked x (place e) (R.member e))
        rcases h : place e with _ | x'
        · rw [h] at at_x
          obtain rfl : rule.operand o = x := at_x
          exact rule.need_fits o (paidNew e inP h o) (nextLater e inP h) controls.controls.smaller
            controls.controls.larger (nextFits fits e inP h)
        · rw [h] at at_x
          obtain rfl : x' = x := at_x
          have h' := fits e inP
          rw [h] at h'
          exact fits_base h' wider subset_rfl
      exact fits_demands base ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩
    obtain ⟨keptRoom, _⟩ := kept fitsAsked
    refine ⟨keptRoom, fun e he => ?_⟩
    have result : OrdinaryRoomFits (extendedList Y Z (place e)).core ((O.withItems (I e)).withRoom ρ) (I' e) := by
      change OrdinaryRoomFits (extendedList Y Z (place e)).core _ (rule.answered (S.working a') (place e) (R.member e))
      rcases h : place e with _ | x
      · exact fits_base (nextFits fits e he h) ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl,
          fun _ h => h⟩ subset_rfl
      · have single : S.On a' {x} := S.on_subset a' _ _ (singleton_subset_iff.mpr (mem_reads he h rule.top)) on'
        have h' := fits e he
        rw [h] at h'
        have small := ownNew e he x h
        have all : FitsAll (Y x).core ρ (rule.answered (S.working a') (Option.some x) (R.member e)) :=
          FitsAll.demands (S := (S.working a').member x) (S.fits a' x single).1 (closure_mono keptRoom) subset_rfl
            (fun _ h => h) small.transitions
        exact all.over h'.2.1
    exact fits_demands result ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩

/-! ### The longer list -/

/-- An answer of the longer list: an answer of the old list with the demands of each member. -/
structure _root_.Hilbert16.CleanRoom.JointGrowth.LongAnswer {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V Y G) (w : ℕ) where
  inner : S.Answer
  items : Fin w → PacketRequest m n k b

/-- A rule extends the answered requests of a list by the scalar which it computes.
Source: `03-separation.tex:91–112,132–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,95–158,223–241,245–354,356–432`. -/
def extend (S : ListAnswers V Y G) (place : Fin w → Option (Fin v)) (injective : Function.Injective place) :
    ListAnswers V (fun e => extendedList Y Z (place e)) (fun e => extendedGrowth G g (place e)) where
  Answer := LongAnswer S w
  working A := ⟨(S.working A.inner).controls, A.items⟩
  On A P := S.On A.inner (rule.reads place P) ∧ ∀ e ∈ P,
    rule.Paid S A.inner (A.items e) (place e) ∧ rule.Fitted S A.inner (place e) (A.items e) ∧
      rule.Controlled S A.inner (place e) (A.items e)
  on_subset A P P' sub on := ⟨S.on_subset _ _ _ (reads_mono sub) on.1, fun e he => on.2 e (sub he)⟩
  cuts A e on := rule.cuts S A.inner (A.items e) (place e) (S.on_subset _ _ _ (reads_self e) on.1)
    (on.2 e rfl).1 (on.2 e rfl).2.1
  cuts_canonical A e on := rule.cuts_canonical S A.inner (A.items e) (place e) _ _ _
  ordinary A e on t here := by
    have read (o) : t ∈ (Y (rule.member (place e) o)).core.ordinaryDomain :=
      S.ordinary A.inner _ (S.on_subset _ _ _ (singleton_subset_iff.mpr (reads_self (rule := rule) (place := place) e
        ⟨o, rfl⟩)) on.1) t here
    rcases h : place e with _ | x
    · rw [h] at read
      exact rule.ordinary t read
    · rw [h] at read
      exact read rule.top
  fits A e on := by
    obtain ⟨own, closed, -⟩ := on.2 e rfl
    have single : ∀ x, place e = some x → S.On A.inner {x} := fun x h =>
      S.on_subset _ _ _ (singleton_subset_iff.mpr (mem_reads (rule := rule) (P := {e}) rfl h rule.top)) on.1
    refine ⟨?_, ?_, ?_⟩
    · change FitsAll (extendedList Y Z (place e)).core (S.working A.inner).controls.ordinary
        ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at closed
        exact closed.2.demands subset_rfl subset_rfl (fun _ h => h) fun _ h => h
      · rw [h] at own
        exact FitsAll.demands (S := (S.working A.inner).member x) (S.fits A.inner x (single x h)).1 subset_rfl own.1
          own.2.2.2.1 own.2.2.2.2.2.2.1
    · change BackgroundRoomFits (extendedList Y Z (place e)).core
        (PacketRequest.empty (S.working A.inner).controls.ordinary) ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at own
        have top : S.On A.inner {rule.member none rule.top} :=
          S.on_subset _ _ _ (singleton_subset_iff.mpr (mem_reads (rule := rule) (P := {e}) rfl h rule.top)) on.1
        have ref : (A.items e).Refines ((S.working A.inner).member (rule.operand rule.top)) :=
          (rule.need_pays _ _).refines.trans (own rule.top)
        exact BackgroundRoomFits.ofAtlas (sameAtlas (Y (rule.operand rule.top)) Z)
          (BackgroundRoomFits.demands (S.fits A.inner _ top).2.1 subset_rfl (fun u hu => ref.2.2.2.1 u hu)
            fun t ht => ref.2.2.2.2.2.2.1 t ht)
      · rw [h] at own
        exact BackgroundRoomFits.demands (S.fits A.inner x (single x h)).2.1 subset_rfl own.2.2.2.1 own.2.2.2.2.2.2.1
    · change RoomInRequirements ((S.working A.inner).controls.withItems (A.items e))
      rcases h : place e with _ | x
      · rw [h] at own
        have top : S.On A.inner {rule.member none rule.top} :=
          S.on_subset _ _ _ (singleton_subset_iff.mpr (mem_reads (rule := rule) (P := {e}) rfl h rule.top)) on.1
        have ref : (A.items e).Refines ((S.working A.inner).member (rule.operand rule.top)) :=
          (rule.need_pays _ _).refines.trans (own rule.top)
        exact fun U listed near => (S.fits A.inner _ top).2.2 U (ref.2.2.2.2.2.2.2.2.2.2.2.2.2 U listed) near
      · rw [h] at own
        exact fun U listed near => (S.fits A.inner x (single x h)).2.2 U (own.2.2.2.2.2.2.2.2.2.2.2.2.2 U listed) near
  initial R := by
    obtain ⟨ceiling, positive, serveAll⟩ := rule.extendedInitial S R
    refine ⟨ceiling, positive, fun Rw alikeW => ?_⟩
    obtain ⟨room, opened, center, bound, W₀, serve⟩ := serveAll Rw alikeW
    refine ⟨room, opened, center, bound, W₀, fun R' alike below => ?_⟩
    obtain ⟨a, J, on, own, later, joins, wide, jet, taylor⟩ := serve R' alike below
    exact ⟨⟨a, fun _ => J⟩, _, ⟨S.on_subset _ _ _ (subset_univ _) on, fun e _ => own (place e)⟩, fun _ => rfl, later,
      joins, wide, jet, taylor⟩
  later A P R some on extension := by
    obtain ⟨e₁, he₁⟩ := some
    obtain ⟨a', I', on', own, paid, joins, room, -⟩ := rule.extendedLater S place injective A.inner A.items P R
      ⟨e₁, he₁⟩ on.1 (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2.1) (fun e he => (on.2 e he).2.2) extension
      (fun _ => True)
      fun asks _ _ _ _ later => by
        obtain ⟨a', on', each, joins', kept⟩ :=
          S.later A.inner (rule.reads place P) asks ⟨_, mem_reads (rule := rule) he₁ rfl rule.top⟩ on.1 later
        exact ⟨a', on', each, joins', kept, trivial⟩
    exact ⟨⟨a', I'⟩, ⟨on', own⟩, paid, joins, room⟩
  later_bounded A P some on joinless R₀ T := by
    obtain ⟨e₁, he₁⟩ := some
    -- the asks of the old list at the items of the given request
    let asks₀ : ListRequest m n k v b := ⟨R₀.controls, fun x => gatherDemands ((S.working A.inner).items x)
      (fun e => rule.asked x (place e) (R₀.member e)) (rule.readersOf place P x)⟩
    obtain ⟨bound, serve⟩ := S.later_bounded A.inner (rule.reads place P)
      ⟨_, mem_reads (rule := rule) he₁ rfl rule.top⟩ on.1 joinless asks₀ (T + w * T)
    refine ⟨bound, fun R joinsR same jetR taylorR extension => ?_⟩
    have memberSame (e : Fin w) (he : e ∈ P) : (R₀.member e).SameListItems (R.member e) := by
      change (R₀.controls.withItems (R₀.items e)).SameListItems (R.controls.withItems (R.items e))
      rw [same e he]
      exact PacketRequest.withItems_sameListItems joinsR
    have memberWords (e : Fin w) (he : e ∈ P) : (R.member e).derivatives = (R₀.member e).derivatives :=
      (congrArg PacketRequest.derivatives (same e he) : (R.items e).derivatives = (R₀.items e).derivatives)
    have askedSame (x : Fin v) : gatherDemands ((S.working A.inner).items x)
        (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x) = asks₀.items x := by
      refine gatherDemands_congr _ _ fun e he X => rule.asked_join_congr x (place e) (memberSame e ?_)
        (memberWords e ?_) X <;>
      · simp only [readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
        exact he.1
    have orders : max R.controls.jetOrder R.controls.taylorOrder + w * max R.controls.jetOrder R.controls.taylorOrder ≤
        T + w * T := Nat.add_le_add (max_le jetR taylorR) (Nat.mul_le_mul_left _ (max_le jetR taylorR))
    obtain ⟨a', I', on', own, paid, joins, room, jet, taylor⟩ := rule.extendedLater S place injective A.inner A.items P R
      ⟨e₁, he₁⟩ on.1 (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2.1) (fun e he => (on.2 e he).2.2) extension
      (fun a' => (S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound)
      fun asks items joinsAsks jetAsks taylorAsks later => serve asks (joinsAsks.trans joinsR)
        (fun x _ => (items x).trans (askedSame x)) (jetAsks.trans orders) (taylorAsks.trans orders) later
    exact ⟨⟨a', I'⟩, ⟨on', own⟩, paid, joins, room, jet, taylor⟩
  good A := S.good A.inner
  reply A u index on ι T angular carried seed lifts δ hδ := by
    have single (e : Fin (u + 1)) := on.2 (index e) (mem_range_self e)
    exact rule.extendedReply S A.inner (fun e => place (index e)) (fun e => A.items (index e))
      (fun e => (single e).1) (fun e => (single e).2.2) (S.on_subset _ _ _ (reads_index index) on.1) T angular
      carried seed lifts _ (fun e => rule.cuts_chosen S A.inner (A.items (index e)) (place (index e)) _ _ _) δ hδ

end ListRule

/-- Germs which are determined by few real jets are determined by more of them.
Source: `03-separation.tex:101–103`; `04-calculus.tex:223–232`. -/
theorem _root_.Hilbert16.Blueprint.PacketCoherence.of_le {order order' : ℕ}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (coherence : PacketCoherence C order plan)
    (le : order ≤ order') : PacketCoherence C order' plan where
  identifies R R' ι ι' A A' E E' covers covers' := by
    obtain ⟨H, H', names, names', read⟩ := coherence.identifies R R' ι ι' A A' E E' covers covers'
    exact ⟨H, H', names, names', fun i i' z a jets jets' here here' same =>
      read i i' z a (le.trans jets) (le.trans jets') here here' ⟨same.1, same.2.1, fun a ha => same.2.2 a (ha.trans le)⟩⟩
  identifies_flag R R' ι ι' A A' E E' covers covers' := by
    obtain ⟨H, H', names, names', read⟩ := coherence.identifies_flag R R' ι ι' A A' E E' covers covers'
    exact ⟨H, H', names, names', fun i i' z a jets jets' here here' same =>
      read i i' z a (le.trans jets) (le.trans jets') here here' ⟨same.1, same.2.1, fun a ha => same.2.2 a (ha.trans le)⟩⟩

/-- A core whose primitive lift determines its determination is coherent without real jets: equal primitive lifts
select representatives with the same tag, which agree on their overlaps. Source: `03-separation.tex:101–103`. -/
theorem coherence_of_injectiveLift (K : PacketCore Tag F n b) (injective : Function.Injective K.primitiveLift)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest K R) : PacketCoherence K 0 plan := by
  refine ⟨fun R R' ι ι' A A' E E' _ _ => ?_, fun R R' ι ι' A A' E E' _ _ => ?_⟩
  all_goals
    refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
      fun i i' z a _ _ _ _ jets lift _ _ _ _ r r' => ?_⟩
    have tag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := injective lift
    have input : (A.test i).input z = (A'.test i').input z := by
      simp only [PacketTest.input, jets.1, jets.2.1]
    revert r'
    rw [← tag, ← input]
    intro r'
    exact Filter.eventuallyEq_of_mem
      (((a.function.domain_open r.representative).inter (a.function.domain_open r'.representative)).mem_nhds
        ⟨r.contains, r'.contains⟩)
      (a.function.overlap r.representative r'.representative (r.same_lift.trans r'.same_lift.symm))

/-- A core whose marks are read by an injective lift is coherent at every number of real jets.
Source: `03-separation.tex:101–103`; `04-calculus.tex:223–232`. -/
theorem coherence_of_injective_lift (K : PacketCore Tag F n b) (injective : Function.Injective K.primitiveLift)
    {order : ℕ} (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest K R) : PacketCoherence K order plan :=
  (coherence_of_injectiveLift K injective plan).of_le (Nat.zero_le _)

/-- The law of a finite list passes to a scalar which a rule computes from its members, over the same chart, the same
neighbourhood and the same number of real jets. The scalar is read at the marks of the free paths when its germs are
determined by those of the members at the same marks.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,90–158,223–241,245–354,356–432,663–673`. -/
theorem FiniteListLaw.append {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom C}
    (law : FiniteListLaw V near order Y) (Z : FrameAtom C) (marks : TerminalMarksFree Z.core.toPacketAtlas)
    (germs : ∀ sign j t t' y, FrameAt C sign j t y → (∀ x, SameGerms (Y x).core sign j t t' y) →
      SameGerms Z.core sign j t t' y)
    (coherent : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Z.core R, PacketCoherence Z.core order plan)
    (rules : ∀ G : Fin v → PacketRequest m n k b → ℝ, (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) →
      ∃ g : PacketRequest m n k b → ℝ, (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧ Nonempty (ListRule V Y G Z g))
    (inside : Z.core.realDomain ⊆ C.realDomain) (pruned : ZeroPrefixPruned Z.core) :
    FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := by
  obtain ⟨service, backgrounds, old, reads, coherence, ⟨G, shape, ⟨S⟩⟩, insideOld, prunedOld⟩ := law
  obtain ⟨g, shaped, ⟨rule⟩⟩ := rules G shape
  have same : (Fin.snoc (α := fun _ => FrameAtom C) Y Z) = fun e => extendedList Y Z (finSuccEquivLast e) := by
    funext e
    refine Fin.lastCases ?_ (fun x => ?_) e
    · rw [Fin.snoc_last, finSuccEquivLast_last]
      rfl
    · rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]
      rfl
  rw [same]
  refine ⟨service, backgrounds, fun e => ?_, ⟨reads.1, fun e => ?_⟩, fun e plan => ?_,
    ⟨fun e => extendedGrowth G g (finSuccEquivLast e), fun e P Q alike => ?_,
    ⟨rule.extend S finSuccEquivLast finSuccEquivLast.injective⟩⟩, fun e => ?_, fun e => ?_⟩
  · rcases finSuccEquivLast e with _ | x
    · exact marks
    · exact old x
  · rcases finSuccEquivLast e with _ | x
    · exact ReadsAtMarks.of_members reads.2 germs
    · exact reads.2 x
  · have each : ∀ (q : Option (Fin v)) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (extendedList Y Z q).core R),
        PacketCoherence (extendedList Y Z q).core order plan := by
      rintro (_ | x) plan
      · exact coherent plan
      · exact coherence x plan
    exact each _ plan
  · have each : ∀ q : Option (Fin v), extendedGrowth G g q P = extendedGrowth G g q Q := by
      rintro (_ | x)
      · exact shaped P Q alike
      · exact shape x P Q alike
    exact each _
  · rcases finSuccEquivLast e with _ | x
    · exact inside
    · exact insideOld x
  · rcases finSuccEquivLast e with _ | x
    · exact pruned
    · exact prunedOld x

#print axioms coherence_of_injectiveLift
#print axioms ListRule.extendedInitial
#print axioms ListRule.extendedLater
#print axioms ListRule.extend
#print axioms FiniteListLaw.append

end Hilbert16.CleanRoom.JointGrowth
