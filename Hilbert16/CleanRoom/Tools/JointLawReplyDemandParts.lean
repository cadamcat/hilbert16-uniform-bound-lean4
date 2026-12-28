import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.Retest.FormalArray
/-! # Parts of a demand which pays the inputs of the replies

The inputs of the replies of a datum (`ReplyInputsAt`) read, besides the request, the fringe uses of the children which a
cleaned transition keeps, below its budget plus one; the domains of the terminal coefficients of these children; the
zero labels of the bands and the fringe uses of the zero labels of the next bands. All are fixed by the transitions of the
request, so a demand which asks them is fixed with the data of the request before the ceiling. An ordinary room has a
smaller one whose closure lies in a given neighbourhood of the ordinary point.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:46–50,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The children of the prefix of a transition up to its budget plus one: finitely many. -/
def childrenBelow (C : PacketCore Tag F n b) (t : TransitionRequest m) : Finset ℝ :=
  (C.tree.children_left_finite t.sign t.band t.prefixValues (max 0 t.budget + 1)).toFinset

theorem mem_childrenBelow {C : PacketCore Tag F n b} {t : TransitionRequest m} {a : ℝ}
    (child : a ∈ C.tree.children t.sign t.band t.prefixValues) (below : a < max 0 t.budget + 1) :
    a ∈ childrenBelow C t :=
  (Set.Finite.mem_toFinset _).mpr ⟨child, below.le⟩

/-- The fringe use of a child of the prefix of a transition. -/
def childUse (t : TransitionRequest m) (a : ℝ) : PacketDomainUse m :=
  { sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none, owner := t.band,
    region := .fringe }

/-- The fringe uses of the children up to the budgets plus one of the transitions of a request. -/
def childUsesBelow (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.transitions.flatMap fun t => (childrenBelow C t).toList.map (childUse t)

theorem childUse_mem {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {t : TransitionRequest m}
    (held : t ∈ R.transitions) {a : ℝ} (child : a ∈ C.tree.children t.sign t.band t.prefixValues)
    (below : a < max 0 t.budget + 1) : childUse t a ∈ childUsesBelow C R :=
  List.mem_flatMap.mpr ⟨t, held, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_childrenBelow child below), rfl⟩⟩

/-- Requests with the same transitions have the same fringe uses of the children. -/
theorem childUsesBelow_congr (C : PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    (same : R.transitions = R'.transitions) : childUsesBelow C R = childUsesBelow C R' := by
  unfold childUsesBelow
  rw [same]

/-- Near the ordinary point lie the domains of the terminal coefficients of the children up to the budgets plus one of
the transitions of a request. -/
theorem childDomains_eventually (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    ∀ᶠ z in 𝓝 (complexify b), ∀ t ∈ R.transitions, ∀ a ∈ childrenBelow C t,
      ∀ terminal : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m,
        z ∈ (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent terminal)).domain := by
  refine (eventually_all_finite R.transitions.finite_toSet).mpr fun t _ => ?_
  refine (eventually_all_finset (childrenBelow C t)).mpr fun a _ => ?_
  exact eventually_all.mpr fun _ => (C.coefficient _ _).domain_open.mem_nhds (C.coefficient _ _).contains_germ

/-- The zero labels of the bands, on both sides. -/
def zeroLabels (m : ℕ) : Finset (Bool × PacketLabel m) := by
  classical
  exact Finset.univ.image fun p : Bool × Fin m => (p.1, (⟨p.2.castSucc, 0⟩ : PacketLabel m))

theorem zeroLabel_mem (sign : Bool) (j : Fin m) : (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ zeroLabels m := by
  classical
  unfold zeroLabels
  convert Finset.mem_image_of_mem (fun p : Bool × Fin m => (p.1, (⟨p.2.castSucc, 0⟩ : PacketLabel m)))
    (Finset.mem_univ (sign, j))

/-- The fringe use of the zero label of the next band, owned by a band. -/
def zeroFringeUse (sign : Bool) (j : Fin m) (h : j.val + 1 < m) : PacketDomainUse m :=
  { sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩, backgroundNode := none, owner := j,
    region := .fringe }

/-- The fringe uses of the zero labels of the next bands, on both sides. -/
def zeroFringeUses (m : ℕ) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun j =>
    if h : j.val + 1 < m then [zeroFringeUse true j h, zeroFringeUse false j h] else []

theorem zeroFringeUse_mem (sign : Bool) (j : Fin m) (h : j.val + 1 < m) :
    zeroFringeUse sign j h ∈ zeroFringeUses m := by
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
  rw [dif_pos h]
  cases sign <;> simp

/-- Every ordinary room has a smaller one whose closure lies in a given neighbourhood of the ordinary point. -/
theorem exists_roomWithin (room : OrdinaryRoom n b) {N : Set (ComplexSpace n)} (near : N ∈ 𝓝 (complexify b)) :
    ∃ small : OrdinaryRoom n b, small.smaller ⊆ room.smaller ∧ small.larger ⊆ room.larger ∧
      closure small.larger ⊆ N := by
  have germ : (fun j => (b j : ℂ)) ∈ interior N := mem_interior_iff_mem_nhds.mpr near
  obtain ⟨middle, first, inside, _⟩ := room.bounded_refinement_within _ isOpen_interior germ
  obtain ⟨small, second, _, _⟩ := middle.bounded_refinement_within _ isOpen_interior germ
  have closed : closure small.larger ⊆ interior N :=
    (closure_mono second).trans (middle.closure_inside.trans inside)
  have wide (r : OrdinaryRoom n b) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  exact ⟨small, (wide small).trans (second.trans ((wide middle).trans first)),
    second.trans ((wide middle).trans (first.trans (wide room))), closed.trans interior_subset⟩

open Classical in
/-- A request with the zero labels, the fringe uses of the kept children and of the zero labels, on a given ordinary
room, with the angles outside its retained joins at most a given one; the retained angles are kept. -/
def replyBase (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b) {angle : ℝ}
    (positive : 0 < angle) : PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ zeroLabels m
    domainUses := R.domainUses ++ (childUsesBelow C R ++ zeroFringeUses m)
    ordinary := room
    maximumJoinEpsilon := fun j =>
      if j ∈ R.retainedJoins then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) angle
    maximumJoinEpsilon_positive := fun j => by
      split_ifs
      · exact R.maximumJoinEpsilon_positive j
      · exact lt_min (R.maximumJoinEpsilon_positive j) positive }

open Classical in
/-- The base has its angles at most those of the request. -/
theorem replyBase_angle_le (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    {angle : ℝ} (positive : 0 < angle) (j : Fin m) :
    (replyBase C R room positive).maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j := by
  dsimp only [replyBase]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

open Classical in
/-- Outside the retained joins the base has its angles at most the given one. -/
theorem replyBase_angle_off (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    {angle : ℝ} (positive : 0 < angle) {j : Fin m} (off : j ∉ R.retainedJoins) :
    (replyBase C R room positive).maximumJoinEpsilon j ≤ angle := by
  dsimp only [replyBase]
  rw [if_neg off]
  exact min_le_right _ _

open Classical in
/-- At the retained joins the base keeps the angles of the request. -/
theorem replyBase_angle_on (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    {angle : ℝ} (positive : 0 < angle) {j : Fin m} (on : j ∈ R.retainedJoins) :
    (replyBase C R room positive).maximumJoinEpsilon j = R.maximumJoinEpsilon j := by
  dsimp only [replyBase]
  rw [if_pos on]

open Classical in
/-- The bases of requests which agree before the ceiling, on one room, agree before it. -/
theorem replyBase_sameBeforeCeiling (C : PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') (room : OrdinaryRoom n b) {angle angle' : ℝ} (positive : 0 < angle)
    (positive' : 0 < angle') : (replyBase C R room positive).SameBeforeCeiling (replyBase C R' room positive') :=
  ⟨congrArg (· ∪ zeroLabels m) h.labels, h.retainedJoins,
    congrArg₂ (fun x y => x ++ (y ++ zeroFringeUses m)) h.domainUses (childUsesBelow_congr C h.transitions),
    h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant, rfl, h.ordinaryDomainRequirements⟩

open Classical in
/-- The base refines the request apart from the angles when its room lies in the request's room. -/
theorem replyBase_refinesExceptAngles (C : PacketCore Tag F n b) (R : PacketRequest m n k b) {room : OrdinaryRoom n b}
    (smaller : room.smaller ⊆ R.ordinary.smaller) (larger : room.larger ⊆ R.ordinary.larger) {angle : ℝ}
    (positive : 0 < angle) : R.RefinesExceptAngles (replyBase C R room positive) :=
  ⟨Finset.subset_union_left, subset_rfl, subset_rfl, fun _ h => List.mem_append_left _ h, le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, smaller, larger, fun _ h => h⟩

/-- The demand of the inputs of the replies: the base with the finite demands of a given list. -/
def replyDemand (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (room : OrdinaryRoom n b) {angle : ℝ}
    (positive : 0 < angle) (E : List (PacketRequest m n k b)) : PacketRequest m n k b :=
  appendFiniteDemand (replyBase C R room positive) E

theorem replyDemand_refinesExceptAngles (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {room : OrdinaryRoom n b} (smaller : room.smaller ⊆ R.ordinary.smaller) (larger : room.larger ⊆ R.ordinary.larger)
    {angle : ℝ} (positive : 0 < angle) (E : List (PacketRequest m n k b)) :
    R.RefinesExceptAngles (replyDemand C R room positive E) :=
  (replyBase_refinesExceptAngles C R smaller larger positive).trans_refines
    (appendFiniteDemand_pays (replyBase C R room positive) E).1.refines

theorem replyDemand_sameBeforeCeiling (C : PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') (room : OrdinaryRoom n b) {angle angle' : ℝ} (positive : 0 < angle)
    (positive' : 0 < angle') (E : List (PacketRequest m n k b)) :
    (replyDemand C R room positive E).SameBeforeCeiling (replyDemand C R' room positive' E) :=
  appendFiniteDemand_sameBeforeCeiling (replyBase_sameBeforeCeiling C h room positive positive')
    (List.forall₂_same.mpr fun e _ => PacketRequest.SameBeforeCeiling.refl e)

#print axioms replyBase_sameBeforeCeiling
#print axioms replyBase_angle_le
#print axioms replyBase_angle_off
#print axioms replyBase_angle_on
#print axioms replyBase_refinesExceptAngles
#print axioms replyDemand_refinesExceptAngles
#print axioms replyDemand_sameBeforeCeiling
#print axioms childUse_mem
#print axioms childUsesBelow_congr
#print axioms childDomains_eventually
#print axioms zeroLabel_mem
#print axioms zeroFringeUse_mem
#print axioms exists_roomWithin

end Hilbert16.CleanRoom.JointGrowth
