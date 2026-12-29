import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedReplies
/-! # The estimates of the solved list from those of its members

Each new member keeps old items at every old member, for itself and for each of its items, before every request. For finitely many
items it asks an old demand with these kept items only; an old answer which contains it gives numerical controls, and then the member
replies on every family of every new request which follows them, with safe columns at the real times where the old answer has them.
The old demands of the members of a part are joined, the controls are the largest, and the replies of the members are the reply of
the list. Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,943–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- The old items kept for one new member: at every old member, those kept for the member itself and for each of its items. A new
transition is paid by old transitions of its own band, labels and uses without transitions, and the items of a transition depend on
its budget through its integer ceiling only. Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:494–537,1009–1093`. -/
structure MemberKept (m v : ℕ) where
  base : Fin v → ItemSet m
  transition : Fin v → TransitionRequest m → ItemSet m
  label : Fin v → Bool × PacketLabel m → ItemSet m
  use : Fin v → PacketDomainUse m → ItemSet m
  band : ∀ x t, ∀ t' ∈ (transition x t).transitions, t'.band = t.band
  label_free : ∀ x y, (label x y).transitions = []
  use_free : ∀ x y, (use x y).transitions = []
  transition_ceil : ∀ x t, transition x t = transition x { t with budget := (⌈t.budget⌉₊ : ℝ) }

/-- An old demand at one old member asks only the items kept for one new member and for its items, at any derivatives. -/
structure MemberKept.Holds (K : MemberKept m v) (Wi : PacketRequest m n k b) (x : Fin v) {n₀ : ℕ} {b₀ : Space n₀}
    (Q : PacketRequest m n₀ k b₀) : Prop where
  labels : ∀ y ∈ Q.labels, y ∈ (K.base x).labels ∨ (∃ t ∈ Wi.transitions, y ∈ (K.transition x t).labels) ∨
    (∃ z ∈ Wi.labels, y ∈ (K.label x z).labels) ∨ ∃ w ∈ Wi.domainUses, y ∈ (K.use x w).labels
  uses : ∀ y ∈ Q.domainUses, y ∈ (K.base x).uses ∨ (∃ t ∈ Wi.transitions, y ∈ (K.transition x t).uses) ∨
    (∃ z ∈ Wi.labels, y ∈ (K.label x z).uses) ∨ ∃ w ∈ Wi.domainUses, y ∈ (K.use x w).uses
  transitions : ∀ y ∈ Q.transitions, y ∈ (K.base x).transitions ∨ (∃ t ∈ Wi.transitions, y ∈ (K.transition x t).transitions) ∨
    (∃ z ∈ Wi.labels, y ∈ (K.label x z).transitions) ∨ ∃ w ∈ Wi.domainUses, y ∈ (K.use x w).transitions
  normalizations : Q.normalizations = ∅
  requirements : ∀ U ∈ Q.ordinaryDomainRequirements, ∃ ρ, (ρ ∈ (K.base x).radii ∨ (∃ t ∈ Wi.transitions, ρ ∈ (K.transition x t).radii) ∨
    (∃ z ∈ Wi.labels, ρ ∈ (K.label x z).radii) ∨ ∃ w ∈ Wi.domainUses, ρ ∈ (K.use x w).radii) ∧
    U = Metric.ball (fun j => (b₀ j : ℂ)) ρ

open Classical in
/-- The kept items of all new members: at each old member the items kept for the members themselves are joined. -/
def KeptItems.ofMembers (K : Fin v → MemberKept m v) : KeptItems m v where
  base x :=
    { labels := Finset.univ.biUnion fun e => ((K e).base x).labels
      uses := (List.finRange v).flatMap fun e => ((K e).base x).uses
      transitions := (List.finRange v).flatMap fun e => ((K e).base x).transitions
      radii := (List.finRange v).flatMap fun e => ((K e).base x).radii
      radii_pos := fun ρ h => by
        obtain ⟨e, -, h⟩ := List.mem_flatMap.mp h
        exact ((K e).base x).radii_pos ρ h }
  transition e x t := (K e).transition x t
  label e x y := (K e).label x y
  use e x y := (K e).use x y
  band e x t := (K e).band x t
  label_free e x y := (K e).label_free x y
  use_free e x y := (K e).use_free x y
  transition_ceil e x t := (K e).transition_ceil x t

variable {n₀ : ℕ} {b₀ : Space n₀}

/-- The demands of a fold of joins contain those of each joined request. -/
theorem demandsIn_foldr_join {α : Type} (f : α → PacketRequest m n₀ k b₀) (base : PacketRequest m n₀ k b₀) :
    ∀ (l : List α), ∀ a ∈ l, DemandsIn (f a) (l.foldr (fun a acc => joinDemands (f a) acc) base)
  | [], _, h => (List.not_mem_nil h).elim
  | a' :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact demands_join_left _ _
    · exact (demandsIn_foldr_join f base l a h).trans (demands_join_right _ _)

theorem le_foldr_max {α : Type} (f : α → ℕ) : ∀ (l : List α), ∀ a ∈ l, f a ≤ l.foldr (fun a acc => max (f a) acc) 0
  | [], _, h => (List.not_mem_nil h).elim
  | a' :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max f l a h).trans (le_max_right _ _)

/-- The joined old demands of some new members ask only kept items of the members. -/
theorem holds_foldr_join (K : Fin v → MemberKept m v) (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)) (x : Fin v)
    (need : Fin v → PacketRequest m n₀ k b₀) (holds : ∀ e, (K e).Holds (items e) x (need e)) (room₀ : OrdinaryRoom n₀ b₀) :
    ∀ (l : List (Fin v)), (∀ e ∈ l, e ∈ part) →
      (KeptItems.ofMembers K).Holds items part x (l.foldr (fun e acc => joinDemands (need e) acc) (PacketRequest.empty room₀))
  | [], _ => ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | e :: l, inPart => by
    classical
    have he : e ∈ part := inPart e (List.mem_cons_self ..)
    have rest := holds_foldr_join K items part x need holds room₀ l fun e' h => inPart e' (List.mem_cons_of_mem _ h)
    have h := holds e
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact rest.labels y hy
      · rcases h.labels y hy with hb | ⟨t, ht, hy'⟩ | ⟨z, hz, hy'⟩ | ⟨w, hw, hy'⟩
        · exact ⟨_, .base, Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hb⟩⟩
        · exact ⟨_, .transition he ht, hy'⟩
        · exact ⟨_, .label he hz, hy'⟩
        · exact ⟨_, .use he hw, hy'⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact rest.uses y hy
      · rcases h.uses y hy with hb | ⟨t, ht, hy'⟩ | ⟨z, hz, hy'⟩ | ⟨w, hw, hy'⟩
        · exact ⟨_, .base, List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hb⟩⟩
        · exact ⟨_, .transition he ht, hy'⟩
        · exact ⟨_, .label he hz, hy'⟩
        · exact ⟨_, .use he hw, hy'⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact rest.transitions y hy
      · rcases h.transitions y hy with hb | ⟨t, ht, hy'⟩ | ⟨z, hz, hy'⟩ | ⟨w, hw, hy'⟩
        · exact ⟨_, .base, List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hb⟩⟩
        · exact ⟨_, .transition he ht, hy'⟩
        · exact ⟨_, .label he hz, hy'⟩
        · exact ⟨_, .use he hw, hy'⟩
    · show (List.foldr (fun e acc => joinDemands (need e) acc) (PacketRequest.empty room₀) l).normalizations ∪ (need e).normalizations = ∅
      rw [rest.normalizations, h.normalizations, Finset.empty_union]
    · intro U hU
      rcases List.mem_append.mp hU with hU | hU
      · exact rest.requirements U hU
      · obtain ⟨ρ, hρ, rfl⟩ := h.requirements U hU
        rcases hρ with hb | ⟨t, ht, hy'⟩ | ⟨z, hz, hy'⟩ | ⟨w, hw, hy'⟩
        · exact ⟨_, .base, ρ, List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hb⟩, rfl⟩
        · exact ⟨_, .transition he ht, ρ, hy', rfl⟩
        · exact ⟨_, .label he hz, ρ, hy', rfl⟩
        · exact ⟨_, .use he hw, ρ, hy', rfl⟩

variable {G : LiftedImplicitGraph S R B}

section Members

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q) (near : Set (ComplexSpace n)) (g' : Fin v → PacketRequest m n k b → ℝ)
  (OldSafe : A₀.Answer → ∀ (c : PacketRequest m n k b) {ι : Type}, ControlledPacketTests F b c ι → ι → Set ℝ)

end Members

end Hilbert16.CleanRoom.Series
