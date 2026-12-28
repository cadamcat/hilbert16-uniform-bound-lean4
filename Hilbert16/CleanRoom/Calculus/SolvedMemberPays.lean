import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedReplies
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.RequestRooms.AngularRooms
/-! # The estimates of the solved list from those of its members

Each new member keeps old items at every old member, for itself and for each of its items, before every request. For finitely many
items it asks an old demand with these kept items only; an old answer which contains it gives numerical controls, and then the member
replies on every family of every new request which follows them, with safe columns at the real times where the old answer has them.
The old demands of the members of a part are joined, the controls are the largest, and the replies of the members are the reply of
the list. Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,943–1105`. -/

set_option autoImplicit false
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

/-- Numerical controls which follow those of an old answer with some side weight and jets follow them with less. -/
theorem FollowsControls.mono {near : Set (ComplexSpace n)} {O : PacketRequest m (n + q) k (Fin.append b u)} {side side' : ℝ}
    {jets jets' : ℕ} {c : PacketRequest m n k b} (h : FollowsControls G near O side jets c) (hs : side' ≤ side) (hj : jets' ≤ jets) :
    FollowsControls G near O side' jets' c :=
  { h with side_le := hs.trans h.side_le, jets_le := hj.trans h.jets_le, taylor_le := hj.trans h.taylor_le }

section Members

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q) (near : Set (ComplexSpace n)) (g' : Fin v → PacketRequest m n k b → ℝ)
  (OldSafe : A₀.Answer → ∀ (c : PacketRequest m n k b) {ι : Type}, ControlledPacketTests F b c ι → ι → Set ℝ)

/-- One new member pays its items: with the kept items fixed first, every set of items has an old demand with kept items only, and
every old answer which contains it gives numerical controls; on every family of a new request which follows them the member replies
at each place of a list where it stands, with safe columns at the given real times of the old answer.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,943–1105`. -/
def MemberPays (e : Fin v) (K : MemberKept m v) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b, ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ)
    (powers : List ℕ), (∀ x, K.Holds (items e) x (need x)) ∧
    ∀ B : ℕ, ∃ jets : ℕ, ∀ a : A₀.Answer, A₀.On a univ → Contains (A₀.working a) need univ level powers →
      (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a).controls side jets c →
        ∀ (lists : Fin v → ItemDomainLists m n b) {w : ℕ} (index : Fin (w + 1) → Fin v) (p : Fin (w + 1)), index p = e →
        ∀ (closed : ∀ p, ClosedItems (X.atom lists (index p)).core (items (index p)))
          (_ : ∀ p, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (X.atom lists (index p)).core.ordinaryDomain)
          (_ : ∀ p, OrdinaryRoomFits (X.atom lists (index p)).core (PacketRequest.empty c.ordinary)
            { c.withItems (items (index p)) with ordinaryDomainRequirements := [] })
          (_ : ∀ p, BackgroundRoomFits (X.atom lists (index p)).core (PacketRequest.empty c.ordinary)
              (c.withItems (items (index p)))) (ι : Type)
          (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
          ∀ seed : ∀ p i, PacketFlagEvaluation (X.atom lists (index p)).core ((A.withItems (items (index p))).test i),
            (∀ p p' i, (seed p i).lift = (seed p' i).lift) → ∀ δ : ℝ, 0 < δ →
            MemberReply (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A (fun p => X.atom lists (index p))
              (fun p => (closed p).cuts c) seed (fun p => g' (index p)) (solvedGood A₀ branch a δ) (OldSafe a c A) p

/-- A member reply at a selected old answer and a reading family
with its preparation. The marked case reads only the marks of that
family's paths.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,90–109,795–812`. -/
def MemberPaysOn (e : Fin v) (K : MemberKept m v)
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b, ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ)
    (powers : List ℕ), (∀ x, K.Holds (items e) x (need x)) ∧
    ∀ B : ℕ, ∃ jets : ℕ, ∀ a : A₀.Answer, A₀.On a univ → Contains (A₀.working a) need univ level powers →
      (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a).controls side jets c →
        ∀ (lists : Fin v → ItemDomainLists m n b) {w : ℕ} (index : Fin (w + 1) → Fin v) (p : Fin (w + 1)), index p = e →
        ∀ (closed : ∀ p, ClosedItems (X.atom lists (index p)).core (items (index p)))
          (_ : ∀ p, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (X.atom lists (index p)).core.ordinaryDomain)
          (_ : ∀ p, OrdinaryRoomFits (X.atom lists (index p)).core (PacketRequest.empty c.ordinary)
            { c.withItems (items (index p)) with ordinaryDomainRequirements := [] })
          (_ : ∀ p, BackgroundRoomFits (X.atom lists (index p)).core (PacketRequest.empty c.ordinary)
              (c.withItems (items (index p)))) (ι : Type)
          (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted a A →
          ∀ seed : ∀ p i, PacketFlagEvaluation (X.atom lists (index p)).core ((A.withItems (items (index p))).test i),
            (∀ p p' i, (seed p i).lift = (seed p' i).lift) →
            (marked → ∀ p i, (seed p i).lift = V'.mark (A.test i).path.freeLog) → ∀ δ : ℝ, 0 < δ →
            MemberReply (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A (fun p => X.atom lists (index p))
              (fun p => (closed p).cuts c) seed (fun p => g' (index p)) (solvedGood A₀ branch a δ) (OldSafe a c A) p

/-- At each selected old answer, a fitted member uses the ordinary room
and jet order chosen for that finite calculation. Its old items and
needed sheet depth are fixed before that answer.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,795–812`. -/
def MemberPaysOnWithControls (e : Fin v) (K : MemberKept m v)
    (rooms : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop)
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b, ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (d : ℕ), (∀ x, K.Holds (items e) x (need x)) ∧
    ∀ (B : ℕ) (a : A₀.Answer), A₀.On a univ → Contains (A₀.working a) need univ level powers →
      (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G (rooms (items e) d B a) (A₀.working a).controls side
        (max (orders (items e) d B a) (m + 6)) c → settled (items e) d B a c →
        ∀ (lists : Fin v → ItemDomainLists m n b) {w : ℕ} (index : Fin (w + 1) → Fin v) (p : Fin (w + 1)), index p = e →
        ∀ (closed : ∀ p, ClosedItems (X.atom lists (index p)).core (items (index p)))
          (_ : ∀ p, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (X.atom lists (index p)).core.ordinaryDomain)
          (_ : ∀ p, OrdinaryRoomFits (X.atom lists (index p)).core (PacketRequest.empty c.ordinary)
            { c.withItems (items (index p)) with ordinaryDomainRequirements := [] })
          (_ : ∀ p, BackgroundRoomFits (X.atom lists (index p)).core (PacketRequest.empty c.ordinary)
              (c.withItems (items (index p)))) (ι : Type)
          (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted a A →
          ∀ seed : ∀ p i, PacketFlagEvaluation (X.atom lists (index p)).core ((A.withItems (items (index p))).test i),
            (∀ p p' i, (seed p i).lift = (seed p' i).lift) →
            (marked → ∀ p i, (seed p i).lift = V'.mark (A.test i).path.freeLog) → ∀ δ : ℝ, 0 < δ →
            MemberReply (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A (fun p => X.atom lists (index p))
              (fun p => (closed p).cuts c) seed (fun p => g' (index p)) (solvedGood A₀ branch a δ) (OldSafe a c A) p

/-- All the selected members reply on one prepared reading of the
actual old answer, with the old sweeps used at a common safe column.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:34–77,223–241,943–1105`. -/
structure SolvedEstimatesOn (kept : KeptItems m v)
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop) : Prop where
  shape : ∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q'
  pay : ∀ (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)),
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
      (∀ x, kept.Holds items part x (need x)) ∧
      ∀ B : ℕ, ∃ jets : ℕ, ∀ a : A₀.Answer, A₀.On a univ → Contains (A₀.working a) need univ level powers →
        (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a).controls side jets c →
          ∀ (lists : Fin v → ItemDomainLists m n b) {w : ℕ} (index : Fin (w + 1) → Fin v), range index ⊆ part →
          ∀ (closed : ∀ e, ClosedItems (X.atom lists (index e)).core (items (index e)))
            (_ : ∀ e, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (X.atom lists (index e)).core.ordinaryDomain)
            (_ : ∀ e, OrdinaryRoomFits (X.atom lists (index e)).core (PacketRequest.empty c.ordinary)
              { c.withItems (items (index e)) with ordinaryDomainRequirements := [] })
            (_ : ∀ e, BackgroundRoomFits (X.atom lists (index e)).core (PacketRequest.empty c.ordinary)
              (c.withItems (items (index e))))
            (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted a A →
            ∀ seed : ∀ e i, PacketFlagEvaluation (X.atom lists (index e)).core ((A.withItems (items (index e))).test i),
              (∀ e e' i, (seed e i).lift = (seed e' i).lift) →
              (marked → ∀ e i, (seed e i).lift = V'.mark (A.test i).path.freeLog) → ∀ δ : ℝ, 0 < δ →
              ListReply (⟨c, fun e => items (index e)⟩ : ListRequest m n k (w + 1) b) A (fun e => X.atom lists (index e))
                (fun e => (closed e).cuts c) seed (fun e => g' (index e)) (solvedGood A₀ branch a δ)

/-- The estimates of the solved list from those of its members, when the real times of the safe columns of each old answer meet every
safe interval far out on every family of a new request which follows it.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,943–1105`. -/
theorem solvedEstimatesOn_of_members (K : Fin v → MemberKept m v)
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop) (shape : ∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q')
    (pays : ∀ e, MemberPaysOn A₀ X V' branch near g' OldSafe e (K e) Admitted marked)
    (meets : ∀ B : ℕ, ∃ jets : ℕ, ∀ a : A₀.Answer, A₀.On a univ → (A₀.working a).controls.jetOrder ≤ B →
      (A₀.working a).controls.taylorOrder ≤ B → ∃ side : ℝ, ∀ c : PacketRequest m n k b,
      FollowsControls G near (A₀.working a).controls side jets c → ∀ (ι : Type) (A : ControlledPacketTests F b c ι),
        A.InAngularRooms → V'.carrier.Carries A → Admitted a A → ∃ Hm : RateThreshold m, CommonFar A Hm ∧
          ∀ i a', (A.test i).geometry.commonStart < a' → (∀ u ∈ Icc a' (a' + c.safeIntervalLength), Hm.Ready (A.test i).path u) →
            ∃ u ∈ Icc a' (a' + c.safeIntervalLength), u ∈ OldSafe a c A i) :
    SolvedEstimatesOn A₀ X V' branch near g' (KeptItems.ofMembers K) Admitted marked := by
  classical
  refine ⟨shape, fun items part => ?_⟩
  choose need level powers holds rest using fun e => pays e items
  let members : List (Fin v) := (List.finRange v).filter fun e => decide (e ∈ part)
  have inPart : ∀ e ∈ members, e ∈ part := fun e h => of_decide_eq_true (List.mem_filter.mp h).2
  have mem_members {e : Fin v} (he : e ∈ part) : e ∈ members := List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true he⟩
  let room₀ : OrdinaryRoom (n + q) (Fin.append b u) := concentricRoom (Fin.append b u) one_pos
  let needJ : Fin v → PacketRequest m (n + q) k (Fin.append b u) := fun x =>
    members.foldr (fun e acc => joinDemands (need e x) acc) (PacketRequest.empty room₀)
  let levelJ : ℕ := members.foldr (fun e acc => max (level e) acc) 0
  let powersJ : List ℕ := members.flatMap powers
  refine ⟨needJ, levelJ, powersJ, fun x => holds_foldr_join K items part x (fun e => need e x) (fun e => holds e x) room₀ members inPart,
    fun B => ?_⟩
  choose jets restB using fun e : {e // e ∈ part} => rest e.1 B
  obtain ⟨jetsM, meetsB⟩ := meets B
  let jets' : ℕ := max (m + 3) (max jetsM (∑ e, jets e))
  have jetsLe (e : {e // e ∈ part}) : jets e ≤ jets' :=
    (Finset.single_le_sum (f := jets) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨jets', fun a on contains orderJ orderT => ?_⟩
  have containsE (e : Fin v) (he : e ∈ part) : Contains (A₀.working a) (need e) univ (level e) (powers e) := by
    have le : level e ≤ levelJ := le_foldr_max level members e (mem_members he)
    exact ⟨fun x _ => (demandsIn_foldr_join (fun e => need e x) _ members e (mem_members he)).trans (contains.demands x (mem_univ x)),
      (Nat.cast_le.mpr le).trans contains.side, le.trans contains.jet, le.trans contains.taylor,
      fun p hp => contains.buffers p (List.mem_flatMap.mpr ⟨e, mem_members he, hp⟩)⟩
  choose side reply using fun e : {e // e ∈ part} => restB e a on (containsE e.1 e.2) orderJ orderT
  obtain ⟨sideM, meetsA⟩ := meetsB a on orderJ orderT
  let side' : ℝ := max sideM (∑ e, |side e|)
  have sideLe (e : {e // e ∈ part}) : side e ≤ side' := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun e => |side e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)).trans (le_max_right _ _))
  refine ⟨side', fun c follows lists w index sub closed ordinary fits background ι A rooms carries admitted seed lifts seedMarks δ hδ => ?_⟩
  obtain ⟨Hm, commonM, meetsC⟩ := meetsA c (follows.mono (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) ι A rooms carries admitted
  have order : m + 3 ≤ c.taylorOrder := (le_max_left _ _).trans follows.taylor_le
  exact listReply_of_memberReplies (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A
    (fun p => X.atom lists (index p)) (fun p => (closed p).cuts c) seed (fun p => g' (index p)) (solvedGood A₀ branch a δ) rooms order
    (cols := OldSafe a c A) commonM meetsC fun p =>
    reply ⟨index p, sub (mem_range_self p)⟩ c (follows.mono (sideLe _) (jetsLe _)) lists index p rfl closed ordinary fits background ι A rooms
      carries admitted seed lifts seedMarks δ hδ

/-- The estimates of the solved list from those of its members, when the real times of the safe columns of each old answer meet every
safe interval far out on every family of a new request which follows it.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,943–1105`. -/
theorem solvedEstimates_of_members (K : Fin v → MemberKept m v) (shape : ∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q')
    (pays : ∀ e, MemberPays A₀ X V' branch near g' OldSafe e (K e))
    (meets : ∀ B : ℕ, ∃ jets : ℕ, ∀ a : A₀.Answer, A₀.On a univ → (A₀.working a).controls.jetOrder ≤ B →
      (A₀.working a).controls.taylorOrder ≤ B → ∃ side : ℝ, ∀ c : PacketRequest m n k b,
      FollowsControls G near (A₀.working a).controls side jets c → ∀ (ι : Type) (A : ControlledPacketTests F b c ι),
        A.InAngularRooms → V'.carrier.Carries A → ∃ Hm : RateThreshold m, CommonFar A Hm ∧
          ∀ i a', (A.test i).geometry.commonStart < a' → (∀ u ∈ Icc a' (a' + c.safeIntervalLength), Hm.Ready (A.test i).path u) →
            ∃ u ∈ Icc a' (a' + c.safeIntervalLength), u ∈ OldSafe a c A i) :
    SolvedEstimates A₀ X V' branch near g' (KeptItems.ofMembers K) := by
  have within : ∀ e, MemberPaysOn A₀ X V' branch near g' OldSafe e (K e) (fun _ {_ _} _ => True) False := by
    intro e items
    obtain ⟨need, level, powers, holds, pay⟩ := pays e items
    refine ⟨need, level, powers, holds, fun B => ?_⟩
    obtain ⟨jets, ready⟩ := pay B
    refine ⟨jets, fun a on contains jet taylor => ?_⟩
    obtain ⟨side, reply⟩ := ready a on contains jet taylor
    exact ⟨side, fun c follows lists {_} index p atIndex closed ordinary fits back ι A rooms carried _
      seed lifts _ δ positive =>
        reply c follows lists index p atIndex closed ordinary fits back ι A rooms carried seed lifts δ positive⟩
  let selectedEstimates := solvedEstimatesOn_of_members A₀ X V' branch near g' OldSafe K (fun _ {_ _} _ => True) False shape within (by
    intro B
    obtain ⟨jets, ready⟩ := meets B
    refine ⟨jets, fun a on jet taylor => ?_⟩
    obtain ⟨side, read⟩ := ready a on jet taylor
    exact ⟨side, fun c follows ι A rooms carried _ => read c follows ι A rooms carried⟩)
  refine ⟨selectedEstimates.shape, fun items part => ?_⟩
  obtain ⟨need, level, powers, holds, pay⟩ := selectedEstimates.pay items part
  refine ⟨need, level, powers, holds, fun B => ?_⟩
  obtain ⟨jets, ready⟩ := pay B
  refine ⟨jets, fun a on contains jet taylor => ?_⟩
  obtain ⟨side, reply⟩ := ready a on contains jet taylor
  exact ⟨side, fun c follows lists {_} index sub closed ordinary fits back ι A rooms carried seed lifts δ positive =>
    reply c follows lists index sub closed ordinary fits back ι A rooms carried trivial seed lifts
      (fun h => h.elim) δ positive⟩

end Members

#print axioms solvedEstimatesOn_of_members
#print axioms solvedEstimates_of_members

end Hilbert16.CleanRoom.Series
