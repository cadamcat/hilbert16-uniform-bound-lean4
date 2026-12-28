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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedReplies
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The fitted reply for an explicit family of solved atoms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {C' : PacketCore G.Lift F n b} (V' : ServedChart C') (branch : Space (n + k) → Space q)
  (g' : Fin v → PacketRequest m n k b → ℝ)
  (OldSafe : A₀.Answer → ∀ (c : PacketRequest m n k b) {ι : Type}, ControlledPacketTests F b c ι → ι → Set ℝ)

/-- The reply at the exact old and new finite demands of the member.
The chosen depth becomes an input of the later geometric preparation.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,795–812`.
-/
def MemberPaysAtOldControls {OldAnswer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Prop)
    (good : OldAnswer → ℝ → (Bool → Fin m → G.Lift) → Option (Fin m) → Set (Space (n + k)))
    (safe : OldAnswer → ∀ (c : PacketRequest m n k b) {ι : Type}, ControlledPacketTests F b c ι → ι → Set ℝ)
    (atoms : (Fin v → ItemDomainLists m n b) → Fin v → FrameAtom C')
    (e : Fin v) (window : PacketRequest m n k b → ℝ)
    (items : Fin v → PacketRequest m n k b)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (d : ℕ)
    (rooms : PacketRequest m n k b → ℕ → ℕ → OldAnswer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → OldAnswer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → OldAnswer → PacketRequest m n k b → Prop)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → OldAnswer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop) (bandFloor : Option ℝ := none) : Prop :=
  ∀ (B : ℕ) (a : OldAnswer), oldOn a → Contains (oldWorking a) need univ level powers →
    (oldWorking a).controls.jetOrder ≤ B → (oldWorking a).controls.taylorOrder ≤ B →
    ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G (rooms (items e) d B a) (oldWorking a).controls side
      (max (orders (items e) d B a) (m + 6)) c → settled (items e) d B a c →
      ∀ (lists : Fin v → ItemDomainLists m n b) {w : ℕ} (index : Fin (w + 1) → Fin v) (p : Fin (w + 1)), index p = e →
      ∀ (closed : ∀ p, ClosedItems (atoms lists (index p)).core (items (index p)))
        (_ : ∀ p, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (atoms lists (index p)).core.ordinaryDomain)
        (_ : ∀ p, OrdinaryRoomFits (atoms lists (index p)).core (PacketRequest.empty c.ordinary)
          { c.withItems (items (index p)) with ordinaryDomainRequirements := [] })
        (_ : ∀ p, BackgroundRoomFits (atoms lists (index p)).core (PacketRequest.empty c.ordinary)
            (c.withItems (items (index p)))) (ι : Type)
        (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted (items e) d B a A →
        ∀ seed : ∀ p i, PacketFlagEvaluation (atoms lists (index p)).core ((A.withItems (items (index p))).test i),
          (∀ p p' i, (seed p i).lift = (seed p' i).lift) →
          (marked → ∀ p i, (seed p i).lift = V'.mark (A.test i).path.freeLog) → ∀ δ : ℝ, 0 < δ →
          match bandFloor with
          | none =>
            MemberReplyWithin (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A
              (fun p => atoms lists (index p)) (fun p => (closed p).cuts c) seed (fun p => g' (index p))
              (good a δ) (safe a c A) (window c) p
          | some floor =>
            MemberReplyWithinWithPrecisions (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A
              (fun p => atoms lists (index p)) (fun p => (closed p).cuts c) seed (fun p => g' (index p))
              (good a δ) (safe a c A) (window c) floor p

/-- The reply at the exact old and new finite demands of the member.
The chosen depth becomes an input of the later geometric preparation.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,795–812`.
-/
def MemberPaysAtControlsFor (atoms : (Fin v → ItemDomainLists m n b) → Fin v → FrameAtom C')
    (e : Fin v) (window : PacketRequest m n k b → ℝ)
    (items : Fin v → PacketRequest m n k b)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (d : ℕ)
    (rooms : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop) : Prop :=
  ∀ (B : ℕ) (a : A₀.Answer), A₀.On a univ → Contains (A₀.working a) need univ level powers →
    (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
    ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G (rooms (items e) d B a) (A₀.working a).controls side
      (max (orders (items e) d B a) (m + 6)) c → settled (items e) d B a c →
      ∀ (lists : Fin v → ItemDomainLists m n b) {w : ℕ} (index : Fin (w + 1) → Fin v) (p : Fin (w + 1)), index p = e →
      ∀ (closed : ∀ p, ClosedItems (atoms lists (index p)).core (items (index p)))
        (_ : ∀ p, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (atoms lists (index p)).core.ordinaryDomain)
        (_ : ∀ p, OrdinaryRoomFits (atoms lists (index p)).core (PacketRequest.empty c.ordinary)
          { c.withItems (items (index p)) with ordinaryDomainRequirements := [] })
        (_ : ∀ p, BackgroundRoomFits (atoms lists (index p)).core (PacketRequest.empty c.ordinary)
            (c.withItems (items (index p)))) (ι : Type)
        (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted (items e) d B a A →
        ∀ seed : ∀ p i, PacketFlagEvaluation (atoms lists (index p)).core ((A.withItems (items (index p))).test i),
          (∀ p p' i, (seed p i).lift = (seed p' i).lift) →
          (marked → ∀ p i, (seed p i).lift = V'.mark (A.test i).path.freeLog) → ∀ δ : ℝ, 0 < δ →
          MemberReplyWithin (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A (fun p => atoms lists (index p))
            (fun p => (closed p).cuts c) seed (fun p => g' (index p)) (solvedGood A₀ branch a δ) (OldSafe a c A) (window c) p

/-- At each selected old answer, a fitted member uses the ordinary room
and jet order chosen for that finite calculation. Its old items and
needed sheet depth are fixed before that answer.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,795–812`. -/
def MemberPaysOnWithControlsFor (atoms : (Fin v → ItemDomainLists m n b) → Fin v → FrameAtom C')
    (e : Fin v) (K : MemberKept m v) (window : PacketRequest m n k b → ℝ)
    (rooms : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) (marked : Prop) : Prop :=
  ∀ items : Fin v → PacketRequest m n k b, ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (d : ℕ), (∀ x, K.Holds (items e) x (need x)) ∧

    MemberPaysAtControlsFor (G := G) A₀ V' branch g' OldSafe atoms e window items need level powers d rooms orders settled Admitted marked

end Hilbert16.CleanRoom.Series
