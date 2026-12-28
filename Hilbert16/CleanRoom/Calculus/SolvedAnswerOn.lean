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
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The solved answer on a prepared reading family

The chosen old answer pays the new finite items before a family is
admitted to the request. The reply uses the same canonical cuts on
its literal reading family.
Source: `03-separation.tex:91–112,1107–1115`; `04-calculus.tex:34–77,280–313`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

section Answer

variable (g' : Fin v → PacketRequest m n k b → ℝ) (lists : Fin v → ItemDomainLists m n b) (near : Set (ComplexSpace n))
  (kept : KeptItems m v)

/-- At the selected answer, reply on the families admitted to its
working request. The old answer, working items, cuts and ordinary
fit are chosen before the family. -/
structure SolvedAnswerOn
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop) extends
      SolvedAnswerPlan A₀ X lists near kept where
  reply : ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (sub : range index ⊆ part) (ι : Type)
    (A : ControlledPacketTests F b working.controls ι), A.InAngularRooms → V'.carrier.Carries A → Admitted old A →
    ∀ seed : ∀ e i, PacketFlagEvaluation (X.atom lists (index e)).core ((A.withItems (working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply (working.select index) A (fun e => X.atom lists (index e))
        (fun e => (closed (index e) (sub (mem_range_self e))).cuts working.controls) seed (fun e => g' (index e))
        (solvedGood A₀ branch old δ)

end Answer

/-- The selected old answer determines the new request and its
reply on the admitted families, with the exact selected parts and
their canonical cuts. -/
theorem exists_solvedAnswerOn {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (Admitted : A₀.Answer → {c : PacketRequest m n k b} → {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (estimates : SolvedEstimatesOn A₀ X V' branch near g' kept Admitted False) (lists : Fin v → ItemDomainLists m n b)
    (background : ∀ (e : Fin v) (c Wi : PacketRequest m n k b),
      OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
        { c.withItems Wi with ordinaryDomainRequirements := [] } →
      BackgroundRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary) (c.withItems Wi))
    (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)) :
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ), (∀ x, kept.Holds items part x (need x)) ∧
      ∀ B : ℕ, ∃ jets : ℕ, ∀ a₀ : A₀.Answer, A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
        (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
        ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side jets c →
          ∀ (closed : ∀ e ∈ part, ClosedItems (X.atom lists e).core (items e))
            (_ : ∀ e ∈ part, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (X.atom lists e).core.ordinaryDomain)
            (_ : ∀ e ∈ part, OrdinaryRoomFits (X.atom lists e).core (PacketRequest.empty c.ordinary)
              { c.withItems (items e) with ordinaryDomainRequirements := [] })
            (_ : ∀ e ∈ part, RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
            (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
            (_ : ∀ x I, kept.Asked items part x I → I.In ((A₀.working a₀).items x)),
          ∃ a : SolvedAnswerOn A₀ X V' branch g' lists near kept Admitted, a.old = a₀ ∧ a.working = ⟨c, items⟩ ∧ a.part = part := by
  obtain ⟨need, level, powers, holds, pay⟩ := estimates.pay items part
  refine ⟨need, level, powers, holds, fun B => ?_⟩
  obtain ⟨jets, payB⟩ := pay B
  refine ⟨jets, fun a₀ on contains orderJ orderT => ?_⟩
  obtain ⟨side, reply⟩ := payB a₀ on contains orderJ orderT
  refine ⟨side, fun c follows closed ordinary fits roomIn onU joins asked => ⟨
    { old := a₀
      on := onU
      working := ⟨c, items⟩
      part := part
      closed := closed
      ordinary := ordinary
      fits := fits
      roomIn := roomIn
      side := side
      jets := jets
      follows := follows
      joins := joins
      asked := asked
      reply := fun index sub ι A rooms carries admitted seed lifts δ hδ => reply c follows lists index sub
        (fun e => closed (index e) (sub (mem_range_self e))) (fun e => ordinary (index e) (sub (mem_range_self e)))
        (fun e => fits (index e) (sub (mem_range_self e)))
        (fun e => background (index e) c (items (index e)) (fits (index e) (sub (mem_range_self e)))) ι A rooms carries admitted seed lifts (fun h => h.elim) δ hδ }, rfl, rfl, rfl⟩⟩

#print axioms exists_solvedAnswerOn

end Hilbert16.CleanRoom.Series
