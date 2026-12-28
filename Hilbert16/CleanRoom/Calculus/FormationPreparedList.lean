import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationLaterAsk
import Hilbert16.CleanRoom.Calculus.FormationLaterSelection
import Hilbert16.CleanRoom.Calculus.FormationPreparedAnswers
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.FormationPreparedSelection
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
/-! # Append a formed packet to a reserved finite list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ListRule

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C} {Z : FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {g : PacketRequest m n k b → ℝ}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

/-- The guarded continuation premise for the exact appended occurrences.
Each ask is pulled in the chosen fitted operand room. -/
abbrev FormationPulls (rule : ListRule V Y G Z g) (S : PreparedListAnswers V Y G LaterAsk) : Prop :=
  ∀ (A : FormationAnswer S (v + 1)) (P : Set (Fin (v + 1))) (R : ListRequest m n k (v + 1) b)
    (active : P.Nonempty) (on : rule.FormationOn finSuccEquivLast A P)
    (advance : ∀ e ∈ P, LaterRequestExtension (A.working.member e) (R.member e)),
      rule.PreservesLaterAsk LaterAsk finSuccEquivLast (S.working A.inner) A.items P R
        (rule.formationLaterRoom finSuccEquivLast finSuccEquivLast.injective active on advance).val

/-- The prepared list law passes to the appended member, with its
literal replies and short windows on the selected operand answers.
Source: `03-separation.tex:78–112,132–205`; `04-calculus.tex:34–77,185–241,291–313,409–429`. -/
theorem PreparedFiniteListLaw.appendFormation (law : PreparedFiniteListLaw LaterAsk V near order Y)
    (S : PreparedListAnswers V Y G LaterAsk) (short : S.ShortWindows) (rule : ListRule V Y G Z g)
    (pulls : FormationPulls rule S) (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (shaped : ∀ P Q, P.SameGrowthShape Q → g P = g Q)
    (marks : TerminalMarksFree Z.core.toPacketAtlas)
    (germs : ∀ sign j t t' y, FrameAt C sign j t y → (∀ x, SameGerms (Y x).core sign j t t' y) →
      SameGerms Z.core sign j t t' y)
    (coherent : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Z.core R, PacketCoherence Z.core order plan)
    (inside : Z.core.realDomain ⊆ C.realDomain) (pruned : ZeroPrefixPruned Z.core) :
    PreparedFiniteListLaw LaterAsk V near order (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := by
  have same : (Fin.snoc (α := fun _ => FrameAtom C) Y Z) = fun e => extendedList Y Z (finSuccEquivLast e) := by
    funext e
    refine Fin.lastCases ?_ (fun x => ?_) e
    · rw [Fin.snoc_last, finSuccEquivLast_last]
      rfl
    · rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]
      rfl
  rw [same]
  refine ⟨law.service, law.background_marks, fun e => ?_, ⟨law.reads.1, fun e => ?_⟩, fun e plan => ?_,
    ⟨fun e => extendedGrowth G g (finSuccEquivLast e), fun e P Q alike => ?_,
      rule.formationAnswers finSuccEquivLast short finSuccEquivLast.injective pulls,
      rule.formationAnswers_shortWindows finSuccEquivLast short finSuccEquivLast.injective pulls⟩,
    fun e => ?_, fun e => ?_⟩
  · rcases finSuccEquivLast e with _ | x
    · exact marks
    · exact law.marks x
  · rcases finSuccEquivLast e with _ | x
    · exact ReadsAtMarks.of_members law.reads.2 germs
    · exact law.reads.2 x
  · have each : ∀ (q : Option (Fin v)) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (extendedList Y Z q).core R),
        PacketCoherence (extendedList Y Z q).core order plan := by
      rintro (_ | x) plan
      · exact coherent plan
      · exact law.coherent x plan
    exact each _ plan
  · have each : ∀ q : Option (Fin v), extendedGrowth G g q P = extendedGrowth G g q Q := by
      rintro (_ | x)
      · exact shaped P Q alike
      · exact shape x P Q alike
    exact each _
  · rcases finSuccEquivLast e with _ | x
    · exact inside
    · exact law.inside x
  · rcases finSuccEquivLast e with _ | x
    · exact pruned
    · exact law.zero_pruned x

/-- Append a scalar whose estimates come from one selected operand. -/
theorem PreparedFiniteListLaw.appendFormationOperand (law : PreparedFiniteListLaw LaterAsk V near order Y)
    (S : PreparedListAnswers V Y G LaterAsk) (short : S.ShortWindows)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) {x : Fin v}
    (map : OperandMap (Y x) Z) (pulls : FormationPulls (map.rule G (shape x)) S)
    (marks : TerminalMarksFree Z.core.toPacketAtlas)
    (germs : ∀ sign j t t' y, FrameAt C sign j t y → SameGerms (Y x).core sign j t t' y → SameGerms Z.core sign j t t' y)
    (injective : Function.Injective Z.core.primitiveLift) (inside : Z.core.realDomain ⊆ (Y x).core.realDomain)
    (pruned : ZeroPrefixPruned Z.core) :
    PreparedFiniteListLaw LaterAsk V near order (Fin.snoc (α := fun _ => FrameAtom C) Y Z) :=
  law.appendFormation S short (map.rule G (shape x)) pulls shape (map.growth_sameShape (shape x)) marks
    (fun sign j t t' y frame h => germs sign j t t' y frame (h x))
    (coherence_of_injective_lift Z.core injective) (inside.trans (law.inside x)) pruned

#print axioms PreparedFiniteListLaw.appendFormation
#print axioms PreparedFiniteListLaw.appendFormationOperand

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
