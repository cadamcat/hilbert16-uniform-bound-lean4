import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedAnswers
import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.FormationPreparedList
import Hilbert16.CleanRoom.Calculus.FormationPreparedOperations
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecut
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
/-! # Formation at the selected occurrences of a prepared record -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ListRule

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {X : Fin (s + 1) → PacketCore Tag F n b}

/-- Choose the occurrences, chart and prepared answers of one recorded
frame for a formation operation. Source: `04-calculus.tex:34–77,223–241`. -/
structure FormationInput (LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (X : Fin (s + 1) → PacketCore Tag F n b) where
  count : ℕ
  members : Fin count → FrameAtom (X 0)
  index : Fin (s + 1) → Fin count
  member_eq : ∀ i, (members (index i)).core = X i
  rooms : ∀ i, (X 0).realDomain ⊆ (members i).core.realDomain
  chart : ServedChart (X 0)
  near : ℕ → Set (ComplexSpace n)
  order : ℕ
  regime : PacketRegimeWitness (X 0)
  law : PreparedFiniteListLaw LaterAsk chart near order members
  growth : Fin count → PacketRequest m n k b → ℝ
  shape : ∀ e P Q, P.SameGrowthShape Q → growth e P = growth e Q
  answers : PreparedListAnswers chart members growth LaterAsk
  short : answers.ShortWindows

/-- A recorded input supplies the actual old list and its exact short
reply. The visible occurrences may repeat. -/
theorem PreparedRecorded.exists_formationInput (old : PreparedRecorded LaterAsk (X 0) X) :
    Nonempty (FormationInput LaterAsk X) := by
  obtain ⟨count, members, index, same, room, ⟨chart, near, order, law, ⟨regime⟩, _, _⟩⟩ := old.law
  obtain ⟨growth, shape, answers, short⟩ := law.answered
  exact ⟨⟨count, members, index, same, room, chart, near, order, regime, law, growth, shape, answers, short⟩⟩

/-- The chart's formed list, read at the same answer whose member datum
plans supply its joint response, records the old visible occurrences
and the appended member. Source: `04-calculus.tex:42–77,223–241,409–429`. -/
theorem FormationInput.recordAppend (input : FormationInput LaterAsk X) (out : FrameAtom (X 0))
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    {growth : Fin (input.count + 1) → PacketRequest m n k b → ℝ}
    (formed : PreparedFiniteListLaw LaterAsk input.chart input.near input.order (Fin.snoc input.members out))
    (answers : PreparedListAnswers input.chart (Fin.snoc input.members out) growth LaterAsk)
    (shape : ∀ e P Q, P.SameGrowthShape Q → growth e P = growth e Q)
    (plans : PreparedMemberDatumPlans answers (input.index 0).castSucc) :
    PreparedRecorded LaterAsk (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) :=
  preparedRecorded_of_formation_plans out input.index input.member_eq input.rooms inside input.regime regime
    formed answers shape plans

/-- The selected old occurrences and the new final member on the common recut. -/
abbrev RecutFormation (LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (out : FrameAtom (X 0)) (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain) : Prop :=
  PreparedRecorded LaterAsk (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
    (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
      Fin (s + 1 + 1) → PacketCore Tag F n b)

/-- Read the new listed law and the joint datum plans on the same
formed answers. Source: `04-calculus.tex:42–77,223–241,409–429`. -/
theorem FormationInput.recordFromChart (input : FormationInput LaterAsk X) (out : FrameAtom (X 0))
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    {growth : PacketRequest m n k b → ℝ}
    (rule : ListRule input.chart input.members input.growth out growth) (pulls : FormationPulls rule input.answers)
    (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q)
    (formed : PreparedFiniteListLaw LaterAsk input.chart input.near input.order (Fin.snoc input.members out))
    (plans : PreparedMemberDatumPlans
      (rule.formationAnswers finSuccEquivLast input.short finSuccEquivLast.injective pulls)
      (input.index 0).castSucc) : RecutFormation LaterAsk out inside := by
  let answers := rule.formationAnswers finSuccEquivLast input.short finSuccEquivLast.injective pulls
  have shaped (e : Fin (input.count + 1)) (P Q : PacketRequest m n k b) (same : P.SameGrowthShape Q) :
      extendedGrowth input.growth growth (finSuccEquivLast e) P =
        extendedGrowth input.growth growth (finSuccEquivLast e) Q := by
    rcases finSuccEquivLast e with _ | x
    · exact shape P Q same
    · exact input.shape x P Q same
  have sameList : Fin.snoc (α := fun _ => FrameAtom (X 0)) input.members out =
      fun e => extendedList input.members out (finSuccEquivLast e) := by
    funext e
    refine Fin.lastCases ?_ (fun x => ?_) e
    · rw [Fin.snoc_last, finSuccEquivLast_last]
      rfl
    · rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]
      rfl
  have joint := answers.jointLaw_of_memberDatumPlans shaped (input.index 0).castSucc plans
  rw [← sameList] at joint
  have atFrame : (Fin.snoc (α := fun _ => FrameAtom (X 0)) input.members out (input.index 0).castSucc).core = X 0 := by
    rw [Fin.snoc_castSucc, input.member_eq]
  exact preparedRecorded_of_append_selected out input.index input.member_eq input.rooms inside regime
    ⟨input.chart, input.near, input.order, formed, ⟨input.regime⟩, (input.index 0).castSucc, atFrame⟩ joint

/-- Apply a formation rule to the recorded choices. The member datum
plans belong to the exact answers formed by the rule. Source:
`04-calculus.tex:42–77,185–241,291–313,409–429`. -/
theorem FormationInput.recordFormation (input : FormationInput LaterAsk X) (out : FrameAtom (X 0))
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    {growth : PacketRequest m n k b → ℝ}
    (rule : ListRule input.chart input.members input.growth out growth) (pulls : FormationPulls rule input.answers)
    (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q)
    (marks : TerminalMarksFree out.core.toPacketAtlas)
    (germs : ∀ sign j t t' y, FrameAt (X 0) sign j t y →
      (∀ x, SameGerms (input.members x).core sign j t t' y) → SameGerms out.core sign j t t' y)
    (coherent : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest out.core R,
      PacketCoherence out.core input.order plan)
    (contained : out.core.realDomain ⊆ (X 0).realDomain) (pruned : ZeroPrefixPruned out.core)
    (plans : PreparedMemberDatumPlans
      (rule.formationAnswers finSuccEquivLast input.short finSuccEquivLast.injective pulls)
      (input.index 0).castSucc) :
    PreparedRecorded LaterAsk (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) := by
  exact input.recordFromChart out inside regime rule pulls shape
    (input.law.appendFormation input.answers input.short rule pulls input.shape shape marks germs coherent contained pruned)
    plans

#print axioms PreparedRecorded.exists_formationInput
#print axioms FormationInput.recordAppend
#print axioms FormationInput.recordFromChart
#print axioms FormationInput.recordFormation

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
