import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLeaves
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.ScheduledAppendChart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
/-! # The marks and coherence order of a regular analytic operation

Each raw germ of the output is fixed by the germs of the selected
operands and the frame. Use these occurrences in their given order,
allowing repetitions, and keep the original real product.
Source: `04-calculus.tex:197–241,407–432,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)
open Hilbert16.CleanRoom.PositiveAnalytic

variable {Tag : Type} {m n k v s r : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

theorem analyticAtomOn
    (law : ScheduledPreparedFiniteListLaw V near order Y)
    (c : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (free : rm.free = C.freeDomain) (ordinary : rm.ordinary = C.ordinaryDomain)
    (isContext : (Y c).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e) :
    ScheduledAtomOn V order (analyticAtom H rm free) := by
  have marks (i : Fin s) : TerminalMarksFree (T.core i).toPacketAtlas :=
    isInput i ▸ law.marks (input i)
  refine ⟨?_, analytic_terminalMarksFree H rm marks, ?_, ?_, analytic_zeroPrefixPruned H rm⟩
  · change productSet rm.ordinary rm.free = C.realDomain
    rw [ordinary, free]
    exact Set.ext fun x => (C.real_domain_product x).symm
  · exact ReadsAtMarks.of_members law.reads.2 fun sign j t t' y frame germs =>
      analytic_germs H rm sign j t t' y frame (isContext ▸ germs c) fun i => isInput i ▸ germs (input i)
  · exact fun plan => coherence_of_injective_lift (core H rm) Function.injective_id plan

theorem ScheduledSourcedChart.selectedAppend {Z : FrameAtom C}
    (H : ScheduledSourcedChart V near order (Fin.snoc Y Z))
    (index : Fin r → Fin v) :
    ScheduledSourcedOn V near order (Fin.snoc (fun e => (Y (index e)).core) Z.core) := by
  let visible : Fin (r + 1) → Fin (v + 1) := Fin.snoc (fun i => (index i).castSucc) (Fin.last v)
  refine ⟨v + 1, Fin.snoc Y Z, visible, ?_, ⟨H⟩⟩
  intro e
  induction e using Fin.lastCases with
  | last => simp only [visible, Fin.snoc_last]
  | cast i => simp only [visible, Fin.snoc_castSucc]

#print axioms analyticAtomOn
#print axioms ScheduledSourcedChart.selectedAppend

end Hilbert16.CleanRoom.Route
