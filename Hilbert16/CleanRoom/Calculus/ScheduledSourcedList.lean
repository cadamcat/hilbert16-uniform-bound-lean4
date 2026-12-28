import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The source record on the actual chart of an evaluated list

Select the visible occurrences after the entire calculation. They
are all read at the same admitted power, ordinary windows and
coherence order as the evaluation cut.
Source: `04-calculus.tex:197–241,663–694,927–939,1068–1087`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.PacketFormula

variable {Tag : Type} {m n k v s d t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {V : ServedChart C} {U : ServedChart D}
  {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {X X' : Fin s → PacketCore Tag F n b}

def ScheduledSourcedOn (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ)
    (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (count : ℕ) (members : Fin count → FrameAtom C) (index : Fin s → Fin count),
    (∀ i, (members (index i)).core = X i) ∧ Nonempty (ScheduledSourcedChart V near order members)

theorem ScheduledSourcedOn.listed (input : ScheduledSourcedOn V near order X) :
    ScheduledPreparedListedOn V near order X := by
  obtain ⟨count, members, index, same, ⟨H⟩⟩ := input
  exact ⟨count, members, index, same, H.covers, H.law⟩

theorem ScheduledSourcedOn.select (input : ScheduledSourcedOn V near order X) (pick : Fin v → Fin s) :
    ScheduledSourcedOn V near order (fun i => X (pick i)) := by
  obtain ⟨count, members, index, same, H⟩ := input
  exact ⟨count, members, index ∘ pick, fun i => same (pick i), H⟩

theorem ScheduledSourcedOn.congr (input : ScheduledSourcedOn V near order X)
    (frame : C = D) (chart : HEq V U) (same : X = X') : ScheduledSourcedOn U near order X' := by
  subst D X'
  cases chart
  exact input

variable {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {chart : ServedChart (Y 0).core} {fs : Fin t → PacketFormula (d + 1) n m k}

def ScheduledPreparedEvaluationCut.Sourced (cut : ScheduledPreparedEvaluationCut (Y := Y) chart order fs B) : Prop :=
  ScheduledSourcedOn ((chart.restrict cut.evaluation.context).atPower cut.power cut.lower cut.upper)
    cut.near order (fun i => (cut.evaluation.fields i).core)

#print axioms ScheduledSourcedOn.listed
#print axioms ScheduledSourcedOn.select
#print axioms ScheduledSourcedOn.congr

end Hilbert16.CleanRoom.Route
