import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledFixedMarkedRead
/-! # The initial chart induction at a measured positive scalar -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Route LaterWordsDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}

/-- The selected scalar uses the same first answers for its datum and
its list. Its marked read includes the native histories on every
retained word, even if a negative child must be removed.
Source: `04-calculus.tex:95–127,223–241,494–537,662–673,1107–1144`. -/
theorem MeasuredSweptList.sourcedScalarInduction
    (law : MeasuredSweptList V near order (fun _ : Fin 1 => FrameAtom.context C))
    (positive : C.tree.array.IsPositive) :
    Nonempty (ScheduledSourcedChart V (fun _ => near) order (fun _ : Fin 1 => FrameAtom.context C)) := by
  obtain ⟨G, shape, answers, short, initial, later⟩ := law.selected
  obtain ⟨regime⟩ := law.regime
  obtain ⟨depth, windows⟩ := law.common
  obtain ⟨D, S, frame, level, growth, marked, pays, chosen, classes, half, rate, joinless, width, _, _, calibrated, _⟩ :=
    law.finite.markedRead_of_commonRoom answers shape short law.finite.service law.one regime
      (fun _ Q _ _ _ => ⟨depth, _, windows V.power V.room le_rfl Q⟩) (law.backgroundJets V.order) 0 positive
  let selected := SelectedPreparedList.ofUnreserved law.finite law.windows shape answers short
  have controls := answers.announces_of_measuredClasses law.finite law.windows shape short initial later
  have sources := (ReserveDraft.ListAnswers.withPreparedReply answers).localSources shape regime order
    (law.finite.coherent 0) law.finite.service (fun _ Q _ _ _ => ⟨depth, _, windows V.power V.room le_rfl Q⟩) (law.backgroundJets V.order)
  refine ⟨⟨⟨selected.scheduledLaw controls, fun _ => subset_rfl, ⟨0, rfl⟩,
    D, frame.carrier, level, frame.receipts, frame.continued, rate, classes,
    ⟨S, marked.2.2.2.2.2.2.1, half⟩, G, shape, selected.scheduledAnswers,
    ⟨short.fits, short.orders, selected.short.reply⟩, controls, fun _ => D, fun _ => level,
    ?_, ?_, fun _ => S, fun _ => marked.2.2.2.2.2.2.1, fun _ => marked.2.2.2.2.1,
    fun _ _ => Or.inr (Or.inl marked)⟩, ?_, ?_, answers.uniformFloors initial later, fun _ => width,
    fun _ => calibrated, fun _ => frame.carrier, fun _ => frame.receipts,
    fun _ _ => marked.2.2.2.2.2.1⟩⟩
  · intro e
    rw [Subsingleton.elim e 0]
    exact growth
  · intro R
    obtain ⟨a, on, same⟩ := chosen R
    let W := (D.plan R).working
    have unchanged (Q : PacketRequest m n k b) : Q = Q.withRoom Q.ordinary := by cases Q; rfl
    exact ⟨a, W, W.ordinary, on, same, subset_rfl, subset_rfl, pays R, fun _ => unchanged W⟩

  · intro e
    rw [Subsingleton.elim e 0]
    exact sources
  · intro e
    rw [Subsingleton.elim e 0]
    exact joinless

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Initial

open Hilbert16.OneRateLayers Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData

variable {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {free : Set (Space k)}
  {hm : 0 < m} {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "base" => initialChartCore D hm E free opened inside
local notation "atoms" => (fun _ : Fin 1 => FrameAtom.context base)

end Initial

end Hilbert16.CleanRoom.Route
