import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-! # Held items of the three-branch preparation of a map extension

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The map preparation of the request with the raised side weight keeps the
held items and their entering prefixes. Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:141–158,280–304. -/
theorem raisedPreparation_keepsHeld (C : PacketCore Tag F n b) {P Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap P Q) (G : PacketRequest m n k b → ℝ) :
    PreparationKeepsHeld C (fun R => M.prepare (M.raised G R)) :=
  fun zeros kept => M.prepare_held (zeros.of_core P)
    ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations,
      kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩

/-- The old preparation, the raised map preparation and the old preparation of
that request together keep the held items and their entering prefixes.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–313. -/
theorem extensionPreparation_keepsHeld {C P Q : PacketCore Tag F n b}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (law : PreparationKeepsHeld C prepare) (joins : PreparationKeepsJoins prepare)
    (M : PreparedPacketEvaluationMap P Q) (G : PacketRequest m n k b → ℝ) :
    PreparationKeepsHeld C (fun R => OwningSymbols.unionReq
      (OwningSymbols.unionReq (prepare R) (M.prepare (M.raised G R)))
      (prepare (M.prepare (M.raised G R)))) := by
  have mapLaw : PreparationKeepsHeld C (fun R => M.prepare (M.raised G R)) :=
    fun zeros kept => raisedPreparation_keepsHeld C M G zeros kept
  have mapJoins (R : PacketRequest m n k b) :
      (M.prepare (M.raised G R)).retainedJoins = R.retainedJoins :=
    (M.controlsSame (M.raised G R)).retainedJoins
  have mapWords : PreparationReadsWords (fun R => M.prepare (M.raised G R)) := by
    intro R U subset
    change (M.prepare (M.raised G R)).derivatives ⊆ (M.prepare (M.raised G U)).derivatives
    rw [(M.controlsSame (M.raised G R)).derivatives, (M.controlsSame (M.raised G U)).derivatives]
    exact subset
  have mapRefines (R : PacketRequest m n k b) : R.Refines (M.prepare (M.raised G R)) :=
    (R.growthExtension_raiseSideWeight _).refines.trans (M.refines _)
  have composite : PreparationKeepsHeld C (fun R => prepare (M.prepare (M.raised G R))) :=
    fun zeros kept => PreparationKeepsHeld.comp law mapLaw mapRefines mapWords mapJoins zeros kept
  have pairJoins (R : PacketRequest m n k b) :
      (OwningSymbols.unionReq (prepare R) (M.prepare (M.raised G R))).retainedJoins =
        R.retainedJoins := by
    classical
    change (prepare R).retainedJoins ∪ (M.prepare (M.raised G R)).retainedJoins = R.retainedJoins
    rw [(joins R).1, mapJoins, Finset.union_self]
  intro L R zeros kept
  exact PreparationKeepsHeld.unionReq
    (PreparationKeepsHeld.unionReq law mapLaw (fun R => (joins R).1) mapJoins) composite
    pairJoins (fun R => (joins _).1.trans (mapJoins R)) zeros kept

#print axioms extensionPreparation_keepsHeld

end Hilbert16.FrameMaps
