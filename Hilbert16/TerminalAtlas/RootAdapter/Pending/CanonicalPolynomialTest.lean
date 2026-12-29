import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalRebuildOnSlice
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Tools.PassivePolynomialLateral
/-! # A test of the rebuilt polynomial

A rebuilt polynomial uses the rebuilt members of the original occurrence
tree. Its terminal comparison comes from those members and its selected
histories are on the rebuilt polynomial's own datum.
Source: `04-calculus.tex:245–313,1107–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Refinement

variable {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- The actual polynomial reads its frame's logarithms and background
atlas at the same real marks. -/
theorem _root_.Hilbert16.CleanRoom.RootFrame.framePoly {Tag : Type} {K : PacketCore Tag F n b}
    (frame : RootFrame C K) (X : PacketTuple K s) (p : PacketPolynomial s) : RootFrame C (framePolyAtom X p).core := by
  obtain ⟨tag, E, reg, log, atlas, marks⟩ := frame
  exact ⟨tag, E, reg, log, atlas, fun x hx => marks x (polyRealDomain_subset X hx)⟩

/-- Rebuild a polynomial from its retested operands. Internal nodes need
only their old cores and occurrence trees.
Source: `04-calculus.tex:245–313,1107–1137`. -/
theorem rebuild_framePoly_from_retested_members
    {oldCore : PacketCore (FlagLift F) F n b} (p : PacketPolynomial s) (Y : PacketTuple L s)
    (fs : Fin s → RootExpression C) (gs : Fin s → RootExpression D)
    (old : Occurrences (FlagLift F) (.polynomial p fs))
    (realizes : RealizesAt (.polynomial p fs) old oldCore)
    (new : ∀ i, Occurrences (FlagLift S.signature) (gs i))
    (base : ordinary S S.flag.ordinaryLimit = b)
    (children : ∀ i, Joint.rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free)
      (fun _ _ => none) (fs i) (old.1 i) (old.2 i) (Y.core i) ⟨gs i, new i⟩)
    (terminal : ∀ i, Terminal S (old.1 i).toPacketAtlas (Y.core i).toPacketAtlas)
    (realizesNew : ∀ i, RealizesAt (gs i) (new i) (Y.core i))
    (realNew : ∀ i x, x ∈ (Y.core i).realDomain → (Y.core i).realFunction x = ((gs i).eval x : ℂ))
    (projectNew : ∀ i x, x ∈ (Y.core i).realDomain →
      (Y.core i).realFunction x = ((fs i).eval (project S free x) : ℂ)) :
    let K := (framePolyAtom Y p).core
    let result : Presented (FlagLift S.signature) D := ⟨.polynomial p gs, ⟨Y.core, new⟩⟩
    Joint.rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) (fun _ _ => none)
      (.polynomial p fs) oldCore old K result ∧
    RealizesAt result.1 result.2 K ∧ Terminal S oldCore.toPacketAtlas K.toPacketAtlas ∧
    ∀ x ∈ K.realDomain, project S free x ∈ oldCore.realDomain →
      K.realFunction x = oldCore.realFunction (project S free x) := by
  intro K result
  have built : RootExpression.joint p Y.core K := polynomial_joint Y p
  refine ⟨⟨Y.core, gs, new, rfl, built, together_of_framePolyAtom Y p, fun i => ⟨children i, projectNew i⟩⟩,
    ⟨built, fun i => ⟨realizesNew i, realNew i⟩⟩,
    terminal_of_joint_polynomials p base terminal realizes.1 built, ?_⟩
  intro x hx oldRoom
  rw [built.2.2.1 x hx, realizes.1.2.2.1 _ oldRoom]
  exact congrArg p.eval (funext fun i => (projectNew i x (built.1 i hx)).trans
    ((realizes.2 i).2 _ (realizes.1.1 i oldRoom)).symm)

/-- Assemble a polynomial's rebuild, terminal comparison and real
projection using the exact occurrence tree of the old scalar. -/
theorem retest_framePoly_of_children (p : PacketPolynomial s) (Y : PacketTuple L s)
    (fs : Fin s → RootExpression C) (gs : Fin s → RootExpression D)
    (old : Occurrences (FlagLift F) (.polynomial p fs))
    (realizes : RealizesAt (.polynomial p fs) old P.core)
    (new : ∀ i, Occurrences (FlagLift S.signature) (gs i))
    (base : ordinary S S.flag.ordinaryLimit = b)
    (children : ∀ i, Joint.rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free)
      (fun _ _ => none) (fs i) (old.1 i) (old.2 i) (Y.core i) ⟨gs i, new i⟩)
    (terminal : ∀ i, Terminal S (old.1 i).toPacketAtlas (Y.core i).toPacketAtlas)
    (realizesNew : ∀ i, RealizesAt (gs i) (new i) (Y.core i))
    (realNew : ∀ i x, x ∈ (Y.core i).realDomain → (Y.core i).realFunction x = ((gs i).eval x : ℂ))
    (projectNew : ∀ i x, x ∈ (Y.core i).realDomain →
      (Y.core i).realFunction x = ((fs i).eval (project S free x) : ℂ)) :
    let K := (framePolyAtom Y p).core
    let result : Presented (FlagLift S.signature) D := ⟨.polynomial p gs, ⟨Y.core,new⟩⟩
    Joint.rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) (fun _ _ => none)
      (.polynomial p fs) P.core old K result ∧
    RealizesAt result.1 result.2 K ∧ Terminal S P.core.toPacketAtlas K.toPacketAtlas ∧
    ∀ x ∈ K.realDomain, project S free x ∈ P.core.realDomain →
      K.realFunction x = (P.value (project S free x) : ℂ) := by
  intro K result
  obtain ⟨rebuilt, actual, descent, value⟩ :=
    rebuild_framePoly_from_retested_members p Y fs gs old realizes new base children terminal realizesNew realNew projectNew
  refine ⟨rebuilt, actual, descent, fun x hx oldRoom => (value x hx oldRoom).trans ?_⟩
  exact (P.core.realFunction_identity _ oldRoom).symm.trans (P.actual _ oldRoom)

end Hilbert16.CleanRoom.Joint
