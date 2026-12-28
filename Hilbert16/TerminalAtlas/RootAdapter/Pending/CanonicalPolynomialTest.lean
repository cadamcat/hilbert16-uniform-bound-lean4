import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedCalculation
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePolynomialLateral
import Hilbert16.CleanRoom.Tools.PassivePolynomialTerminal
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalRebuildOnSlice
/-! # A test of the rebuilt polynomial

A rebuilt polynomial uses the rebuilt members of the original occurrence
tree. Its terminal comparison comes from those members and its selected
histories are on the rebuilt polynomial's own datum.
Source: `04-calculus.tex:245–313,1107–1137`. -/

set_option autoImplicit false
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

/-- At the prescribed reference tail the actual polynomial over the new
frame passes the test of the original occurrence tree. -/
theorem test_framePoly_of_children (p : PacketPolynomial s) (Y : PacketTuple L s)
    (fs : Fin s → RootExpression C) (gs : Fin s → RootExpression D)
    (old : Occurrences (FlagLift F) (.polynomial p fs))
    (realizes : RealizesAt (.polynomial p fs) old P.core)
    (new : ∀ i, Occurrences (FlagLift S.signature) (gs i))
    (identity : FieldFlagIdentity P C) (oldFrame : RootFrame C P.core)
    (positive : P.Positive) (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain P.core.realDomain)
    (frame : RootFrame D L) (inside : L.realDomain ⊆ D.domain)
    (newSlice : slice S free L.freeDomain)
    (reads : ∀ x ∈ L.realDomain, L.realScaleFunction x = D.scale x ∧
      L.realBackgroundFunction x = D.background (packetOrdinaryInput x))
    (backgrounds : ∀ t i, D.background t (S.oldNode i) = C.background (ordinary S t) i)
    (added : ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      ∀ t ∈ D.ordinaryDomain, ∀ y ∈ S.flag.chart,
        (fun j => y (Fin.castAdd S.scaleCount j)) = t →
        S.flag.backgroundValue i y = D.background t i)
    (N : ℕ) (refs : ∀ q, D.reference q = point S (q + N))
    (scales : ∀ q, D.flag.scale q = S.flag.sequence.scale (q + N))
    (B : PacketRegimeWitness (framePolyAtom Y p).core)
    (M : ℕ) (tail : ∀ q, B.point q = D.reference (q + M))
    (matched : MatchedRooms S.oldNode B)
    (children : ∀ i, Joint.rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free)
      (fun _ _ => none) (fs i) (old.1 i) (old.2 i) (Y.core i) ⟨gs i, new i⟩)
    (terminal : ∀ i, Terminal S (old.1 i).toPacketAtlas (Y.core i).toPacketAtlas)
    (realizesNew : ∀ i, RealizesAt (gs i) (new i) (Y.core i))
    (realNew : ∀ i x, x ∈ (Y.core i).realDomain → (Y.core i).realFunction x = ((gs i).eval x : ℂ))
    (projectNew : ∀ i x, x ∈ (Y.core i).realDomain →
      (Y.core i).realFunction x = ((fs i).eval (project S free x) : ℂ)) :
    Joint.Test (P := P) (A := A) rfl ⟨.polynomial p fs, old⟩ S free (fun _ _ => none)
      (framePolyAtom Y p).core := by
  let Z := framePolyAtom Y p
  have within : Z.core.realDomain ⊆ L.realDomain := polyRealDomain_subset Y
  have frameZ := frame.framePoly Y p
  have readZ (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realScaleFunction x = D.scale x ∧
        Z.core.realBackgroundFunction x = D.background (packetOrdinaryInput x) := reads x (within hx)
  obtain ⟨replay, realized, lateral, value⟩ := retest_framePoly_of_children p Y fs gs old realizes new
    (retest_chart_projection S free eligible).1 children terminal realizesNew realNew projectNew
  refine test_of_canonical_rebuild_on_slice ⟨.polynomial p fs, old⟩ identity oldFrame positive eligible maps frameZ
    (within.trans inside) (Z.freeDomain_frame.symm ▸ newSlice) readZ backgrounds added N refs scales
    lateral (fun x hx => value x hx (maps (inside (within hx)))) ⟨M, B, tail, ?_⟩
  exact ⟨D, fun q => q + M, fun _ _ h => Nat.add_lt_add_right h M, tail, frameZ, within.trans inside,
    readZ, matched, ⟨.polynomial p gs, ⟨Y.core, new⟩⟩, realized, replay⟩

/-- At the same reference points as the selected tests, an appended
polynomial on the common real room has a recorded one-member list. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.ListedLaw.recorded_polynomial
    {Tag : Type} {v : ℕ} {K : PacketCore Tag F n b} {Y : Fin v → FrameAtom K}
    (law : JointGrowth.ListedLaw K Y) (joint : JointGrowth.ListedJoint)
    (room : ∀ i, K.realDomain ⊆ (Y i).core.realDomain)
    (X : PacketTuple K s) (p : PacketPolynomial s) (c₀ : Fin v) (isContext : (Y c₀).core = K)
    (input : Fin s → Fin v) (isInput : ∀ i, (Y (input i)).core = X.core i)
    (B : PacketRegimeWitness (framePolyAtom X p).core) :
    JointGrowth.Recorded (framePolyAtom X p).core (fun _ : Fin 1 => (framePolyAtom X p).core) := by
  let Z := framePolyAtom X p
  let T := Fin.snoc (α := fun _ => FrameAtom K) Y Z
  let last := Fin.last v
  have atLast : T last = Z := Fin.snoc_last _ _
  have full : K.realDomain ⊆ Z.core.realDomain := fun x hx =>
    ⟨hx, mem_iInter.mpr fun i => isInput i ▸ room (input i) hx⟩
  have oldInside (i : Fin v) : (Y i).core.realDomain ⊆ K.realDomain := by
    obtain ⟨_, _, _, finite, _⟩ := law
    exact finite.inside i
  have subset : ∀ i, (T i).core.realDomain ⊆ K.realDomain := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [show Fin.last v = last from rfl, atLast]
      exact polyRealDomain_subset X
    | cast i =>
      simpa only [T, Fin.snoc_castSucc] using oldInside i
  have visible : ∀ i, (T last).core.realDomain ⊆ ((T i).toMember (T last)).core.realDomain := by
    intro i
    change (T last).core.realDomain ⊆ (T i).core.realDomain
    induction i using Fin.lastCases with
    | last => exact Subset.rfl
    | cast i => simpa only [T, Fin.snoc_castSucc] using (subset last).trans (room i)
  have covers : ∀ i, (T i).core.realDomain ⊆ (T last).core.realDomain :=
    fun i => (subset i).trans (atLast.symm ▸ full)
  have baseRegime : PacketRegimeWitness (T last).core := atLast.symm ▸ B
  have member : JointGrowth.ListedLaw (T last).core (fun i => (T i).toMember (T last)) :=
    (law.polynomial X p c₀ isContext input isInput).toMember last covers baseRegime
  have chosen : JointGrowth.ListedBy (T last).core (fun _ : Fin 1 => (T last).core) :=
    ⟨v + 1, _, fun _ => last, fun _ => rfl, visible, member⟩
  simpa only [atLast] using chosen.recorded joint

#print axioms rebuild_framePoly_from_retested_members
#print axioms retest_framePoly_of_children
#print axioms test_framePoly_of_children
#print axioms JointGrowth.ListedLaw.recorded_polynomial

end Hilbert16.CleanRoom.Joint
