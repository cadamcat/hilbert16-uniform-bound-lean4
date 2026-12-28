import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePolynomialTerminal
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Lateral root representatives of constructed polynomials

Every representative of a constructed polynomial root supplies
simultaneous input root representatives at the same determination.
Source: `04-calculus.tex:95–109,245–313,1125–1133`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem rawRootOperands (A : PacketTuple C s) (p : PacketPolynomial s) (sign : Bool) :
    ∀ (R : ((polyRawFamily A p).raw sign (PacketLabel.root m)).Representative)
      (x : ComplexSpace (n + k)),
      x ∈ ((polyRawFamily A p).raw sign (PacketLabel.root m)).domain R →
      ∀ i, ∃ r : ((A.core i).raw sign (PacketLabel.root m)).Representative,
        x ∈ ((A.core i).raw sign (PacketLabel.root m)).domain r ∧
        ((A.core i).raw sign (PacketLabel.root m)).tag r =
          ((polyRawFamily A p).raw sign (PacketLabel.root m)).tag R := by
  induction p with
  | constant z =>
    intro R x hx i
    have inside : x ∈ polyRawDomain A sign (PacketLabel.root m) R := hx
    exact ⟨R.rep i,mem_iInter.mp inside i,R.coherent i⟩
  | input t =>
    intro R x hx i
    have inside : x ∈ polyRawDomain A sign (PacketLabel.root m) R := hx
    exact ⟨R.rep i,mem_iInter.mp inside i,R.coherent i⟩
  | add p q hp _ =>
    intro R x hx i
    obtain ⟨r,hr,lift⟩ := hp R.repF x hx.1 i
    exact ⟨r,hr,lift.trans R.coherentF⟩
  | mul p q hp _ =>
    intro R x hx i
    have root : ((PacketLabel.root m).2,(PacketLabel.root m).2) ∈
        rawPrefixProductFiber (polyRawFamily A p).tree
          (polyRawFamily A q).tree sign _ (PacketLabel.root m).2 :=
      ⟨reachableRawPrefix_zero _ _ _,reachableRawPrefix_zero _ _ _,
        by funext i; exact Fin.elim0 i⟩
    let j : RawProductIndex (polyRawFamily A p) (polyRawFamily A q) sign
        (PacketLabel.root m).1 (PacketLabel.root m).2 :=
      ⟨_,(finite_rawPrefixProductFiber _ _ _ _ _).mem_toFinset.mpr root⟩
    obtain ⟨r,hr,lift⟩ := hp (R.left j) x ((R.mem_domain x).mp hx j).1 i
    exact ⟨r,hr,lift.trans (R.left_lift j)⟩

/-- All input root germs occur together at the actual determination of
the polynomial core, including those with no occurrence in the polynomial. -/
theorem together_of_polyOrdinaryTerminalCore (A : PacketTuple C s) (p : PacketPolynomial s) :
    together p A.core (polyOrdinaryTerminalCore A p) := by
  classical
  intro sign u x v
  have raw : (polyOrdinaryTerminalCore A p).raw sign (PacketLabel.root m) =
      (polyRawFamily A p).raw sign (PacketLabel.root m) :=
    polyOrdinaryTerminalRaw_root A p sign
  revert v
  rw [raw]
  intro v
  have inputs := rawRootOperands A p sign v.representative x v.contains
  choose r mem tags using inputs
  have mark (i) : ((A.core i).raw sign (PacketLabel.root m)).tag (r i) = u :=
    (tags i).trans v.same_lift
  refine ⟨fun i => ⟨r i,mem i,mark i⟩,?_⟩
  have rooms : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ ((A.core i).raw sign (PacketLabel.root m)).domain (r i) :=
    eventually_all.mpr fun i => ((A.core i).raw sign (PacketLabel.root m)).domain_open (r i)
      |>.eventually_mem (mem i)
  filter_upwards [((polyRawFamily A p).raw sign (PacketLabel.root m)).domain_open
    v.representative |>.eventually_mem v.contains,rooms] with y hy hrooms
  let central (i) := ((A.core i).root_coverage sign (r i) y (hrooms i)).some
  let R : PolyCentralRep A :=
    ⟨u,fun i => (central i).representative,fun i => (central i).same_lift.trans (mark i)⟩
  let W : RepresentativeAt (polyCentral A p) u y :=
    ⟨R,mem_iInter.mpr fun i => (central i).contains,rfl⟩
  have output := polyRawFamily_root_identity A p sign u y ⟨v.representative,hy,v.same_lift⟩ W
  exact output.trans (congrArg p.eval (funext fun i =>
    ((A.core i).root_identity sign u y ⟨r i,hrooms i,mark i⟩
      ⟨(central i).representative,(central i).contains,R.coherent i⟩).symm))

/-- Retaining the operand cutoff rules in the frame polynomial leaves its root representatives unchanged. -/
theorem together_of_framePolyAtom (A : PacketTuple C s) (p : PacketPolynomial s) :
    together p A.core (Hilbert16.FramePolynomial.framePolyAtom A p).core :=
  together_of_polyOrdinaryTerminalCore A p

end Hilbert16.CleanRoom.Joint

namespace Hilbert16.CleanRoom.Refinement

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag T : Type} {m n k M N r s : ℕ} {F : FlagSignature m k} {F' : FlagSignature M r}
  {b : Space n} {b' : Space N} {X : Fin s → PacketCore Tag F n b}
  {Y : Fin s → PacketCore T F' N b'} {old : PacketCore Tag F n b} {new : PacketCore T F' N b'}
  {π : ComplexSpace (N + r) → ComplexSpace (n + k)} {erase : T → Tag}

/-- Simultaneous input representatives transport the lateral polynomial
identity to the projected independent inputs. -/
theorem lateral_root_of_polynomials (p : PacketPolynomial s)
    (before : Joint.together p X old) (after : Joint.together p Y new) (cont : Continuous π)
    (inputs : ∀ i, Lateral π erase (fun sign => (X i).raw sign (PacketLabel.root m))
      (fun sign => (Y i).raw sign (PacketLabel.root M))) :
    Lateral π erase (fun sign => old.raw sign (PacketLabel.root m))
      (fun sign => new.raw sign (PacketLabel.root M)) := by
  intro sign u x v w
  obtain ⟨left,hl⟩ := before sign (erase u) (π x) w
  obtain ⟨right,hr⟩ := after sign u x v
  have entries := eventually_all.mpr (fun i => inputs i sign u x (right i) (left i))
  have pol : (fun y => p.eval (fun i => ((Y i).raw sign (PacketLabel.root M)).value
      (right i).representative y)) =ᶠ[𝓝 x]
      (fun y => p.eval (fun i => ((X i).raw sign (PacketLabel.root m)).value
        (left i).representative (π y))) :=
    entries.mono fun y eq => congrArg p.eval (funext eq)
  exact hr.trans (pol.trans (hl.comp_tendsto cont.continuousAt).symm)

#print axioms Joint.together_of_polyOrdinaryTerminalCore
#print axioms lateral_root_of_polynomials

end Hilbert16.CleanRoom.Refinement

namespace Hilbert16.CleanRoom.Joint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.LocalElimination Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open Refinement

variable {Tag T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K : PacketCore Tag F n b}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {L : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- Rebuilding the operands of a frame polynomial gives the polynomial node of the rebuilt tree and the terminal
comparison of its actual cores. Its real reading on projected inputs is the same wherever the two real rooms meet
under projection. See `04-calculus.tex:245–313,1107–1137`. -/
theorem rebuild_framePoly_of_children (p : PacketPolynomial s)
    (X : PacketTuple K s) (Y : PacketTuple L s)
    (fs : Fin s → RootExpression C) (gs : Fin s → RootExpression D)
    (before : ∀ i, Occurrences Tag (fs i)) (after : ∀ i, Occurrences T (gs i))
    (erase : Fin (m + 1) → T → FlagLift F)
    (base : ordinary S S.flag.ordinaryLimit = b)
    (children : ∀ i, rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) erase
      (fs i) (X.core i) (before i) (Y.core i) ⟨gs i, after i⟩)
    (terminal : ∀ i, Terminal S (X.core i).toPacketAtlas (Y.core i).toPacketAtlas)
    (original : ∀ i x, x ∈ (X.core i).realDomain → (X.core i).realFunction x = ((fs i).eval x : ℂ))
    (replayed : ∀ i x, x ∈ (Y.core i).realDomain →
      (Y.core i).realFunction x = ((fs i).eval (project S free x) : ℂ)) :
    let old := (framePolyAtom X p).core
    let new := (framePolyAtom Y p).core
    rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) erase
      (.polynomial p fs) old (X.core, before) new ⟨.polynomial p gs, (Y.core, after)⟩ ∧
    Terminal S old.toPacketAtlas new.toPacketAtlas ∧
    ∀ x ∈ new.realDomain, project S free x ∈ old.realDomain →
      new.realFunction x = old.realFunction (project S free x) := by
  intro old new
  have oldJoint : RootExpression.joint p X.core old := polynomial_joint X p
  have newJoint : RootExpression.joint p Y.core new := polynomial_joint Y p
  refine ⟨⟨Y.core, gs, after, rfl, newJoint, together_of_framePolyAtom Y p, fun i =>
    ⟨children i, replayed i⟩⟩, terminal_of_joint_polynomials p base terminal oldJoint newJoint, ?_⟩
  intro x hx hOld
  rw [newJoint.2.2.1 x hx, oldJoint.2.2.1 _ hOld]
  exact congrArg p.eval (funext fun i => (replayed i x (newJoint.1 i hx)).trans
    (original i _ (oldJoint.1 i hOld)).symm)

#print axioms together_of_framePolyAtom
#print axioms rebuild_framePoly_of_children

end Hilbert16.CleanRoom.Joint
