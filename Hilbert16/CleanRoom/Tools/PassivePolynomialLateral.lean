import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.Tools.PassivePolynomialTerminal
/-! # Lateral root representatives of constructed polynomials

Every representative of a constructed polynomial root supplies
simultaneous input root representatives at the same determination.
Source: `04-calculus.tex:95–109,245–313,1125–1133`. -/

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

end Hilbert16.CleanRoom.Joint
