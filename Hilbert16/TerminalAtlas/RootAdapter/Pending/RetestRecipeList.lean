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
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalPolynomialTest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Retest a finite expression inside a list

Each retained occurrence of a recipe has a refined member with its own
realization, terminal comparison and raw identities. A polynomial reads
the refined members returned by the operand tests and appends its output
to that very list.
Source: `04-calculus.tex:95–109,223–241,245–313,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Joint JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

variable (free : Fin k ↪o Fin S.freeCount)
  (L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
  (O : Set (ComplexSpace S.ordinaryCount))

/-- The comparison data of a retested member on the common chart. Its
intermediate raw identities concern that member's own coefficient family.
Source: `04-calculus.tex:95–109,1107–1137`. -/
def RetestedMember (f : RootExpression C) (oldCore : PacketCore (FlagLift F) F n b)
    (w : Occurrences (FlagLift F) f)
    (K : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit) : Prop :=
  ∃ result : Presented (FlagLift S.signature) D,
    Joint.rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free)
      (fun _ _ => none) f oldCore w K result ∧
    RealizesAt result.1 result.2 K ∧ Terminal S oldCore.toPacketAtlas K.toPacketAtlas ∧
    RawUnused S.oldNode K.coefficientFamily O ∧
    (∀ x ∈ K.realDomain, K.realFunction x = (result.1.eval x : ℂ)) ∧
    (∀ x ∈ K.realDomain, K.realFunction x = oldCore.realFunction (project S free x)) ∧
    K.realDomain = L.realDomain

variable {L} in
/-- Extend a recorded list on its common real room by a member with the
stated property. -/
def ExtendsWith
    (property : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop) : Prop :=
  ∀ {v : ℕ} (T : Fin v → FrameAtom L), ListedLaw L T →
    (∀ e, (T e).core.realDomain = L.realDomain) →
    ∃ (v' : ℕ) (T' : Fin v' → FrameAtom L) (out : Fin v'),
      CanonicalList.Extends T T' ∧ ListedLaw L T' ∧
      (∀ e, (T' e).core.realDomain = L.realDomain) ∧ property (T' out).core

variable {free L O} in
/-- Retest an occurrence on a frame whose projected room is in its old
operand room. -/
def MemberExtension (f : RootExpression C) : Prop :=
  ∀ (oldCore : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f),
    RealizesAt f w oldCore →
    (∀ x ∈ oldCore.realDomain, oldCore.realFunction x = (f.eval x : ℂ)) →
    MapsTo (project S free) L.realDomain oldCore.realDomain →
    ExtendsWith (L := L) (RetestedMember (D := D) free L O f oldCore w)

variable {free L O}

/-- Extend a recorded list by a finite family of members, keeping each selected member. -/
theorem extendWith_family {s : ℕ}
    (property : Fin s → PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop)
    (add : ∀ i, ExtendsWith (L := L) (property i))
    {v : ℕ} (T : Fin v → FrameAtom L) (law : ListedLaw L T)
    (room : ∀ e, (T e).core.realDomain = L.realDomain) :
    ∃ (v' : ℕ) (T' : Fin v' → FrameAtom L) (out : Fin s → Fin v'),
      CanonicalList.Extends T T' ∧ ListedLaw L T' ∧
      (∀ e, (T' e).core.realDomain = L.realDomain) ∧ ∀ i, property i (T' (out i)).core := by
  induction s generalizing v with
  | zero => exact ⟨v, T, Fin.elim0, CanonicalList.Extends.refl T, law, room, fun i => i.elim0⟩
  | succ s ih =>
    obtain ⟨v₁, T₁, idx, ext₁, law₁, room₁, have₁⟩ :=
      ih (fun i => property i.castSucc) (fun i => add i.castSucc) T law room
    obtain ⟨v₂, T₂, last, ⟨keep, same⟩, law₂, room₂, have₂⟩ := add (Fin.last s) T₁ law₁ room₁
    refine ⟨v₂, T₂, Fin.snoc (α := fun _ => Fin v₂) (fun i => keep (idx i)) last,
      ext₁.trans ⟨keep, same⟩, law₂, room₂, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using have₂
    | cast i =>
      rw [Fin.snoc_castSucc, same]
      exact have₁ i

set_option maxHeartbeats 1300000 in
/-- Append a polynomial whose exact operand occurrences have retests.
The appended packet inherits their raw identities on the common room.
Source: `04-calculus.tex:223–241,245–313,1107–1137`. -/
theorem appendRetestedPolynomial (joint : ListedJoint)
    (base : ordinary S S.flag.ordinaryLimit = b) {s : ℕ} (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (oldCore : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) (.polynomial p fs))
    (old : RealizesAt (.polynomial p fs) w oldCore)
    (value : ∀ x ∈ oldCore.realDomain, oldCore.realFunction x = ((RootExpression.polynomial p fs).eval x : ℂ))
    (maps : MapsTo (project S free) L.realDomain oldCore.realDomain)
    {u : ℕ} (U : Fin u → FrameAtom L) (laws : ListedLaw L U)
    (rooms : ∀ e, (U e).core.realDomain = L.realDomain) (out : Fin s → Fin u)
    (operands : ∀ i, RetestedMember (D := D) free L O (fs i) (w.1 i) (w.2 i) (U (out i)).core) :
    ∃ (Z : FrameAtom L),
      ListedLaw L (Fin.snoc (α := fun _ => FrameAtom L) U Z) ∧
      Z.core.realDomain = L.realDomain ∧ RetestedMember (D := D) free L O (.polynomial p fs) oldCore w Z.core := by
  let Y := CanonicalList.jointOperands (joint U laws) out
  let Z := framePolyAtom Y p
  have hasContext : ∃ c : Fin u, (U c).core = L := by
    obtain ⟨_, _, _, _, _, _, c, same⟩ := laws
    exact ⟨c, same⟩
  obtain ⟨c, context⟩ := hasContext
  have appended := laws.polynomial Y p c context out (fun _ => rfl)
  have full : Z.core.realDomain = L.realDomain := by
    apply Subset.antisymm (polyRealDomain_subset Y)
    exact fun x hx => ⟨hx, mem_iInter.mpr fun i => (rooms (out i)).symm ▸ hx⟩
  have exactOperands : ∀ i, RetestedMember (D := D) free L O (fs i) (w.1 i) (w.2 i) (Y.core i) := operands
  choose result rebuilt realizes terminal raw valueNew projects roomNew using exactOperands
  have projected (i : Fin s) (x) (hx : x ∈ (Y.core i).realDomain) :
      (Y.core i).realFunction x = ((fs i).eval (project S free x) : ℂ) :=
    (projects i x hx).trans ((old.2 i).2 _ (old.1.1 i (maps (by rwa [← rooms (out i)]))))
  obtain ⟨rebuild, actual, descent, same⟩ :=
    rebuild_framePoly_from_retested_members p Y fs (fun i => (result i).1) w old (fun i => (result i).2)
      base rebuilt terminal realizes valueNew projected
  let expr : RootExpression D := .polynomial p (fun i => (result i).1)
  have readOld (x) (hx : x ∈ Z.core.realDomain) : Z.core.realFunction x = oldCore.realFunction (project S free x) :=
    same x hx (maps (polyRealDomain_subset Y hx))
  have readNew (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realFunction x = (expr.eval x : ℂ) := by
    have formula := (polynomial_joint Y p).2.2.1 x hx
    have inputReal := funext fun i => valueNew i x ((polynomial_joint Y p).1 i hx)
    have realValue := (readOld x hx).trans (value _ (maps (polyRealDomain_subset Y hx)))
    have read : (Z.core.realFunction x).re = expr.eval x := by
      exact congrArg Complex.re (formula.trans (congrArg p.eval inputReal))
    rw [← read]
    simpa only [realValue, Complex.ofReal_re] using realValue
  have unused : RawUnused S.oldNode Z.core.coefficientFamily O :=
    fun j newNode => polyOrdinaryTerminalCore_unused Y (fun i => raw i j newNode) p
  exact ⟨Z, appended, full, ⟨⟨expr, ⟨Y.core, fun i => (result i).2⟩⟩,
    rebuild, actual, descent, unused, readNew, readOld, full⟩⟩

set_option maxHeartbeats 1300000 in
/-- Append a polynomial whose exact operand occurrences have retests.
The appended packet inherits their raw identities on the common room.
Source: `04-calculus.tex:223–241,245–313,1107–1137`. -/
theorem retestPolynomialMember (joint : ListedJoint)
    (base : ordinary S S.flag.ordinaryLimit = b) {s : ℕ} (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (oldCore : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) (.polynomial p fs))
    (old : RealizesAt (.polynomial p fs) w oldCore)
    (value : ∀ x ∈ oldCore.realDomain, oldCore.realFunction x = ((RootExpression.polynomial p fs).eval x : ℂ))
    (maps : MapsTo (project S free) L.realDomain oldCore.realDomain)
    (add : ∀ i, ExtendsWith (L := L) (RetestedMember (D := D) free L O (fs i) (w.1 i) (w.2 i))) :
    ExtendsWith (L := L) (RetestedMember (D := D) free L O (.polynomial p fs) oldCore w) := by
  intro v T law room
  obtain ⟨u, U, out, extended, laws, rooms, operands⟩ := extendWith_family _ add T law room
  obtain ⟨Z, appended, full, property⟩ :=
    appendRetestedPolynomial joint base p fs oldCore w old value maps U laws rooms out operands
  let next := Fin.snoc (α := fun _ => FrameAtom L) U Z
  have rooms' (i : Fin (u + 1)) : (next i).core.realDomain = L.realDomain := by
    induction i using Fin.lastCases with
    | last => simpa only [next, Fin.snoc_last] using full
    | cast i => simpa only [next, Fin.snoc_castSucc] using rooms i
  refine ⟨u + 1, next, Fin.last u, extended.trans (CanonicalList.Extends.snoc U Z), appended, rooms', ?_⟩
  simpa only [next, Fin.snoc_last] using property

/-- The selected leaves of a finite recipe can extend the common
recorded list. Only these occurrences need charts on this room.
Source: `04-calculus.tex:1107–1137`. -/
def RecipeRetestLeaves : (f : RootExpression C) → (K : PacketCore (FlagLift F) F n b) → Occurrences (FlagLift F) f → Prop
  | .polynomial _ fs, _, w => ∀ i, RecipeRetestLeaves (fs i) (w.1 i) (w.2 i)
  | f, K, w => ExtendsWith (L := L) (RetestedMember (D := D) free L O f K w)

/-- The common recorded list extends by the actual recipe. At every
polynomial the retest uses the occurrences stored at its children.
Source: `04-calculus.tex:1107–1137`. -/
theorem retestedMember_of_recipe (joint : ListedJoint)
    (base : ordinary S S.flag.ordinaryLimit = b) (f : RootExpression C)
    (K : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f)
    (old : RealizesAt f w K) (value : ∀ x ∈ K.realDomain, K.realFunction x = (f.eval x : ℂ))
    (maps : MapsTo (project S free) L.realDomain K.realDomain)
    (leaves : RecipeRetestLeaves (D := D) (free := free) (L := L) (O := O) f K w) :
    ExtendsWith (L := L) (RetestedMember (D := D) free L O f K w) := by
  induction f generalizing K with
  | primitive model input word => exact leaves
  | coordinate i => exact leaves
  | analytic g G U real op germ hol eq => exact leaves
  | monomial gamma => exact leaves
  | polynomial p fs ih =>
    exact retestPolynomialMember joint base p fs K w old value maps fun i =>
      ih i (w.1 i) (w.2 i) (old.2 i).1 (old.2 i).2 (maps.mono_right (old.1.1 i)) (leaves i)

/-- Append the retested polynomial after extending the list by the
retested operands. This form applies to any realization of the operands
on the projected room.
Source: `04-calculus.tex:223–241,245–313,1107–1137`. -/
theorem memberExtension_polynomial (joint : ListedJoint)
    (base : ordinary S S.flag.ordinaryLimit = b) {s : ℕ} (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (ih : ∀ i, MemberExtension (D := D) (free := free) (L := L) (O := O) (fs i)) :
    MemberExtension (D := D) (free := free) (L := L) (O := O) (.polynomial p fs) := by
  intro oldCore w old value maps
  exact retestPolynomialMember joint base p fs oldCore w old value maps fun i =>
    ih i (w.1 i) (w.2 i) (old.2 i).1 (old.2 i).2 (maps.mono_right (old.1.1 i))

/-- The nonpolynomial retests suffice to replay every finite recipe
on the selected common frame. The polynomial branch reads the selected
retests of its children in the extended list.
Source: `04-calculus.tex:1107–1137`. -/
theorem memberExtension_of_leaves (joint : ListedJoint)
    (base : ordinary S S.flag.ordinaryLimit = b)
    (leaves : ∀ f : RootExpression C, match f with
      | .polynomial _ _ => True
      | f => MemberExtension (D := D) (free := free) (L := L) (O := O) f)
    (f : RootExpression C) : MemberExtension (D := D) (free := free) (L := L) (O := O) f := by
  induction f with
  | primitive model input word => exact leaves (.primitive model input word)
  | coordinate i => exact leaves (.coordinate i)
  | analytic g G U real op germ hol eq => exact leaves (.analytic g G U real op germ hol eq)
  | monomial gamma => exact leaves (.monomial gamma)
  | polynomial p fs ih => exact memberExtension_polynomial joint base p fs ih

#print axioms memberExtension_polynomial
#print axioms memberExtension_of_leaves
#print axioms appendRetestedPolynomial
#print axioms retestPolynomialMember
#print axioms retestedMember_of_recipe

end Hilbert16.CleanRoom.Refinement
