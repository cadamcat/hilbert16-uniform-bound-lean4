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
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalLeaves
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticLeaf
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.Calculus.SweptRecipeRules
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalAnalyticRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalCoordinateRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalPolynomialTest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeLeavesOnChart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedMonomialFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Retested native atoms with their swept list law -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages Hilbert16.PacketCalculus
open Hilbert16.FramePolynomial Hilbert16.FlagSequences Hilbert16.ExponentialMonomial Joint JointGrowth
open OrdinaryAnalytic
open scoped Topology
open private Hilbert16.CleanRoom.OrdinaryAnalytic.Datum.core_ordinary
  Hilbert16.CleanRoom.OrdinaryAnalytic.Datum.core_unusedFamily
  from Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalAnalyticRetest

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {O : Set (ComplexSpace S.ordinaryCount)} {K : PacketCore (FlagLift F) F n b}

/-- Extend a swept list on its common real room by a member with the
stated property. -/
def ExtendsWithSweep (L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (property : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop) :
    Prop :=
  ∀ {v : ℕ} (T : Fin v → FrameAtom L), MeasuredLibrary L T →
    (∀ e, (T e).core.realDomain = L.realDomain) →
    ∃ (v' : ℕ) (T' : Fin v' → FrameAtom L) (out : Fin v'),
      CanonicalList.Extends T T' ∧ MeasuredLibrary L T' ∧
      (∀ e, (T' e).core.realDomain = L.realDomain) ∧ property (T' out).core

/-- Retest an occurrence on a swept list whose projected room is in its
old operand room. -/
def SweptMemberExtension (f : RootExpression C) : Prop :=
  ∀ (oldCore : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f),
    RealizesAt f w oldCore →
    (∀ x ∈ oldCore.realDomain, oldCore.realFunction x = (f.eval x : ℂ)) →
    MapsTo (project S free) L.realDomain oldCore.realDomain →
    ExtendsWithSweep L (RetestedMember (D := D) free L O f oldCore w)

/-- The coordinate branch pays the exact recipe member extension on the
given refined frame. -/
theorem sweptMemberExtension_coordinate
    (Q : RealPacketField (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (eligible : FloorPlan.eligible S free) (i : Fin n) :
    SweptMemberExtension (D := D) (free := free) (L := Q.core) (O := O) (.coordinate i : RootExpression C) := by
  intro old w realized value projected v T list room
  let Z := coordinateAtom Q (S.retainedOrdinary i)
  let T' := Fin.snoc (α := fun _ => FrameAtom Q.core) T Z
  let occurrence : Joint.Presented (FlagLift S.signature) D :=
    ⟨.coordinate (S.retainedOrdinary i), ULift.up ()⟩
  obtain ⟨_, _, _, _, _, _, c, context⟩ := list.listed
  obtain ⟨chart, near, order, measured⟩ := list
  have enlarged : MeasuredLibrary Q.core T' :=
    ⟨chart, near, order, measured.coordinate Q c context (S.retainedOrdinary i)⟩
  have sameRoom (j : Fin (v + 1)) : (T' j).core.realDomain = Q.core.realDomain := by
    induction j using Fin.lastCases with
    | last => rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]; rfl
    | cast j => simpa only [T', Fin.snoc_castSucc] using room j
  have control := rebuild_coordinateAtom (C := C) (D := D) P Q (fun _ _ => none) i eligible
  have before : RootExpression.ordinary (fun t : Space n => t i) (fun z : ComplexSpace n => z i)
      ((ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt b) old := realized
  have terminal : Terminal S old.toPacketAtlas Z.core.toPacketAtlas :=
    terminal_of_ordinary_pullback (retest_chart_projection S free eligible).1 before
      (coordinateCore_ordinary Q (S.retainedOrdinary i))
  refine ⟨v + 1, T', Fin.last v, CanonicalList.Extends.snoc T Z, enlarged, sameRoom, ?_⟩
  rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]
  refine ⟨occurrence, ⟨rfl, coordinateCore_ordinary Q (S.retainedOrdinary i)⟩,
    coordinateCore_built D Q (S.retainedOrdinary i), terminal, RawUnused.mono control.2.2.2.2 (subset_univ O),
    fun _ _ => rfl, ?_, rfl⟩
  intro x hx
  rw [value (project S free x) (projected hx)]
  change (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ) =
    ((project (𝕜 := ℝ) S free x (Fin.castAdd k i) : ℝ) : ℂ)
  rw [project, Fin.append_left]

/-- A displayed occurrence over the old chart extends the exact refined list. -/
theorem extendsWithSweep_retested_monomial
    (Q : RealPacketField (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (eligible : FloorPlan.eligible S free) (γ : Space m)
    (w : Joint.Occurrences (FlagLift F) (.monomial γ : RootExpression C))
    (before : Joint.RealizesAt (.monomial γ : RootExpression C) w K)
    (value : ∀ x ∈ K.realDomain, K.realFunction x = ((RootExpression.monomial γ : RootExpression C).eval x : ℂ))
    (oldFrame : RootFrame C P.core) (newFrame : RootFrame D Q.core)
    (oldAtlas : K.backgroundAtlas = P.core.backgroundAtlas)
    (projected : MapsTo (project S free) Q.core.realDomain K.realDomain)
    (newScales : ∀ x ∈ Q.core.realDomain, Q.scale x = D.scale x)
    (scales : ∀ x ∈ Q.core.realDomain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j) :
    ExtendsWithSweep Q.core (RetestedMember (D := D) free Q.core O (.monomial γ : RootExpression C) K w) := by
  intro v T list room
  have listed := list.listed
  obtain ⟨_, _, _, _, _, _, c₀, isContext⟩ := listed
  let δ := extendScaleCoefficient S.oldNode γ
  let Z := monomialAtom (T c₀) δ
  let T' := Fin.snoc (α := fun _ => FrameAtom Q.core) T Z
  let occurrence : Joint.Presented (FlagLift S.signature) D := ⟨.monomial δ, ULift.up ()⟩
  have core : Z.core = Calculation.currentCore Q.core δ :=
    congrArg (fun L => Calculation.currentCore L δ) isContext
  have Zroom : Z.core.realDomain = Q.core.realDomain := by rw [core]; rfl
  have sameRoom (j : Fin (v + 1)) : (T' j).core.realDomain = Q.core.realDomain := by
    induction j using Fin.lastCases with
    | last => rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]; exact Zroom
    | cast j => simpa only [T', Fin.snoc_castSucc] using room j
  have after : RootExpression.displayed δ Z.core := monomialAtom_built D (T c₀) δ
  have terminal : Terminal S K.toPacketAtlas Z.core.toPacketAtlas :=
    terminal_of_displayed_monomials (retest_chart_projection S free eligible).1
      oldFrame newFrame oldAtlas Z.backgroundAtlas_frame before after
  have unused : RawUnused S.oldNode Z.core.coefficientFamily O := by
    rw [core]
    exact displayedCore_rawUnused newFrame.atlasFrame δ
      (fun sign _ i => Calculation.scaleGerm Q.core sign i.val)
      (fun sign _ i => Calculation.scaleRepresentative Q.core sign i.val)
      (extendScaleCoefficient_new S.oldNode γ) O
  have actual (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realFunction x = (occurrence.1.eval x : ℂ) := by
    rw [core, Calculation.current_core_value Q δ x (core ▸ hx), newScales x (Zroom ▸ hx)]
    rfl
  obtain ⟨chart, near, order, measured⟩ := list
  refine ⟨v + 1, T', Fin.last v, CanonicalList.Extends.snoc T Z,
    ⟨chart, near, order, measured.monomial c₀ δ⟩, sameRoom, ?_⟩
  rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]
  refine ⟨occurrence, ⟨rfl, after⟩, after, terminal, unused, actual, ?_, Zroom⟩
  intro x hx
  rw [actual x hx, value _ (projected (Zroom ▸ hx))]
  change (Real.exp (-(∑ j, extendScaleCoefficient S.oldNode γ j * D.scale x j)) : ℂ) =
    (Real.exp (-(∑ j, γ j * C.scale (project S free x) j)) : ℂ)
  rw [extendScaleCoefficient_sum]
  exact congrArg (fun y : ℝ => (Real.exp (-y) : ℂ))
    (Finset.sum_congr rfl fun j _ => congrArg (γ j * ·) (scales x (Zroom ▸ hx) j))

/-- An ordinary analytic occurrence appends its pulled-back germ to the
given list. The projected old real room supplies its domain on real inputs.
Source: `04-calculus.tex:185–209,223–241,1121–1133`. -/
theorem sweptMemberExtension_ordinaryAnalytic (eligible : FloorPlan.eligible S free)
    (g : Space n → ℝ) (G : ComplexSpace n → ℂ) (U : Set (ComplexSpace n))
    (hg : AnalyticAt ℝ g b) (op : IsOpen U) (center : Hilbert16.Blueprint.complexify b ∈ U)
    (hol : AnalyticOnNhd ℂ G U)
    (germ : ∀ᶠ t in 𝓝 b, G (Hilbert16.Blueprint.complexify t) = (g t : ℂ))
    (roomU : O ⊆ (fun z : ComplexSpace S.ordinaryCount => z ∘ S.retainedOrdinary) ⁻¹' U) :
    SweptMemberExtension (D := D) (free := free) (L := L) (O := O)
      (.analytic g G U hg op center hol germ : RootExpression C) := by
  intro old w realized value projected v T list room
  have before : RootExpression.ordinary g G hg old ∧
      ∀ r x, x ∈ old.central.domain r → (fun i => x (Fin.castAdd k i)) ∈ U := realized
  let base := (retest_chart_projection S free eligible).1
  let datum := ofLeaf g G U hg op center hol germ
  let datum' := datum.pullbackCoordinates S.retainedOrdinary base
  have ordinaryInput (x : Space (S.ordinaryCount + S.freeCount)) :
      (fun i => (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ)) =
        realOrdinaryMap n k (project S free x) := by
    funext i
    change (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ) =
      ((project S free x (Fin.castAdd k i) : ℝ) : ℂ)
    rw [project, Fin.append_left]
  have inside (x) (hx : x ∈ L.realDomain) :
      realOrdinaryMap S.ordinaryCount S.freeCount x ∈ datum'.domain := by
    change (fun i => (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ)) ∈ U
    rw [ordinaryInput]
    exact before.2 (old.realCentral _ (projected hx)).representative _
      (old.realCentral _ (projected hx)).contains
  let Z := datum'.atom L inside
  let T' := Fin.snoc (α := fun _ => FrameAtom L) T Z
  let f' : RootExpression D :=
    .analytic datum'.real datum'.value datum'.domain datum'.real_analytic
      datum'.domain_open datum'.center_mem datum'.analytic datum'.germ
  have enlarged : MeasuredLibrary L T' := by
    obtain ⟨_, _, _, _, _, _, c, context⟩ := list.listed
    obtain ⟨chart, near, order, measured⟩ := list
    exact ⟨chart, near, order, measured.ordinaryAnalytic c context datum' inside⟩
  have sameRoom (j : Fin (v + 1)) : (T' j).core.realDomain = L.realDomain := by
    induction j using Fin.lastCases with
    | last => rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]; rfl
    | cast j => simpa only [T', Fin.snoc_castSucc] using room j
  have after := datum'.core_ordinary L inside
  have oldValue (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realFunction x = old.realFunction (project S free x) := by
    change G (fun i => (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ)) =
      old.realFunction (project S free x)
    rw [ordinaryInput]
    exact (before.1.1 (old.realCentral _ (projected hx)).representative _
      (old.realCentral _ (projected hx)).contains).symm.trans
      (old.realFunction_identity _ (projected hx))
  have newValue (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realFunction x = (f'.eval x : ℂ) := by
    rw [oldValue x hx, value _ (projected hx)]
    change (g (fun i => project S free x (Fin.castAdd k i)) : ℂ) =
      (g (fun i => x (Fin.castAdd S.freeCount (S.retainedOrdinary i))) : ℂ)
    simp only [project, Fin.append_left]
  have terminal : Terminal S old.toPacketAtlas Z.core.toPacketAtlas :=
    terminal_of_ordinary_pullback base before.1 after
  refine ⟨v + 1, T', Fin.last v, CanonicalList.Extends.snoc T Z, enlarged, sameRoom, ?_⟩
  rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]
  refine ⟨⟨f', ULift.up ()⟩, ?_, ⟨after, fun _ _ h => h.2⟩, terminal, ?_, newValue, oldValue, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, datum'.real_analytic, after, fun _ _ h => h.2⟩
  · exact RawUnused.mono (fun j _ => datum'.core_unusedFamily L inside j) roomU

/-- Append a polynomial whose exact operand occurrences have retests.
The appended packet inherits their raw identities on the common room.
Source: `04-calculus.tex:223–241,245–313,1107–1137`. -/
theorem appendSweptRetestedPolynomial (joint : ListedJoint)
    (base : ordinary S S.flag.ordinaryLimit = b) {s : ℕ} (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (oldCore : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) (.polynomial p fs))
    (old : RealizesAt (.polynomial p fs) w oldCore)
    (value : ∀ x ∈ oldCore.realDomain, oldCore.realFunction x = ((RootExpression.polynomial p fs).eval x : ℂ))
    (maps : MapsTo (project S free) L.realDomain oldCore.realDomain)
    {u : ℕ} (U : Fin u → FrameAtom L) (laws : MeasuredLibrary L U)
    (rooms : ∀ e, (U e).core.realDomain = L.realDomain) (out : Fin s → Fin u)
    (operands : ∀ i, RetestedMember (D := D) free L O (fs i) (w.1 i) (w.2 i) (U (out i)).core) :
    ∃ (Z : FrameAtom L),
      MeasuredLibrary L (Fin.snoc (α := fun _ => FrameAtom L) U Z) ∧
      Z.core.realDomain = L.realDomain ∧ RetestedMember (D := D) free L O (.polynomial p fs) oldCore w Z.core := by
  let Y := CanonicalList.jointOperands (joint U laws.listed) out
  let Z := framePolyAtom Y p
  have hasContext : ∃ c : Fin u, (U c).core = L := by
    obtain ⟨_, _, _, _, _, _, c, same⟩ := laws.listed
    exact ⟨c, same⟩
  obtain ⟨c, context⟩ := hasContext
  obtain ⟨chart, near, order, measured⟩ := laws
  have appended := measured.polynomial Y p c context out (fun _ => rfl)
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
  exact ⟨Z, ⟨chart, near, order, appended⟩, full, ⟨⟨expr, ⟨Y.core, fun i => (result i).2⟩⟩,
    rebuild, actual, descent, unused, readNew, readOld, full⟩⟩

#print axioms sweptMemberExtension_coordinate
#print axioms extendsWithSweep_retested_monomial
#print axioms sweptMemberExtension_ordinaryAnalytic
#print axioms appendSweptRetestedPolynomial

end Hilbert16.CleanRoom.Refinement
