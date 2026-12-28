import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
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
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.CanonicalStart
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalPolynomialTest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedListPolynomial
/-! # The recorded retest of an assembled root expression

The root polynomial reads its rebuilt operands on one chart. The
identity transitions hold on the selected histories of the root datum
and on every planned reply. The anchor regime, terminal comparison and
record all refer to that root packet.
Source: `04-calculus.tex:95–109,223–241,245–313,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Joint JointGrowth

variable {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {E : FlagChartExtension D} {reg : FlagChartRegular E}

set_option maxHeartbeats 1300000 in
/-- The selected polynomial on the refined common chart is a recorded
test of the root. The retests of the finitely many leaf occurrences are made on this
chart, with the original operands and their projected values.
Source: `04-calculus.tex:223–241,245–313,1107–1137`. -/
theorem recordedTest_of_polynomialOperands (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (w : Occurrences (FlagLift F) (.polynomial p fs)) (old : RealizesAt (.polynomial p fs) w P.core)
    (identity : FieldFlagIdentity P C) (oldFrame : RootFrame C P.core)
    (positive : P.Positive) (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain P.core.realDomain)
    (frame : RootFrame D L) (inside : L.realDomain ⊆ D.domain) (sliced : slice S free L.freeDomain)
    (reads : ∀ x ∈ L.realDomain, L.realScaleFunction x = D.scale x ∧
      L.realBackgroundFunction x = D.background (packetOrdinaryInput x))
    (backgrounds : ∀ t i, D.background t (S.oldNode i) = C.background (ordinary S t) i)
    (added : ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      ∀ t ∈ D.ordinaryDomain, ∀ y ∈ S.flag.chart,
        (fun j => y (Fin.castAdd S.scaleCount j)) = t → S.flag.backgroundValue i y = D.background t i)
    (N : ℕ) (refs : ∀ q, D.reference q = point S (q + N))
    (rates : ∀ q, D.flag.scale q = S.flag.sequence.scale (q + N))
    (M : ℕ) (anchors : PacketRegimeWitness L) (anchor : ∀ q, anchors.point q = D.reference (q + M))
    (joint : ListedJoint)
    (U : Fin v → FrameAtom L) (laws : ListedLaw L U) (rooms : ∀ i, (U i).core.realDomain = L.realDomain)
    (atlas : HEq L.backgroundAtlas (flagFrameBackgroundAtlas E reg))
    {ρ : ℝ} (chart : E.domain ⊆ Metric.ball (complexify S.flag.ordinaryLimit) ρ)
    (out : Fin s → Fin v)
    (properties : ∀ i, RetestedMember (D := D) free L (Metric.ball (complexify S.flag.ordinaryLimit) ρ)
      (fs i) (w.1 i) (w.2 i) (U (out i)).core) :
    Nonempty {t : Joint.Tested (P := P) (A := A) rfl (C := C) ⟨.polynomial p fs, w⟩ S free //
        Recorded t.2.2.val (fun _ : Fin 1 => t.2.2.val)} := by
  let O := Metric.ball (complexify S.flag.ordinaryLimit) ρ
  have hasContext : ∃ c : Fin v, (U c).core = L := by
    obtain ⟨_, _, _, _, _, _, c, same⟩ := laws
    exact ⟨c, same⟩
  obtain ⟨c, context⟩ := hasContext
  let Y := CanonicalList.jointOperands (joint U laws) out
  let Z := framePolyAtom Y p
  have full : L.realDomain ⊆ Z.core.realDomain := fun x hx =>
    ⟨hx, mem_iInter.mpr fun i => (rooms (out i)).symm ▸ hx⟩
  obtain ⟨I, B, pointB⟩ := packetRestriction_regime_tail_exists
    (Z.frameRestriction (polyRealDomain_subset Y) full) anchors
      (PacketRequest.nonempty S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit).some
  have point' (q : ℕ) : B.point q = D.reference (q + (I + M)) := by
    rw [pointB, anchor, Nat.add_assoc]
  have exactOperands : ∀ i, RetestedMember (D := D) free L O (fs i) (w.1 i) (w.2 i) (Y.core i) := properties
  choose result rebuilt realizes terminal raw valueNew projects coreRoom using exactOperands
  have matched := laws.polynomial_matchedRooms Y p c context out (fun _ => rfl) B S.oldNode
    (frame.framePoly Y p) atlas chart raw
  have projected (i : Fin s) (x) (hx : x ∈ (Y.core i).realDomain) :
      (Y.core i).realFunction x = ((fs i).eval (project S free x) : ℂ) :=
    (projects i x hx).trans ((old.2 i).2 _ (old.1.1 i (maps (inside ((coreRoom i).le hx)))))
  have tested := test_framePoly_of_children p Y fs (fun i => (result i).1) w old (fun i => (result i).2)
    identity oldFrame positive eligible maps frame inside sliced reads backgrounds added N refs rates
    B (I + M) point' matched rebuilt terminal realizes valueNew projected
  have record := laws.recorded_polynomial joint (fun i => (rooms i).ge) Y p c context out (fun _ => rfl) B
  exact ⟨⟨⟨FlagLift S.signature, fun _ _ => none, Z.core, tested⟩, record⟩⟩

set_option maxHeartbeats 1300000 in
/-- The selected polynomial on the refined common chart is a recorded
test of the root. The retests of the finitely many leaf occurrences are made on this
chart, with the original operands and their projected values.
Source: `04-calculus.tex:223–241,245–313,1107–1137`. -/
theorem recordedTest_of_recipe_polynomial (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (w : Occurrences (FlagLift F) (.polynomial p fs)) (old : RealizesAt (.polynomial p fs) w P.core)
    (identity : FieldFlagIdentity P C) (oldFrame : RootFrame C P.core)
    (positive : P.Positive) (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain P.core.realDomain)
    (frame : RootFrame D L) (inside : L.realDomain ⊆ D.domain) (sliced : slice S free L.freeDomain)
    (reads : ∀ x ∈ L.realDomain, L.realScaleFunction x = D.scale x ∧
      L.realBackgroundFunction x = D.background (packetOrdinaryInput x))
    (backgrounds : ∀ t i, D.background t (S.oldNode i) = C.background (ordinary S t) i)
    (added : ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      ∀ t ∈ D.ordinaryDomain, ∀ y ∈ S.flag.chart,
        (fun j => y (Fin.castAdd S.scaleCount j)) = t → S.flag.backgroundValue i y = D.background t i)
    (N : ℕ) (refs : ∀ q, D.reference q = point S (q + N))
    (rates : ∀ q, D.flag.scale q = S.flag.sequence.scale (q + N))
    (M : ℕ) (anchors : PacketRegimeWitness L) (anchor : ∀ q, anchors.point q = D.reference (q + M))
    (joint : ListedJoint)
    (T : Fin v → FrameAtom L) (law : ListedLaw L T) (room : ∀ i, (T i).core.realDomain = L.realDomain)
    (atlas : HEq L.backgroundAtlas (flagFrameBackgroundAtlas E reg))
    {ρ : ℝ} (chart : E.domain ⊆ Metric.ball (complexify S.flag.ordinaryLimit) ρ)
    (leaves : ∀ i, RecipeRetestLeaves (D := D) (free := free) (L := L)
      (O := Metric.ball (complexify S.flag.ordinaryLimit) ρ) (fs i) (w.1 i) (w.2 i)) :
    Nonempty {t : Joint.Tested (P := P) (A := A) rfl (C := C) ⟨.polynomial p fs, w⟩ S free //
        Recorded t.2.2.val (fun _ : Fin 1 => t.2.2.val)} := by
  let O := Metric.ball (complexify S.flag.ordinaryLimit) ρ
  have base := (retest_chart_projection S free eligible).1
  have add (i : Fin s) : ExtendsWith (L := L) (RetestedMember (D := D) free L O (fs i) (w.1 i) (w.2 i)) :=
    retestedMember_of_recipe joint base (fs i) (w.1 i) (w.2 i) (old.2 i).1 (old.2 i).2
      (fun _ hx => old.1.1 i (maps (inside hx))) (leaves i)
  obtain ⟨u, U, out, _, laws, rooms, properties⟩ := extendWith_family _ add T law room
  exact recordedTest_of_polynomialOperands p fs w old identity oldFrame positive eligible maps frame inside sliced reads
    backgrounds added N refs rates M anchors anchor joint U laws rooms atlas chart out properties

#print axioms recordedTest_of_polynomialOperands
#print axioms recordedTest_of_recipe_polynomial

end Hilbert16.CleanRoom.Refinement
