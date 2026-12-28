import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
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
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePrimitiveReplay
import Hilbert16.CleanRoom.Tools.ProjectedRetestChart
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.InitialChartDataOf
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FixedRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetainedRecipeMembers
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeLeavesOnChart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeRoot
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPrimitiveAtlas
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptPrimitiveMembers
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # The recorded test on the common chart of native primitive replays

One chart is chosen for every primitive address of the assembled
formula. Its ordinary room fits the analytic domains as well as the raw
identities of the replays. Its selected answers keep the native good windows of the primitive
replies. The resulting polynomial and its datum record the same recipe.
Source: `04-calculus.tex:95–127,185–241,245–354,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.PacketCalculus
open Hilbert16.LocalElimination Hilbert16.RawPackets Hilbert16.TerminalAtlas
open Joint JointGrowth

variable {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

set_option maxHeartbeats 2500000 in
/-- The selected native replays on their own safe windows give a
recorded test on the common chart, for the literal old occurrences of
the polynomial. -/
theorem recordedTest_of_sweptRecipeReplays (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (w : Occurrences (FlagLift F) (.polynomial p fs)) (old : RealizesAt (.polynomial p fs) w P.core)
    (identity : FieldFlagIdentity P C) (oldFrame : RootFrame C P.core)
    (positive : P.Positive) (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain P.core.realDomain)
    (backgrounds : ∀ t i, D.background t (S.oldNode i) = C.background (ordinary S t) i)
    (added : ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      ∀ t ∈ D.ordinaryDomain, ∀ y ∈ S.flag.chart,
        (fun j => y (Fin.castAdd S.scaleCount j)) = t →
        S.flag.backgroundValue i y = D.background t i)
    (N : ℕ) (refs : ∀ q, D.reference q = point S (q + N))
    (rates : ∀ q, D.flag.scale q = S.flag.sequence.scale (q + N))
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (parentSlice : PrimitiveRooms.slice D free (fun _ => 1) D.freeDomain)
    (joint : ListedJoint)
    (replay :
      let f : RootExpression C := .polynomial p fs
      ∀ i : PrimitiveLeaves f,
        let l := primitiveLeaf f P.core w i
        ∀ input : PrimitiveFlagMap l.model D, input.arguments = l.input.arguments ∘ project S free →
          ∃ (E : FlagChartExtension D)
            (X : ChartDispersal input l.word (l.replayArray input) E),
            DispersalRooms free X ∧ PlanSeams S.oldNode X ∧ RawSeams S.oldNode X ∧
              SweptReplayBounds X) :
    Nonempty {t : Joint.Tested (P := P) (A := A) rfl (C := C) ⟨.polynomial p fs, w⟩ S free //
        JointGrowth.Recorded t.2.2.val (fun _ : Fin 1 => t.2.2.val)} := by
  classical
  let f : RootExpression C := .polynomial p fs
  let leaf := primitiveLeaf f P.core w
  let _ : Fintype (PrimitiveLeaves f) := Fintype.ofFinite _
  have oldMaps := maps.mono_right identity.domain
  have kept := retest_projected_scales eligible D oldMaps backgrounds
  choose input arguments passive using fun i : PrimitiveLeaves f =>
    replay_primitive_map (leaf i).input oldMaps kept sub strict references
  obtain ⟨opened, center⟩ :=
    recipeOrdinaryDomain_open_center S.retainedOrdinary (retest_chart_projection S free eligible).1 f
  obtain ⟨ρ, chart, V, _, small, close, openV, inV, tail, _, sliceV, selected⟩ :=
    fixed_recipe_replays leaf free S.oldNode input
      (fun _ _ X => SweptReplayBounds X) (fun i => replay i _ (arguments i))
      parentSlice (O := recipeOrdinaryDomain S.retainedOrdinary f) opened center
  let hm : 0 < S.scaleCount := (Nat.zero_le _).trans_lt (S.oldNode P.core.firstBand).isLt
  let L := initialChartCore D hm chart V openV inV
  let Q := RealPacketField.ofCore L (initialChartDataOf D hm chart openV inV tail) (fun _ _ => rfl)
  let reg := flagChartRegular chart
  have frame : RootFrame D L := ⟨rfl, chart, reg, HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩
  have inside : L.realDomain ⊆ D.domain := flagRealDomain_subset chart inV
  have read : ∀ x ∈ L.realDomain, L.realScaleFunction x = D.scale x ∧
      L.realBackgroundFunction x = D.background (packetOrdinaryInput x) := fun _ _ => ⟨rfl, rfl⟩
  have scales : ∀ x ∈ Q.core.realDomain, Q.scale x = D.scale x := by
    intro x hx
    exact funext fun j => (Q.scale_eq_realScale hx j).trans (congrFun (read x hx).1 j)
  have projectRoom : MapsTo (project S free) L.realDomain P.core.realDomain :=
    fun _ hx => maps (inside hx)
  obtain ⟨M, anchors, atRef⟩ := initialChartTrace_regime (E := chart) hm openV inV tail
  let T : Fin 1 → FrameAtom L := fun _ => FrameAtom.context L
  obtain ⟨served, near, initial⟩ := measuredSweptList_initialChart frame anchors
  have listed : MeasuredLibrary L T := ⟨served, near, 0, initial⟩
  let ball := Metric.ball (Hilbert16.Blueprint.complexify S.flag.ordinaryLimit) ρ
  let property (i : PrimitiveLeaves f) := RetestedMember (D := D) free L ball
    (.primitive (leaf i).model (leaf i).input (leaf i).word) (leaf i).core (leaf i).occurrence
  have primitives (i : PrimitiveLeaves f) : SweptExtension L (property i) := by
    obtain ⟨E, X, Zi, origin, entry, ⟨trace⟩, seams, raw, native⟩ := selected i
    obtain ⟨realizes, room, _, _⟩ := primitiveLeaf_reads f P.core w old i
    have rawSource : RawUnused S.oldNode X.core.coefficientFamily ball := by
      change RawUnused S.oldNode X.core.toPacketAtlas.coefficientFamily ball
      have atlas : Zi.core.toPacketAtlas = X.core.toPacketAtlas := trace.atlas_eq_source
      rw [← atlas]
      exact raw
    intro u U law rooms
    exact sweptExtension_retestedPrimitive hm openV inV trace origin native.pruned joint
      (leaf i).occurrence realizes
      eligible oldMaps (projectRoom.mono_right room) kept sub strict references (arguments i) entry seams rawSource U law rooms
  let index := Fintype.equivFin (PrimitiveLeaves f)
  obtain ⟨U, out, swept, rooms, retained⟩ := sweptExtension_family
    (fun e => property (index.symm e)) (fun e => primitives (index.symm e)) T listed (fun _ => rfl)
  have exactPrimitive (i : PrimitiveLeaves f) : ∃ e, property i (U e).core := by
    refine ⟨out (index i), ?_⟩
    simpa only [Equiv.symm_apply_apply] using retained (index i)
  have add (i : Fin s) : ExtendsFrom U (RetestedMember (D := D) free L ball (fs i) (w.1 i) (w.2 i)) :=
    retestedMember_from_primitives Q eligible oldFrame frame scales (fun x hx => kept x (inside hx)) joint U
      (fs i) (w.1 i) (w.2 i) (old.2 i).1 (old.2 i).2 (projectRoom.mono_right (old.1.1 i))
      (old.1.2.2.2.2 i).2.1 (small.trans (iInter_subset _ i)) (fun j => exactPrimitive ⟨i, j⟩)
  obtain ⟨_, evaluated, inputs, _, laws, readRooms, operands⟩ :=
    extendFrom_family _ add U (CanonicalList.Extends.refl U) swept.listed rooms
  exact recordedTest_of_polynomialOperands p fs w old identity oldFrame positive eligible maps frame inside
    (slice_of_retest_chart D N refs sliceV) read backgrounds added N refs rates M anchors atRef joint
    evaluated laws readRooms (reg := reg) HEq.rfl close inputs operands

#print axioms recordedTest_of_sweptRecipeReplays

end Hilbert16.CleanRoom.Refinement
