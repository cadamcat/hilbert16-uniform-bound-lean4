import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.CleanRoom.Calculus.CanonicalStart
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.Calculus.SweptRecordedMember
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePrimitiveReplay
import Hilbert16.CleanRoom.Tools.ProjectedRetestChart
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.FramePolynomial.Atom
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.InitialChartDataOf
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalPolynomialTest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalRebuildOnSlice
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FixedRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipePolynomial
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeLeavesOnChart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPrimitiveAtlas
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptPrimitiveMembers
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptRetainedRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedListPolynomial
/-! # The prepared test of the selected native recipe on an enlarged flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.LocalElimination Hilbert16.RawPackets Hilbert16.TerminalAtlas
open Joint JointGrowth JointGrowth.LaterWordsDraft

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
theorem preparedTest_of_polynomialOperands (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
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
    (U : Fin v → FrameAtom L) (swept : MeasuredLibrary L U) (rooms : ∀ i, (U i).core.realDomain = L.realDomain)
    (atlas : HEq L.backgroundAtlas (flagFrameBackgroundAtlas E reg))
    {ρ : ℝ} (chart : E.domain ⊆ Metric.ball (Hilbert16.Blueprint.complexify S.flag.ordinaryLimit) ρ)
    (out : Fin s → Fin v)
    (properties : ∀ i, RetestedMember (D := D) free L (Metric.ball (Hilbert16.Blueprint.complexify S.flag.ordinaryLimit) ρ)
      (fs i) (w.1 i) (w.2 i) (U (out i)).core) :
    ∃ test : Joint.PreparedTested (P := P) (A := A) rfl ⟨.polynomial p fs, w⟩ S free,
      MeasuredLibrary test.field.core (fun _ : Fin 1 => FrameAtom.context test.field.core) := by
  have laws := swept.listed
  let O := Metric.ball (Hilbert16.Blueprint.complexify S.flag.ordinaryLimit) ρ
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
  let e : Presented (FlagLift F) C := ⟨.polynomial p fs, w⟩
  let erase : Fin (m + 1) → FlagLift S.signature → FlagLift F := fun _ _ => none
  have within : Z.core.realDomain ⊆ L.realDomain := polyRealDomain_subset Y
  have readZ (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realScaleFunction x = D.scale x ∧
        Z.core.realBackgroundFunction x = D.background (packetOrdinaryInput x) := reads x (within hx)
  obtain ⟨replay, realized, lateral, value⟩ :=
    retest_framePoly_of_children p Y fs (fun i => (result i).1) w old (fun i => (result i).2)
      (retest_chart_projection S free eligible).1 rebuilt terminal realizes valueNew projected
  have rebuiltAt : Joint.Rebuilt (P := P) (A := A) rfl e S free erase B :=
    ⟨D, fun q => q + (I + M), fun _ _ lt => Nat.add_lt_add_right lt _, point', frame.framePoly Y p,
      within.trans inside, readZ, matched,
      ⟨.polynomial p (fun i => (result i).1), ⟨Y.core, fun i => (result i).2⟩⟩, realized, replay⟩
  have tested : Joint.Test (P := P) (A := A) rfl e S free erase Z.core :=
    test_of_canonical_rebuild_on_slice e identity oldFrame positive eligible maps (frame.framePoly Y p)
      (within.trans inside) (Z.freeDomain_frame.symm ▸ sliced) readZ backgrounds added N refs rates
      lateral (fun x hx => value x hx (maps (inside (within hx)))) ⟨I + M, B, point', rebuiltAt⟩
  have atPoint (q : ℕ) : B.point q = point S (q + (I + M + N)) := by
    rw [point', refs, Nat.add_assoc]
  have atScale (q : ℕ) : B.flag.scale q = S.flag.sequence.scale (q + (I + M + N)) := by
    calc
      B.flag.scale q = Z.core.realScaleFunction (B.point q) := funext fun i =>
        (B.flag_scale q i).trans (Z.core.realScale_identity _ (B.admissible q) i).symm
      _ = D.scale (B.point q) := (readZ _ (B.admissible q)).1
      _ = D.flag.scale (q + (I + M)) := by rw [point', D.reference_scale]
      _ = S.flag.sequence.scale (q + (I + M + N)) := by
        simpa only [Nat.add_assoc] using rates (q + (I + M))
  have hit (q : ℕ) : project S free (B.point q) = A.point (S.subsequence (q + (I + M + N))) := by
    rw [atPoint]
    exact (retest_chart_projection S free eligible).2 _
  let members := Fin.snoc (α := fun _ => FrameAtom L) U Z
  have atLast : members (Fin.last v) = Z := Fin.snoc_last _ _
  have covered (i : Fin (v + 1)) : (members i).core.realDomain ⊆ (members (Fin.last v)).core.realDomain := by
    rw [atLast]
    induction i using Fin.lastCases with
    | last => rw [atLast]
    | cast i =>
      simpa only [members, Fin.snoc_castSucc, rooms i] using full
  obtain ⟨served, near, order, measured⟩ := swept
  have all : MeasuredSweptList served near order members := measured.polynomial Y p c context out (fun _ => rfl)
  have records : JointGrowth.Recorded Z.core (fun _ : Fin 1 => Z.core) ∧
      ReserveDraft.PreparedRecorded Z.core (fun _ : Fin 1 => Z.core) := by
    have := all.swept.recordedSingleton (Fin.last v) covered (atLast.symm ▸ B)
    simpa only [atLast] using this
  have scheduled : MeasuredLibrary Z.core (fun _ : Fin 1 => FrameAtom.context Z.core) := by
    have library : MeasuredLibrary L members := ⟨served, near, order, all⟩
    let scalar := fun Z : FrameAtom L => MeasuredLibrary Z.core (fun _ : Fin 1 => FrameAtom.context Z.core)
    exact (congrArg scalar atLast).mp
      (library.select (Fin.last v) (atLast.symm ▸ full) (atLast.symm ▸ B))
  exact ⟨⟨⟨FlagLift S.signature, erase, Z.core, tested⟩, B, rebuiltAt, I + M + N, atPoint, atScale, hit,
    records.1, records.2⟩, scheduled⟩

set_option maxHeartbeats 2500000 in
/-- The selected native replays on their own safe windows give a
recorded test on the common chart, for the literal old occurrences of
the polynomial. -/
theorem preparedTest_of_sweptRecipeReplays (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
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
    ∃ test : Joint.PreparedTested (P := P) (A := A) rfl ⟨.polynomial p fs, w⟩ S free,
      MeasuredLibrary test.field.core (fun _ : Fin 1 => FrameAtom.context test.field.core) := by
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
  have add (i : Fin s) : ExtendsFromSweep U (RetestedMember (D := D) free L ball (fs i) (w.1 i) (w.2 i)) :=
    sweptRetestedMember_from_primitives Q eligible oldFrame frame scales (fun x hx => kept x (inside hx)) joint U
      (fs i) (w.1 i) (w.2 i) (old.2 i).1 (old.2 i).2 (projectRoom.mono_right (old.1.1 i))
      (old.1.2.2.2.2 i).2.1 (small.trans (iInter_subset _ i)) (fun j => exactPrimitive ⟨i, j⟩)
  obtain ⟨_, evaluated, inputs, _, laws, readRooms, operands⟩ :=
    extendFromSweep_family _ add U (CanonicalList.Extends.refl U) swept rooms
  exact preparedTest_of_polynomialOperands p fs w old identity oldFrame positive eligible maps frame inside
    (slice_of_retest_chart D N refs sliceV) read backgrounds added N refs rates M anchors atRef joint
    evaluated laws readRooms (reg := reg) HEq.rfl close inputs operands

/-- The measured retest is attached to the very packet witnessing
the prepared test at the selected saturation. -/
def ScheduledRetests (P : RealPacketField (FlagLift F) F n b)
    (A : PacketRegimeWitness P.core) (e : Joint.Presented (FlagLift F) C) : Prop :=
  ∀ (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount),
    P.Positive → FloorPlan.eligible S free →
    ∃ test : Joint.PreparedTested (P := P) (A := A) rfl e S free,
      MeasuredLibrary test.field.core (fun _ : Fin 1 => FrameAtom.context test.field.core)

theorem ScheduledRetests.prepared {e : Joint.Presented (FlagLift F) C}
    (ready : ScheduledRetests P A e) : Joint.PreparedEligible (P := P) (A := A) rfl e := by
  intro Sat keep positive eligible
  obtain ⟨test, _⟩ := ready Sat keep positive eligible
  exact ⟨test⟩

/-- The native replies of the carried occurrences produce recorded
retests for this polynomial on every eligible saturation. -/
theorem scheduledRetests_nativePolynomial (p : PacketPolynomial s) (fs : Fin s → RootExpression C)
    (w : Occurrences (FlagLift F) (.polynomial p fs)) (old : RealizesAt (.polynomial p fs) w P.core)
    (identity : FieldFlagIdentity P C) (frame : RootFrame C P.core)
    (index : ℕ → ℕ) (strict : StrictMono index) (points : ∀ q, A.point q = C.reference (index q))
    (joint : ListedJoint)
    (native : ∀ address : PrimitiveLeaves (.polynomial p fs),
      NativeRecipeReplay (primitiveLeaf (.polynomial p fs) P.core w address).occurrence) :
    ScheduledRetests P A ⟨.polynomial p fs, w⟩ := by
  intro Sat keep positive eligible
  obtain ⟨wide, _, _, N, _, _, _, _, _, _, positiveFree, _, oldBg, newBg, wideRefs, wideRates, _⟩ :=
    retest_wide_chart identity Sat keep eligible
  obtain ⟨D, refEq, scaleEq, bgEq, ordinaryInside, projects, sliced, _⟩ :=
    retest_projected_chart eligible wide positiveFree N wideRefs
  have refs (q : ℕ) : D.reference q = point Sat (q + N) :=
    (congrFun refEq q).trans (wideRefs q)
  have rates (q : ℕ) : D.flag.scale q = Sat.flag.sequence.scale (q + N) := by
    rw [D.reference_scale, scaleEq, refEq, ← wide.reference_scale]
    exact wideRates q
  have backgrounds (t) (i) : D.background t (Sat.oldNode i) = C.background (ordinary Sat t) i := by
    rw [bgEq, oldBg]
  have added : ∀ i, i ∉ range Sat.oldNode → i ∉ range Sat.signature.freeNode →
      ∀ t ∈ D.ordinaryDomain, ∀ y ∈ Sat.flag.chart,
        (fun j => y (Fin.castAdd Sat.scaleCount j)) = t → Sat.flag.backgroundValue i y = D.background t i := by
    intro i hi hf t ht y hy equal
    rw [bgEq]
    exact newBg i hi hf t (ordinaryInside ht) y hy equal
  let sub := fun q => index (Sat.subsequence (q + N))
  have subStrict : StrictMono sub := strict.comp (Sat.strictMono.comp fun _ _ h => Nat.add_lt_add_right h N)
  have references (q : ℕ) : project Sat keep (D.reference q) = C.reference (sub q) := by
    rw [refs, (retest_chart_projection Sat keep eligible).2]
    exact points _
  have oldMaps := projects.mono_right identity.domain
  have scales := retest_projected_scales eligible D oldMaps backgrounds
  refine preparedTest_of_sweptRecipeReplays p fs w old identity frame positive eligible projects
    backgrounds added N refs rates sub subStrict references sliced joint ?_
  intro expression address leaf replay arguments
  exact native address eligible oldMaps scales sub subStrict references replay arguments sliced

#print axioms preparedTest_of_polynomialOperands
#print axioms preparedTest_of_sweptRecipeReplays
#print axioms scheduledRetests_nativePolynomial

end Hilbert16.CleanRoom.Refinement
