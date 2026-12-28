import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.RequestRooms.AngularRooms
/-! # The frame of a chart along its controlled families

The laws of a packet read its raws along a test once the backgrounds and the logarithms of
the chart are evaluated along that test. A regular square needs these readings at the trial
inputs of every admitted family of the solved chart, so the old chart has to serve its frame at
trials over such families. `oldRaws_of_comparisonGraph` records the part of a comparison graph
which reads old raws at such inputs. `ChartFrameServed` passes to every restriction of the chart.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section Necessity

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- A comparison graph contains, at every ready target of every admitted family and at every
unknown of the broad ball there, a representative of each old equation. The families are only
restricted through the solved chart, so the old raws are read at trial inputs of the old
chart which no earlier family has produced. The ceiling of the angles of the demands comes after the accuracy, the
order and a bound of the lengths of their words.
Source: `04-calculus.tex:663–673,795–855,889–925`. -/
theorem oldRaws_of_comparisonGraph {graph : LiftedImplicitGraph system room branch}
    {previous broadOrder identify : ℕ} {marking : ComparisonMarking F b graph.Lift}
    (comparison : ComparisonGraphMarked graph previous broadOrder identify marking) :
    ∀ accuracy r T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
    (∀ word ∈ demand.derivatives, word.length ≤ T) → (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
    ∃ (W : PacketRequest m n k b) (N : ℕ),
      ComparisonRequestPrepared graph identify demand W accuracy N r ∧
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι), AdmittedFamily branch A →
        ∃ (far : RateThreshold m) (radius : ℝ)
          (B : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A far),
          CommonFar A far ∧ 0 < radius ∧
          ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (B.actual.test i) sign j →
            0 < signedHeight sign z → ChartTarget system.context.freeDomain B.actual far i z →
            ∀ x : ComplexSpace q,
              ‖x - branchTaylor branch.value (B.actual.test i) (broadOrder - 1) z‖ ≤
                radius * |z.im| ^ broadOrder →
              ∃ t : Tag, system.context.primitiveLift t =
                  system.context.primitiveLift (graph.erase (marking.band (A.test i) sign j)) ∧
                ∀ c, Nonempty (RepresentativeAt ((P.equation c).raw sign ⟨j.castSucc, 0⟩) t
                  (ordinaryGraphInput ((B.actual.test i).input z) x)) := by
  intro accuracy r T
  obtain ⟨_, _, _, _, serves, _⟩ := comparison
  obtain ⟨ceiling, positive, serve⟩ := serves accuracy r T
  refine ⟨ceiling, positive, fun demand domains lengths below => ?_⟩
  obtain ⟨W, N, prepared, admitted⟩ := serve demand domains lengths below
  refine ⟨W, N, prepared, fun ι A family => ?_⟩
  obtain ⟨far, radius, C, c, small, B, common, hr, _, _, served⟩ := admitted ι A family
  refine ⟨far, radius, B, common, hr, ?_⟩
  intro i sign j z band height target x near
  obtain ⟨_, equation, _, _, _, _, chart, _, ball, _⟩ := served.2.1 i sign j z band height target
  obtain ⟨t, primitive, _, reads⟩ := chart.1 _ x (ball x near)
  exact ⟨t, primitive, fun c => ⟨(reads c).choose⟩⟩

end Necessity

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The served family has the independent inputs of its trials. -/
theorem FrameServing.input {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {near : Set (ComplexSpace n)} {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    {X : FrameTrials C near order A} (S : FrameServing C mark power W X) (i : ι) (z : ℂ) :
    (S.actual.test i).input z =
      Fin.append (X.tests.value i z) (fun j => Complex.exp ((A.test i).path.freeLog z j)) := by
  simp only [PacketTest.input, S.free_log i, S.ordinary i, X.tests.test_value]

private def copyEvaluation {d : ℕ} {g h : LiftedFunction Tag d} {input : ℂ → ComplexSpace d} {D : Set ℂ}
    (eq : g = h) (e : LiftedEvaluation g D input) : LiftedEvaluation h D input :=
  ⟨e.lift, e.jet, by subst h; exact e.locally_represented⟩

/-- An evaluation of the frame of a chart is a flag evaluation of every scalar with that frame,
with one determination for all of its cutoffs.
Source: `04-calculus.tex:95–100,115–122,223–241`. -/
def Seed.onFrame {C K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (e : PacketFlagEvaluation C T) (t : Tag) : PacketFlagEvaluation K T where
  lift := e.lift
  root_lifts := by
    rw [show K.firstBand = C.firstBand from Fin.ext (K.firstBand_zero.trans C.firstBand_zero.symm)]
    exact e.root_lifts
  background sign j i := copyEvaluation (congrArg (fun f => f sign j i) background.symm)
    (e.background sign j i)
  logarithm sign j i := copyEvaluation (congrArg (fun f => f sign j i) logarithm.symm)
    (e.logarithm sign j i)
  background_lift := e.background_lift
  logarithm_lift := e.logarithm_lift
  background_identity := e.background_identity
  logarithm_identity := e.logarithm_identity
  cutoffDomain c := Seed.domain (K.cutoff c) T.input t
  cutoff c := Seed.along (K.cutoff c) T.input t

/-- Two scalars with one frame read the same real backgrounds. -/
theorem realBackground_of_frame {C D : PacketCore Tag F n b} (background : D.background = C.background)
    (lift : D.realLift = C.realLift) (inside : D.realDomain ⊆ C.realDomain)
    {x : Space (n + k)} (hx : x ∈ D.realDomain) :
    D.realBackgroundFunction x = C.realBackgroundFunction x :=
  Hilbert16.EliminationCharts.realBackgroundFunction_eq_of_shared_backgrounds C D background
    (Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)) lift (inside hx) hx

/-- The real source path of a served member is the real input of its trial. -/
theorem FrameServing.real_input {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
    {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}
    (S : FrameServing C mark power W X) (i : ι) (t : ℝ) :
    packetRealSourcePath (S.actual.test i) t = freePathInput (A.test i).path (X.tests.reference i) t := by
  simp only [packetRealSourcePath, freePathInput, S.free_log i, S.ordinary i, X.tests.test_reference]

/-- Every scalar with the frame of the chart, on a smaller real room, serves the frame on the
same trials. Source: `04-calculus.tex:95–127,223–241`. -/
theorem ChartFrameServed.of_frame {C D : PacketCore Tag F n b} (served : ChartFrameServed C)
    (background : D.background = C.background) (logarithm : D.logarithm = C.logarithm)
    (lift : D.realLift = C.realLift) (inside : D.realDomain ⊆ C.realDomain) : ChartFrameServed D := by
  obtain ⟨mark, order, power, large, serves, firsts⟩ := served
  have bands : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  refine ⟨mark, order, power, large, fun power' low high => ?_,
    fun φ sign x hx => by rw [bands, lift]; exact firsts φ sign x (inside hx)⟩
  let serve := serves power' low high
  refine fun T => ⟨serve.ceiling T, serve.ceiling_positive T, fun W jet taylor below => ?_⟩
  obtain ⟨lead, lead0, serveAt⟩ := serve.at T W jet taylor below
  refine ⟨lead, lead0, fun W' same below' => ?_⟩
  obtain ⟨near, side, jets, opened, member, families⟩ := serveAt W' same below'
  refine ⟨near, side, jets, opened, member, fun {_ _ _ _} A weight joins jet taylor shorter angular tuned inner less
    powers near' X held fit => ?_⟩
  let Y : FrameTrials C near' order A :=
    X.retarget inside fun _ => realBackground_of_frame background lift inside
  obtain ⟨far, common, admitted⟩ := families A weight joins jet taylor shorter angular tuned inner less powers Y held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, path, start⟩ := admitted κ index fun a => (ready a).retarget
  have late i {t : ℝ} (past : (S.actual.test i).workingAnchor - W'.backstep < t) :
      packetRealSourcePath (S.actual.test i) t ∈ D.realDomain := by
    rw [S.real_input i t]
    refine X.real_room (index i) t (lt_of_le_of_lt ?_ past)
    exact (S.started i).trans (S.actual.test i).geometry_backstep.le
  exact ⟨{
    actual := S.actual
    free_log := S.free_log
    anchor := S.anchor
    marks := S.marks
    free_reference := S.free_reference
    joins := S.joins
    side_power := S.side_power
    buffers := S.buffers
    ordinary := S.ordinary
    started := S.started
    before := S.before
    references := fun i t past => ⟨late i past, (S.references i t past).2.trans
      (realBackground_of_frame background lift inside (late i past)).symm⟩
    logarithm_eq := S.logarithm_eq
    rate_eq := S.rate_eq
    usable := S.usable
    clear := S.clear
    ready := S.ready
    angular := S.angular
    taylor := S.taylor
    seed := fun i => Seed.onFrame background logarithm (S.seed i) ((S.seed i).lift true C.firstBand)
    lifts := S.lifts
    real_lift := fun i sign t past => by
      change (S.seed i).lift sign D.firstBand = _
      rw [bands, lift]
      exact S.real_lift i sign t past
    growth := S.growth
    growth_pos := S.growth_pos
    grows := fun i => by
      rw [logarithm]
      exact S.grows i },
    path, fun step le a leads => start step le a
      ⟨leads.1, leads.2.1, leads.2.2.1, leads.2.2.2.1, fun t past => inside (leads.2.2.2.2 t past)⟩⟩

/-- Every scalar on a restriction of the chart keeps its frame on the same trials.
Source: `04-calculus.tex:95–127,223–241`. -/
theorem ChartFrameServed.of_restriction {C D : PacketCore Tag F n b} (served : ChartFrameServed C)
    (cut : PacketRestriction C D) : ChartFrameServed D :=
  served.of_frame cut.background cut.logarithm cut.lift cut.real_subset

/-- A smaller product room needs no tail of the free inputs. -/
theorem ChartFrameServed.recut {C : PacketCore Tag F n b} (served : ChartFrameServed C)
    {U : Set (Space n)} {W : Set (Space k)} (inside : Inside C U W) :
    ChartFrameServed (recut C U W inside) :=
  served.of_frame rfl rfl rfl inside.2.2.2

#print axioms ChartFrameServed.of_frame
#print axioms ChartFrameServed.recut
#print axioms oldRaws_of_comparisonGraph
#print axioms ChartFrameServed.of_restriction

end Hilbert16.CleanRoom
