import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketRealControls.PacketSourceAdmission
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TrialResiduals
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphForwardCoverage
import Hilbert16.CleanRoom.Calculus.HistoryComparison
import Hilbert16.CleanRoom.Calculus.HistoryResidual
import Hilbert16.CleanRoom.Calculus.InverseGraph
import Hilbert16.CleanRoom.Calculus.OldBandRead
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.RequestRooms.AngularRooms
/-! # Actual comparison samples on each late good contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}
  {R : PacketRequest m n k b} {ι : Type}

/-- Each good contour supplies arbitrarily late samples satisfying the
two numerical thresholds of a single controlled comparison family.
Source: `04-calculus.tex:46–77,839–869,927–939`. -/
theorem ComparisonSample.onGood
    (tests : ControlledPacketTests F b R ι) (far : RateThreshold m) (start : ι → ℝ)
    (expressions : ∀ e ∈ far.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1)
    (i : ι) (sign : Bool) (band : Fin m) (bound : ℝ) :
    ∃ a : ComparisonSample tests far start,
      a.index = i ∧ a.sign = sign ∧ a.band = band ∧ bound < a.point.re ∧
        a.point ∈ ((tests.test i).geometry.room sign band).fringe := by
  let B := (tests.test i).geometry.room sign band
  have farReady : ∀ᶠ t : ℝ in atTop, far.Ready (tests.test i).path t := by
    apply far.eventually_ready
    intro e he
    obtain ⟨d, hd, same⟩ := expressions e he
    rw [same]
    exact tests.comparisons_diverge i d hd
  have ready := tests.threshold.eventually_ready (tests.comparisons_diverge i)
  obtain ⟨t, hbound, hstart, hband, hready, hfar⟩ :=
    ((eventually_gt_atTop bound).and ((eventually_gt_atTop (start i)).and
      ((eventually_gt_atTop B.start).and (ready.and farReady)))).exists
  let z := atHeight sign t (B.good t)
  have re : z.re = t := by simp [z, Hilbert16.FlagContours.atHeight_re]
  have height : signedHeight sign z = B.good t := by
    simp [z, Hilbert16.FlagContours.signedHeight_atHeight]
  have ordered := B.ordered t hband
  have collar := B.collar_positive t hband
  have side := B.side_positive t hband
  have domain : z ∈ B.domain := by
    change B.start < z.re ∧ B.lower z.re < signedHeight sign z ∧ signedHeight sign z < B.upper z.re
    rw [re, height]
    exact ⟨hband, by linarith [ordered.1], by linarith [ordered.2.1, ordered.2.2]⟩
  have fringe : z ∈ B.fringe := by
    change z ∈ B.domain ∧ B.good z.re - B.collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ B.side z.re
    rw [re, height]
    exact ⟨domain, sub_lt_self _ collar, by linarith [ordered.2.1]⟩
  have positive : 0 < signedHeight sign z := height.symm ▸ (B.collar_small t hband).1
  let sample : ComparisonSample tests far start :=
    ⟨i, sign, band, z, B.fringe_subset_belowSide fringe, positive,
      re.symm ▸ hstart, re.symm ▸ hready, re.symm ▸ hfar⟩
  exact ⟨sample, rfl, rfl, rfl, re.symm ▸ hbound, fringe⟩

/-- An eventually shifted background cannot be the reference of the
actual branch on that member. Source: `04-calculus.tex:795–812`. -/
theorem actualComparisonReference_rejects_shift
    (tests : ControlledPacketTests F b R ι) (i : ι) (j : Fin m)
    (different : ∀ᶠ t : ℝ in atTop, (tests.test i).path.referenceBackground t j ≠
      system.context.realBackgroundFunction
        (realOrdinaryGraphInput (packetRealSourcePath (tests.test i) t)
          (branch.value (packetRealSourcePath (tests.test i) t))) j) :
    ¬ Nonempty (RealImplicitReferenceFamily system room.problem branch tests) := by
  rintro ⟨reference⟩
  obtain ⟨t, later, wrong⟩ := ((eventually_gt_atTop (reference.start i)).and different).exists
  exact wrong (congrFun (reference.background i t later) j)

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P₀ : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P₀.core}
  {origin : RootCertificate P₀ A}
  {d : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {reg : Stage.Regular Y indices}
  {realRoom : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
  {realBranch : RealOrdinaryBranch realRoom.problem}
  {graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) realRoom realBranch}

/-- The cofinal anchored source family gives actual sheets of the
original equations on the selected graph, at arbitrarily late points
of each owning fringe, read with the primitive determination of the mark
(the mark itself in the first band).
Source: `04-calculus.tex:34–77,816–817,839–869,927–939,998–1004`. -/
theorem CoversComparisonRequest.anchoredSheets
    {previous broad identify N : ℕ} {request : PacketRequest m n k b}
    (receipt : CoversComparisonRequest (H := H) graph previous broad identify N request) :
    ∃ (plan : QuantitativePacketPlan request) (tests : ControlledPacketTests F b plan.working ℕ)
      (sub : ℕ → ℕ), StrictMono sub ∧
      (∀ a, packetRealSourcePath (tests.test a) (tests.test a).workingAnchor =
        eraseGraphState (B.point (sub a))) ∧
      ∀ a sign band t, ∃ (z : ℂ) (mark : graph.Lift)
        (rep : VectorRepresentativeAt (graph.atDepth sign band.castSucc) mark ((tests.test a).input z))
        (sheet : TestedSheet (Stage.problem Y indices H.ready reg) sign band ((tests.test a).input z)),
        t < z.re ∧ 0 < signedHeight sign z ∧ z ∈ ((tests.test a).geometry.room sign band).fringe ∧
        (Stage.system Y indices H.ready reg).context.primitiveLift sheet.lift =
          graph.primitiveLift mark ∧
        (band = (Stage.system Y indices H.ready reg).context.firstBand →
          sheet.lift = graph.erase mark) ∧
        sheet.graph =ᶠ[𝓝 ((tests.test a).input z)] (graph.atDepth sign band.castSucc).value rep.representative := by
  obtain ⟨plan, _, _, _, cofinal, _⟩ := receipt
  obtain ⟨tests, sub, _, _, _, admission, strict, anchors, reference, _, oldTests, flags, seed, trials⟩ :=
    cofinal
  obtain ⟨far, _, _, _, _, _, _, _, _, expressions, marks, _, _, roots, _⟩ := trials
  refine ⟨plan, tests, sub, strict, anchors, ?_⟩
  intro i sign band t
  obtain ⟨start, _, _, real⟩ := OriginalComparisonReferenceAt.eventually (H := H) admission seed.1 i
  obtain ⟨a, ai, as, ab, late, fringe⟩ :=
    ComparisonSample.onGood tests far (fun i => (tests.test i).workingAnchor)
      expressions i sign band (max t start)
  rcases a with ⟨i', s', b', z, inBand, positive, after, ready, farther⟩
  dsimp only at ai as ab late
  subst i'
  subst s'
  subst b'
  let a : ReadyComparisonSample (H := H) graph tests flags far :=
    ⟨⟨i, sign, band, z, inBand, positive,
        (sub_le_self _ plan.working.backstep_nonnegative).trans after.le, ready, farther⟩,
      real z.re ((le_max_right _ _).trans_lt late)⟩
  obtain ⟨rep, _, _⟩ := (roots a).fixed_graph
  obtain ⟨sheet, primitive, marked, germ⟩ := graph.sheet sign band rep.representative _ rep.contains
  exact ⟨z, marks i sign band, rep, sheet, (le_max_left _ _).trans_lt late, positive, fringe,
    primitive.trans (congrArg graph.primitiveLift rep.same_lift),
    fun first => (marked first).trans (congrArg graph.erase rep.same_lift), germ⟩

#print axioms ComparisonSample.onGood
#print axioms actualComparisonReference_rejects_shift
#print axioms CoversComparisonRequest.anchoredSheets

end Hilbert16.CleanRoom
