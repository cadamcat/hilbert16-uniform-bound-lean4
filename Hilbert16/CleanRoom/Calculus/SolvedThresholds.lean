import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedFarPoints
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Common thresholds of the far columns of a family

The rate and gap part of a threshold is common to every family, and readiness for it gives the rate and gap
inequalities of the threshold.
Beyond one common threshold the upward points of the usable bands of a family served by the graph are far targets
over the real branch, and the logarithms of determinations close to those of the geometries are close to them.
Source: `04-calculus.tex:46–77,675–687,795–849`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The rate and gap comparisons of a threshold. -/
def rateGapPart (H : RateThreshold m) : RateThreshold m :=
  ⟨H.comparisons.filter fun e => @decide (RateGapExpression e.1) (Classical.propDecidable _)⟩

theorem commonFar_rateGapPart {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : CommonFar A (rateGapPart H) := by
  intro e he
  exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he).2

theorem rateGapPart_ready {H : RateThreshold m} {P : FreePath F} {u : ℝ} (h : (rateGapPart H).Ready P u) :
    RateReady H P u := by
  intro e he shape
  exact h e (List.mem_filter.mpr ⟨he, @decide_eq_true _ (Classical.propDecidable _) shape⟩)

/-- Beyond one common threshold the logarithms of determinations whose backgrounds are close to those of the geometry
of a member, to the ninth power of the height, are close to its logarithms.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_logsReady {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i sign j z, H.Ready (A.test i).path z.re →
      z ∈ ((A.test i).geometry.room sign j).domain →
      ∀ D : BandDetermination (A.test i).path, z ∈ D.domain →
      (∀ l, j ≤ l → ‖D.background z l - ((A.test i).geometry.determination sign j).background z l‖ ≤
        L * |z.im| ^ 9) →
      ∀ l, j ≤ l → ‖D.logarithm l z - ((A.test i).geometry.determination sign j).logarithm l z‖ ≤
        ε / ((1 + (A.test i).path.referenceLog j z.re) ^ 6 * (A.test i).path.rate j z.re) := by
  choose H common close using fun j : Fin m => controlledFamily_logPerturbation_of_order A j 6 1 hL hε
  obtain ⟨far, commonF, weaker⟩ := exists_commonFar_finite A H common
  refine ⟨far, commonF, fun i sign j z ready room D hD bg l jl => ?_⟩
  have h := close j i sign z room (weaker j _ _ ready) (A.test i).path D hD rfl bg l jl
  rwa [pow_one] at h

variable {Tag : Type} {q : ℕ} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Beyond one common threshold, the upward points of the usable bands of a family served by the graph are far
targets over the real branch. Source: `04-calculus.tex:46–77,675–687,795–849`. -/
theorem farUpward_threshold {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {V : Set (Space n)} (fam : G.Family A) (fit : G.InBox Q V) {far : RateThreshold m} (common : CommonFar A far)
    {Φ : ι → Bool → Fin m → ℂ → Prop}
    (solved : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      ChartTarget S.context.freeDomain A far i z → BranchColumn W.chart G.room G.wide V (A.test i) z.re →
      packetRealSourcePath (A.test i) z.re ∈ G.actual.problem.sourceDomain → Φ i sign j z) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i sign j z, H.Ready (A.test i).path z.re →
      z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Φ i sign j z := by
  obtain ⟨farP, commonP, points⟩ := fam.exists_points fit
  refine ⟨⟨far.comparisons ++ (farP.comparisons ++ (rateGapPart A.threshold).comparisons)⟩,
    common.append (commonP.append (commonFar_rateGapPart A A.threshold)), fun i sign j z ready usable upward => ?_⟩
  obtain ⟨readyFar, ready'⟩ := (RateThreshold.ready_append far
    ⟨farP.comparisons ++ (rateGapPart A.threshold).comparisons⟩).mp ready
  obtain ⟨readyP, readyRG⟩ := (RateThreshold.ready_append farP (rateGapPart A.threshold)).mp ready'
  have cut : (A.test i).workingAnchor - Q.backstep < z.re := (A.test i).cut_lt_re_of_mem_room usable.1
  have range : Blueprint.complexify ((A.test i).ordinary.real_reference z.re) ∈ Q.ordinary.larger := by
    have h := (A.test i).room_ordinary_range
      ((A.test i).root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut)
    rw [(A.test i).ordinary.real_agreement z.re h.1] at h
    exact h.2
  have point := points far i sign j z usable upward readyP readyFar range
  exact solved i sign j z usable upward ⟨⟨cut.le, rateGapPart_ready readyRG, readyFar⟩, range, fam.free i z.re cut.le⟩
    point.column point.inside

end SheetGraph

end Hilbert16.CleanRoom
