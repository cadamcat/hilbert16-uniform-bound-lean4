import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ChartFramePreparedEvaluation
import Hilbert16.ChartRoomContinuation.ChartFrameSampleRawCoverage
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.PathRetagging
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.FlagFreeLogExp
import Hilbert16.OneRateLayers.Pending.FlagLogAnalytic
import Hilbert16.OneRateLayers.Pending.FlagLogDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
/-! # Evaluation of the atoms at a retained chart-frame sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- Two chart determinations with the same free logarithms at the common
input have the same logarithm germs there. Each free logarithm exponentiates
to its coordinate, so its difference from the other branch vanishes on a
neighbourhood of the input. Source: `04-calculus.tex:141–158,223–241,663–694`. -/
private theorem chartLogarithms_same_germ
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {a b' : FlagLift F} {x : ComplexSpace (n + k)}
    (ha : x ∈ flagLogDomain E a) (hb : x ∈ flagLogDomain E b')
    (same : ∀ l, flagLogarithms E a x (F.freeNode l) = flagLogarithms E b' x (F.freeNode l))
    (j : Fin m) : (fun y => flagLogarithms E a y j) =ᶠ[𝓝 x] fun y => flagLogarithms E b' y j := by
  have coord (t : FlagLift F) (y : ComplexSpace (n + k)) (l : Fin k) :
      flagLogarithms E t y (F.freeNode l) = flagFreeLog t y l :=
    flagLogVector_free F _ _ l
  have free (l : Fin k) : (fun y => flagFreeLog a y l) =ᶠ[𝓝 x] fun y => flagFreeLog b' y l := by
    let f := fun y => flagLogarithms E a y (F.freeNode l)
    let g := fun y => flagLogarithms E b' y (F.freeNode l)
    have cf : ContinuousAt f x :=
      ((analyticOnNhd_flagLogarithms E a (F.freeNode l)) x ha).continuousAt
    have cg : ContinuousAt g x :=
      ((analyticOnNhd_flagLogarithms E b' (F.freeNode l)) x hb).continuousAt
    have gap : ContinuousAt (fun y => (f y - g y).im) x :=
      Complex.continuous_im.continuousAt.comp (cf.sub cg)
    have center : (f x - g x).im ∈ Ioo (-Real.pi) Real.pi := by
      change (flagLogarithms E a x (F.freeNode l) - flagLogarithms E b' x (F.freeNode l)).im ∈ _
      rw [same l, sub_self, Complex.zero_im]
      exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
    filter_upwards [(isOpen_flagLogDomain E a).mem_nhds ha,
      (isOpen_flagLogDomain E b').mem_nhds hb,
      gap.eventually_mem (isOpen_Ioo.mem_nhds center)] with y hya hyb close
    have expEq : Complex.exp (f y) = Complex.exp (g y) := by
      change Complex.exp (flagLogarithms E a y (F.freeNode l)) =
        Complex.exp (flagLogarithms E b' y (F.freeNode l))
      rw [coord, coord, exp_flagFreeLog a hya.1, exp_flagFreeLog b' hyb.1]
    have diff : f y - g y = 0 := by
      rw [← Complex.log_exp close.1 close.2.le, Complex.exp_sub, expEq,
        div_self (Complex.exp_ne_zero _), Complex.log_one]
    rw [← coord a, ← coord b']
    exact sub_eq_zero.mp diff
  filter_upwards [eventually_all.mpr free] with y equal
  change flagLogVector F (E.background (complexOrdinaryPart y)) (flagFreeLog a y) j =
    flagLogVector F (E.background (complexOrdinaryPart y)) (flagFreeLog b' y) j
  rw [funext equal]

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {R S : PacketRequest m n k b}
  {old : PacketTest F n b R} {next : PacketTest F n b S}

private theorem chartLog_value_of_representative (P : ChartFramePacket A word E V)
    {g : LiftedFunction (FlagLift F) (n + k)} {l : Fin m}
    (formula : g = flagFrameLogarithm E P.regular l)
    {tag : FlagLift F} {x : ComplexSpace (n + k)} (r : RepresentativeAt g tag x) :
    g.value r.representative = fun y => flagLogarithms E tag y l := by
  subst g
  have tagEq : r.representative = tag := r.same_lift
  change (fun y => flagLogarithms E r.representative y l) = _
  rw [tagEq]

private theorem chartLog_reference_at_sample (P : ChartFramePacket A word E V)
    {Q : PacketRequest m n k b} {test : PacketTest F n b Q}
    (ev : PacketEvaluation P.core test) (sign : Bool) (j : Fin m)
    {z : ℂ} (inside : z ∈ (test.geometry.room sign j).domain) (v : Fin k) :
    flagLogarithms E (ev.lift sign j) (test.input z) (F.freeNode v) = test.path.freeLog z v := by
  let l := F.freeNode v
  obtain ⟨r, jets⟩ := (ev.logarithm sign j l).sample_representative inside
  have tag := ev.logarithm_lift sign j l
  have repr := chartLog_value_of_representative P
    (congrFun (congrFun (congrFun P.logarithm_frame sign) j) l) r
  have identity := jets []
  rw [repr] at identity
  change (ev.logarithm sign j l).jet [] z =
    flagLogarithms E ((ev.logarithm sign j l).lift) (test.input z) l at identity
  calc
    flagLogarithms E (ev.lift sign j) (test.input z) l =
        flagLogarithms E ((ev.logarithm sign j l).lift) (test.input z) l :=
      congrArg (fun lift => flagLogarithms E lift (test.input z) l) tag.symm
    _ = (ev.logarithm sign j l).jet [] z := identity.symm
    _ = test.path.freeLog z v := (ev.logarithm_identity sign j l z inside).trans
      ((test.geometry.determination sign j).free_identity z
        (test.geometry.domain_inside sign j inside) v)

private theorem frameBackground_values (P : ChartFramePacket A word E V)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (r s : ((P.core.backgroundAtlas l).raw sign α).Representative) :
    ((P.core.backgroundAtlas l).raw sign α).value r =
      ((P.core.backgroundAtlas l).raw sign α).value s := by
  revert r s
  rw [P.backgroundAtlas_frame]
  intro r s
  rfl

/-- The selected frame test has a full evaluation preserving the requested
atom germs at its sample. The general raw coverage threshold is eventual.
The equal sample input gives the original raw germ and cutoff mark there.
Source: `04-calculus.tex:90–122,141–158,223–241,663–673,795–817`. -/
theorem chartFrameSelectedSample_evaluation_with_band_lifts (P : ChartFramePacket A word E V)
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ tag (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    (Ev : PacketEvaluation P.core old)
    (rules : FollowsFreeRules next.path) (rooms : ChartTestRooms E next)
    (range : ∀ sign j z, z ∈ (next.geometry.room sign j).domain → next.ordinary.value z ∈ E.domain)
    (logRegion : ∀ sign j z, z ∈ (next.geometry.room sign j).domain → ChartLogRegion next.path j z)
    (H : RateThreshold m) (numeric : ∀ e ∈ H.comparisons, ChartComparison e)
    (coverage : ChartRawCovered P.core.toPacketAtlas next H)
    {z : ℂ} (someRoom : ∃ sign j, z ∈ (old.geometry.room sign j).domain)
    (bands : ∀ sign j, z ∈ (old.geometry.room sign j).domain → z ∈ (next.geometry.room sign j).domain)
    (input : old.input z = next.input z) (free : old.path.freeLog z = next.path.freeLog z) :
    ∃ V' : PacketEvaluation P.core next,
      V'.coverageThreshold = H ∧ V'.lift = (fun _ j => flagBandLift next.path j) ∧
      ChartFrameBackgroundEvaluation E P.regular V' ∧
      ∀ a : PacketAtom P.core, z ∈ a.domain Ev →
        z ∈ a.domain V' ∧
        ∀ (r : RepresentativeAt a.function ((a.evaluation Ev).lift) (old.input z))
          (s : RepresentativeAt a.function ((a.evaluation V').lift) (next.input z)),
          a.function.value r.representative =ᶠ[𝓝 (old.input z)] a.function.value s.representative := by
  obtain ⟨cut, _, ready, _⟩ := PlannedFrom.coverage_cut next H numeric
  obtain ⟨base, _, backgroundDomains, threshold, _, baseLift, background⟩ :=
    chartFramePacket_evaluation_eventually P next rules rooms range logRegion H coverage
      ((eventually_gt_atTop cut).mono (fun u hu => ready u hu))
  obtain ⟨sign, j, sample⟩ := someRoom
  have kept := bands sign j sample
  have tested : z ∈ next.ordinary.domain ∩ next.path.domain :=
    ⟨(next.room_ordinary_range kept).1, next.geometry.path_domain sign j kept⟩
  obtain ⟨V', lift, _, unchangedBackground, keptThreshold, germs, frame⟩ := chartFrameSample_rawAndCutoff P copies Ev base tested input
  refine ⟨V', keptThreshold.trans threshold, lift.trans baseLift, frame background, ?_⟩
  intro atom inside
  cases atom with
  | raw side label =>
      exact germs _ (.inl ⟨side, label, rfl⟩) inside
  | cutoff c => exact germs _ (.inr ⟨c, rfl⟩) inside
  | backgroundRaw l side label =>
      have hd : z ∈ V'.backgroundRawDomain l side label := by
        rw [unchangedBackground, backgroundDomains]
        exact background.1 sign j kept
      exact ⟨hd, fun r s => Filter.EventuallyEq.of_eq
        (frameBackground_values P l side label r.representative s.representative)⟩
  | background side band l =>
      refine ⟨bands side band inside, fun r s => ?_⟩
      have values {g : LiftedFunction (FlagLift F) (n + k)}
          (formula : g = flagFrameBackgroundRaw E P.regular l ⟨band.castSucc, 0⟩)
          (r s : g.Representative) : g.value r = g.value s := by
        subst g
        rfl
      exact Filter.EventuallyEq.of_eq (values
        (by
          change P.core.background side band l = flagFrameBackgroundRaw E P.regular l ⟨band.castSucc, 0⟩
          rw [P.core.background_raw_identity, P.backgroundAtlas_frame] <;> rfl)
        r.representative s.representative)
  | logarithm side band l =>
      have newBand := bands side band inside
      refine ⟨newBand, fun r s => ?_⟩
      have oldTag := Ev.logarithm_lift side band l
      have newTag := V'.logarithm_lift side band l
      have domOld := chartFramePacket_logDomain_of_evaluation P Ev side band inside
      have domNew := chartFramePacket_logDomain_of_evaluation P V' side band newBand
      have formula := congrFun (congrFun (congrFun P.logarithm_frame side) band) l
      have oldRep := chartLog_value_of_representative P formula r
      have newRep := chartLog_value_of_representative P formula s
      change (P.core.logarithm side band l).value r.representative =ᶠ[𝓝 (old.input z)]
        (P.core.logarithm side band l).value s.representative
      rw [oldRep, newRep]
      change (fun y => flagLogarithms E ((Ev.logarithm side band l).lift) y l) =ᶠ[𝓝 (old.input z)]
        (fun y => flagLogarithms E ((V'.logarithm side band l).lift) y l)
      rw [oldTag, newTag]
      refine chartLogarithms_same_germ E domOld (input.symm ▸ domNew) (fun v => ?_) l
      rw [chartLog_reference_at_sample P Ev side band inside, input,
        chartLog_reference_at_sample P V' side band newBand, free]

theorem chartFrameSelectedSample_evaluation (P : ChartFramePacket A word E V)
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ tag (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    (Ev : PacketEvaluation P.core old)
    (rules : FollowsFreeRules next.path) (rooms : ChartTestRooms E next)
    (range : ∀ sign j z, z ∈ (next.geometry.room sign j).domain → next.ordinary.value z ∈ E.domain)
    (logRegion : ∀ sign j z, z ∈ (next.geometry.room sign j).domain → ChartLogRegion next.path j z)
    (H : RateThreshold m) (numeric : ∀ e ∈ H.comparisons, ChartComparison e)
    (coverage : ChartRawCovered P.core.toPacketAtlas next H)
    {z : ℂ} (someRoom : ∃ sign j, z ∈ (old.geometry.room sign j).domain)
    (bands : ∀ sign j, z ∈ (old.geometry.room sign j).domain → z ∈ (next.geometry.room sign j).domain)
    (input : old.input z = next.input z) (free : old.path.freeLog z = next.path.freeLog z) :
    ∃ V' : PacketEvaluation P.core next,
      V'.coverageThreshold = H ∧ ChartFrameBackgroundEvaluation E P.regular V' ∧
      ∀ a : PacketAtom P.core, z ∈ a.domain Ev →
        z ∈ a.domain V' ∧
        ∀ (r : RepresentativeAt a.function ((a.evaluation Ev).lift) (old.input z))
          (s : RepresentativeAt a.function ((a.evaluation V').lift) (next.input z)),
          a.function.value r.representative =ᶠ[𝓝 (old.input z)] a.function.value s.representative := by
  obtain ⟨V', threshold, _, frame, sample⟩ :=
    chartFrameSelectedSample_evaluation_with_band_lifts P copies Ev rules rooms range logRegion
      H numeric coverage someRoom bands input free
  exact ⟨V', threshold, frame, sample⟩

#print axioms chartFrameSelectedSample_evaluation_with_band_lifts
#print axioms chartFrameSelectedSample_evaluation

end Hilbert16.FramePolynomial.ChartRoomAssembly
