import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.DeterminationSampleValues
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.LeftCompleteReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Full evaluations of covered chart-frame tests -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology
variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- The frame's background and logarithm evaluations supply a flag seed
on the actual test rooms. No raw coverage is needed for this seed.
Source: 04-calculus.tex:93–122,141–173. -/
def chartFramePacket_flagEvaluation (Q : ChartFramePacket A word E V)
    {W : PacketRequest m n k b} (t : PacketTest F n b W)
    (rules : FollowsFreeRules t.path)
    (rooms : ChartTestRooms E t)
    (range : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → t.ordinary.value z ∈ E.domain)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) :
    PacketFlagEvaluation Q.core t := by
  classical
  set P := t.path with hP
  let U := t.ordinary.domain
  have hU : IsOpen U := t.ordinary.domain_open
  have hf : AnalyticOnNhd ℂ t.ordinary.value U := t.ordinary.holomorphic
  have hsmall : ∀ z ∈ P.domain, P.freeLog z (pathSmallestFree P) = Complex.exp z := by
    obtain ⟨l, equal, formula⟩ := followsFreeRules_smallest_global P rules
    have index : pathSmallestFree P = l :=
      F.freeNode.injective ((freeNode_pathSmallestFree P).trans equal.symm)
    intro z _
    rw [index]
    exact formula z
  have hord : ∀ z, complexOrdinaryPart (t.input z) = t.ordinary.value z := fun z =>
    complexOrdinaryPart_chartInput P t.ordinary.value z
  have hroomPre : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain :=
    fun sign j z hz => ⟨(t.room_ordinary_range hz).1, range sign j z hz⟩
  have hroomDom : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      z ∈ chartDomain E P t.ordinary.value U :=
    fun sign j z hz => ⟨t.geometry.path_domain sign j hz,
      (t.room_ordinary_range hz).1, range sign j z hz⟩
  have backgroundFormula : ∀ sign j l, Q.core.background sign j l =
      flagFrameBackgroundRaw E Q.regular l ⟨j.castSucc, 0⟩ := by
    intro sign j l
    rw [Q.core.background_raw_identity, Q.backgroundAtlas_frame]
    rfl
  have backgroundValue : ∀ sign j l z, z ∈ (t.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (Q.core.background sign j l) (flagBandLift P j) (t.input z),
        r.value = (t.geometry.determination sign j).background z l := by
    intro sign j l z hz
    rw [backgroundFormula]
    intro r
    change (if (0 : Space j.castSucc.val) = 0 then
      E.background (complexOrdinaryPart (t.input z)) l else 0) = _
    rw [if_pos rfl, hord]
    exact (rooms.1 sign j z hz l).symm
  have logarithmValue : ∀ sign j l z, z ∈ (t.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (Q.core.logarithm sign j l) (flagBandLift P j) (t.input z),
        r.value = (t.geometry.determination sign j).logarithm l z := by
    intro sign j l z hz
    rw [Q.logarithm_frame]
    intro r
    change flagLogarithms E r.representative (t.input z) l = _
    have tag : r.representative = flagBandLift P j := r.same_lift
    rw [tag]
    have hl := flagLogarithms_chartInput E P t.ordinary.value hU hf hsmall
      (hroomDom sign j z hz) (hlog sign j z hz)
    have values : (chartDetermination E P t.ordinary.value U hU hf).logarithm l z =
        (t.geometry.determination sign j).logarithm l z := by
      apply Eq.symm
      apply sameFreeLog_determination_values_at P P rfl
        (chartDetermination E P t.ordinary.value U hU hf)
        (t.geometry.determination sign j) z (hroomDom sign j z hz)
        (t.geometry.domain_inside sign j hz) ?_ l
      funext q
      exact (rooms.1 sign j z hz q).trans rfl
    exact (hl.2 l).trans values
  -- Global chart formulas provide all independent jets on these inputs.
  let background := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (Q.core.background sign j l) (t.geometry.room sign j).domain t.input (flagBandLift P j)
    (fun z _ => by
      rw [backgroundFormula]
      exact ⟨univ, flagBandLift P j, isOpen_univ, mem_univ _, rfl, fun w hw => by
        change complexOrdinaryPart (t.input w) ∈ E.domain
        rw [hord]; exact (hroomPre sign j hw.2).2⟩)
  let logarithm := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (Q.core.logarithm sign j l) (t.geometry.room sign j).domain t.input (flagBandLift P j)
    (fun z _ => by
      rw [Q.logarithm_frame]
      exact ⟨univ, flagBandLift P j, isOpen_univ, mem_univ _, rfl, fun w hw =>
        (flagLogarithms_chartInput E P t.ordinary.value hU hf hsmall (hroomDom sign j w hw.2)
          (hlog sign j w hw.2)).1⟩)
  let cutoff := fun c => Hilbert16.PacketCalculus.evaluationOfLocalCoverage (Q.core.cutoff c)
    (∅ : Set ℂ) t.input (none : FlagLift F) (fun z hz => hz.elim)
  refine {
    lift := fun _ j => flagBandLift P j
    root_lifts := rfl
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := ?_
    logarithm_identity := ?_
    cutoffDomain := fun _ => ∅
    cutoff := cutoff }
  · intro sign j l z hz
    obtain ⟨r, jet⟩ := (background sign j l).sample_representative hz
    exact (jet []).trans (backgroundValue sign j l z hz r)
  · intro sign j l z hz
    obtain ⟨r, jet⟩ := (logarithm sign j l).sample_representative hz
    exact (jet []).trans (logarithmValue sign j l z hz r)

/-- Construct a full evaluation from the chart frame's original formulas and
raw coverage on the admitted parts of the rooms. Only the selected ordinary inputs must lie
in the chart extension. Band determinations may differ away from their rooms. On each room the
chart backgrounds and retained free logarithms determine every dependent
logarithm by the triangular equations.
Source: 04-calculus.tex:90–173,223–241,704–713. -/
theorem chartFramePacket_evaluation (Q : ChartFramePacket A word E V)
    {W : PacketRequest m n k b} (t : PacketTest F n b W)
    (rules : FollowsFreeRules t.path)
    (rooms : ChartTestRooms E t)
    (range : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → t.ordinary.value z ∈ E.domain)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z)
    (H : RateThreshold m) (hcov : ChartRawCovered Q.core.toPacketAtlas t H)
    (hready : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) :
    ∃ Ev : PacketEvaluation Q.core t,
      Ev.domain = (fun sign α => {z | z ∈ chartRawDomain t sign α ∧
        Nonempty (RepresentativeAt (Q.core.raw sign α) (chartDepthLift t.path α.1) (t.input z))}) ∧
      Ev.backgroundRawDomain = (fun _ _ _ => chartFramePreimage t E.domain) ∧
      Ev.terminalLift = (fun _ => some t.path) ∧
      Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartFrameBackgroundEvaluation E Q.regular Ev := by
  classical
  let P := t.path
  let flag := chartFramePacket_flagEvaluation Q t rules rooms range hlog
  have hord : ∀ z, complexOrdinaryPart (t.input z) = t.ordinary.value z := fun z =>
    complexOrdinaryPart_chartInput P t.ordinary.value z
  have hroomPre : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain :=
    fun sign j z hz => ⟨(t.room_ordinary_range hz).1, range sign j z hz⟩
  have backgroundJet : ∀ l sign α word' z,
      ∀ r : RepresentativeAt ((Q.core.backgroundAtlas l).raw sign α)
        (chartDepthLift P α.1) (t.input z),
      complexIndependentJet word' (((Q.core.backgroundAtlas l).raw sign α).value r.representative)
          (t.input z) =
        complexIndependentJet word' ((flagFrameBackgroundRaw E Q.regular l α).value none)
          (t.input z) := by
    intro l sign α word' z
    rw [Q.backgroundAtlas_frame]
    intro r
    rfl
  -- raw labels: the covered part of each requested room
  let rawDom : Bool → PacketLabel m → Set ℂ := fun sign α =>
    {z | z ∈ chartRawDomain t sign α ∧
      Nonempty (RepresentativeAt (Q.core.raw sign α) (chartDepthLift P α.1) (t.input z))}
  have rawDom_open : ∀ sign α, IsOpen (rawDom sign α) := fun sign α =>
    representativeAt_isOpen_setOf (Q.core.raw sign α) (chartDepthLift P α.1)
      (isOpen_chartRawDomain t sign α)
      ((input_continuousOn t).mono (chartRawDomain_subset t sign α))
  have rawCover : ∀ sign α z, z ∈ rawDom sign α →
      Nonempty (RepresentativeAt (Q.core.raw sign α) (chartDepthLift P α.1) (t.input z)) :=
    fun _ _ _ hz => hz.2
  let raw := fun sign α => (Q.core.raw sign α).evaluationOfPointCoverage (rawDom sign α)
    (rawDom_open sign α) t.input
    ((input_continuousOn t).mono fun _ hz => chartRawDomain_subset t sign α hz.1)
    (chartDepthLift P α.1) (rawCover sign α)
  let backgroundRaw := fun l sign α => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    ((Q.core.backgroundAtlas l).raw sign α) (chartFramePreimage t E.domain) t.input
    (chartDepthLift P α.1)
    (fun z _ => by
      rw [Q.backgroundAtlas_frame]
      exact ⟨univ, chartDepthLift P α.1, isOpen_univ, mem_univ _, rfl, fun w hw => by
        change complexOrdinaryPart (t.input w) ∈ E.domain
        rw [hord]; exact hw.2.2⟩)
  refine ⟨{
    domain := rawDom
    domain_open := rawDom_open
    raw := raw
    coverageThreshold := H
    coverage_ready := (Filter.eventually_gt_atTop (t.geometry.room true Q.core.firstBand).start).mono
      fun u hu => by
        simpa using hready true Q.core.firstBand (u : ℂ)
          (t.geometry.root_ray Q.core.firstBand Q.core.firstBand_zero true u hu)
    requested_band := ?_
    lift := flag.lift
    root_lifts := flag.root_lifts
    raw_lift := fun sign j α => chartDepthLift_castSucc P j
    background := flag.background
    logarithm := flag.logarithm
    background_lift := flag.background_lift
    logarithm_lift := flag.logarithm_lift
    background_identity := flag.background_identity
    logarithm_identity := flag.logarithm_identity
    backgroundRawDomain := fun _ _ _ => chartFramePreimage t E.domain
    backgroundRawDomain_open := fun _ _ _ =>
      t.ordinary.holomorphic.continuousOn.isOpen_inter_preimage t.ordinary.domain_open E.domain_open
    backgroundRaw := backgroundRaw
    backgroundRaw_lift := fun l sign j α => chartDepthLift_castSucc P j
    terminalLift := fun _ => chartDepthLift P (Fin.last m)
    raw_terminal_lift := fun _ _ => rfl
    backgroundRaw_terminal_lift := fun _ _ _ => rfl
    background_zero_prefix := fun l sign j => hroomPre sign j
    background_zero_value := ?_
    requested_domains := ?_
    cutoffDomain := flag.cutoffDomain
    cutoff := flag.cutoff }, rfl, rfl, (by funext sign; exact chartDepthLift_last P),
      rfl, ⟨hroomPre, ?_⟩⟩
  · intro sign j α hα z hz
    obtain ⟨r, hr, hdom⟩ := hcov sign ⟨j.castSucc, α⟩ z hz.2 (Or.inl ⟨j, α, rfl, hα, hz.1⟩)
    exact ⟨Or.inl (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨rfl, Or.inl hα⟩,
      t.ownerRegion_subset_domain sign j .band hz.1⟩⟩), ⟨⟨r, hdom, hr⟩⟩⟩
  · intro l sign j word' z hz
    exact LiftedEvaluation.sameSourceJet (Q.core.background_raw_identity sign j l).symm
      (backgroundRaw l sign ⟨j.castSucc, 0⟩) (flag.background sign j l)
      (chartDepthLift_castSucc P j) (hroomPre sign j hz) hz word'
  · intro u hu
    have hreg : ∀ z, z ∈ t.ownerRegion u.sign u.owner u.region →
        z ∈ (t.geometry.room u.sign u.owner).domain :=
      fun z hz => t.ownerRegion_subset_domain u.sign u.owner u.region hz
    cases hn : u.backgroundNode with
    | none =>
      simp only
      intro hcase z hz
      have hrep : Nonempty (RepresentativeAt (Q.core.raw u.sign u.label)
          (chartDepthLift P u.label.1) (t.input z)) := by
        obtain ⟨r, hr, hdom⟩ := hcov u.sign u.label z hz.2
          (Or.inr ⟨u, hu, hn, rfl, rfl, hcase, hz.1⟩)
        exact ⟨⟨r, hdom, hr⟩⟩
      refine ⟨?_, hrep⟩
      rcases hcase with hown | ⟨hnext, hfr⟩ | hlast
      · have hj : u.owner.castSucc = u.label.1 := Fin.ext (by simpa using hown)
        exact Or.inl (mem_iUnion.2 ⟨u.owner, mem_iUnion.2
          ⟨⟨hj, Or.inr ⟨u, hu, rfl, rfl⟩⟩, hreg z hz.1⟩⟩)
      · by_cases hlt : u.owner.val + 1 < m
        · have hj : (⟨u.owner.val + 1, hlt⟩ : Fin m).castSucc = u.label.1 :=
            Fin.ext (by simpa using hnext)
          have hzf : z ∈ (t.geometry.room u.sign u.owner).fringe := by
            have h := hz.1
            rw [hfr] at h
            exact h
          exact Or.inl (mem_iUnion.2 ⟨⟨u.owner.val + 1, hlt⟩, mem_iUnion.2
            ⟨⟨hj, Or.inr ⟨u, hu, rfl, rfl⟩⟩, t.geometry.fringe_overlap u.sign u.owner hlt hzf⟩⟩)
        · have hl : u.label.1 = Fin.last m := Fin.ext (by simp; omega)
          exact Or.inr (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨⟨hu, rfl, rfl, hl⟩, hreg z hz.1⟩⟩)
      · have hl : u.label.1 = Fin.last m := Fin.ext (by simpa using hlast)
        exact Or.inr (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨⟨hu, rfl, rfl, hl⟩, hreg z hz.1⟩⟩)
    | some l =>
      simp only
      intro _ z hz
      exact hroomPre u.sign u.owner (hreg z hz.1)
  · intro l sign α word' z hz
    obtain ⟨r, jet⟩ := (backgroundRaw l sign α).sample_representative hz
    exact (jet word').trans (backgroundJet l sign α word' z r)

/-- The covered evaluation construction specializes to an all-free flag.
Source: 04-calculus.tex:90–173,223–241,704–713. -/
theorem chartFramePacket_allFree_evaluation (Q : ChartFramePacket A word E V)
    {W : PacketRequest m n k b} (t : PacketTest F n b W)
    (rules : FollowsFreeRules t.path) (allfree : ∀ j, j ∈ Set.range F.freeNode)
    (rooms : ChartTestRooms E t)
    (range : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → t.ordinary.value z ∈ E.domain)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z)
    (H : RateThreshold m) (hcov : ChartRawCovered Q.core.toPacketAtlas t H)
    (hready : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) :
    ∃ Ev : PacketEvaluation Q.core t,
      Ev.domain = (fun sign α => {z | z ∈ chartRawDomain t sign α ∧
        Nonempty (RepresentativeAt (Q.core.raw sign α) (chartDepthLift t.path α.1) (t.input z))}) ∧
      Ev.backgroundRawDomain = (fun _ _ _ => chartFramePreimage t E.domain) ∧
      Ev.terminalLift = (fun _ => some t.path) ∧
      Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartFrameBackgroundEvaluation E Q.regular Ev := by
  exact chartFramePacket_evaluation Q t rules rooms range hlog H hcov hready

end Hilbert16.InversePackets.DatumEstimates
