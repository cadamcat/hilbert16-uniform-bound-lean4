import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PacketCalculus.LiftedEvaluation
/-!
# Chart evaluations of covered chart tests

A test on a selected chart path whose rooms lie in the chart log region and
are covered by the raw functions of a chart dispersal beyond a ready threshold
has an evaluation of the chart core: raw labels by their covering
representatives in the band lifts of the path, backgrounds, background raw
labels and logarithms by their global chart formulas, and no cutoff domains.
Its background raw labels are the global chart formulas on the whole ordinary
chart preimage.

Source: `04-calculus.tex:90–173`; `03-separation.tex:106–147`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The lift of the raw labels of a given depth on a chart path: the band lift
of the path, and the path's own determination for terminal labels. -/
def chartDepthLift (P : FreePath F) (d : Fin (m + 1)) : FlagLift F :=
  if h : d.val < m then flagBandLift P ⟨d.val, h⟩ else some P

theorem chartDepthLift_castSucc (P : FreePath F) (j : Fin m) :
    chartDepthLift P j.castSucc = flagBandLift P j := by
  unfold chartDepthLift
  rw [dif_pos (by simp)]
  rfl

theorem chartDepthLift_last (P : FreePath F) : chartDepthLift P (Fin.last m) = some P := by
  unfold chartDepthLift
  rw [dif_neg (by simp)]

/-- The domain of a raw label of a request on a test: the room of its band when
the label is requested or used, and the rooms of the uses of a terminal label. -/
def chartRawDomain {R : PacketRequest m n k b} (t : PacketTest F n b R) (sign : Bool)
    (α : PacketLabel m) : Set ℂ :=
  (⋃ (j : Fin m) (_ : j.castSucc = α.1 ∧ ((sign, α) ∈ R.labels ∨
      ∃ u ∈ R.domainUses, u.sign = sign ∧ u.label = α)), (t.geometry.room sign j).domain) ∪
    ⋃ u ∈ {u | u ∈ R.domainUses ∧ u.sign = sign ∧ u.label = α ∧ α.1 = Fin.last m},
      (t.geometry.room sign u.owner).domain

theorem isOpen_chartRawDomain {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (sign : Bool) (α : PacketLabel m) : IsOpen (chartRawDomain t sign α) :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => BandRoom.isOpen_domain _).union
    (isOpen_biUnion fun _ _ => BandRoom.isOpen_domain _)

theorem chartRawDomain_subset {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (sign : Bool) (α : PacketLabel m) :
    chartRawDomain t sign α ⊆ t.ordinary.domain ∩ t.path.domain := by
  intro z hz
  rcases hz with hz | hz
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨_, hz⟩ := mem_iUnion.1 hj
    exact ⟨(t.room_ordinary_range hz).1, t.geometry.path_domain sign j hz⟩
  · obtain ⟨u, hu⟩ := mem_iUnion.1 hz
    obtain ⟨_, hz⟩ := mem_iUnion.1 hu
    exact ⟨(t.room_ordinary_range hz).1, t.geometry.path_domain sign u.owner hz⟩

/-- The input of a test is continuous where its ordinary test and path are defined. -/
theorem input_continuousOn {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    ContinuousOn T.input (T.ordinary.domain ∩ T.path.domain) := by
  have ho := T.ordinary.holomorphic.continuousOn.mono (inter_subset_left :
    T.ordinary.domain ∩ T.path.domain ⊆ T.ordinary.domain)
  have hf := T.path.freeLog_analytic.continuousOn.mono (inter_subset_right :
    T.ordinary.domain ∩ T.path.domain ⊆ T.path.domain)
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [PacketTest.input, Fin.append_left, Function.comp_def] using
      (continuous_apply i).comp_continuousOn ho
  · intro i
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using
      Complex.continuous_exp.comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

/-- The points of an open set whose image has a representative with a prescribed lift form an
open set. -/
theorem representativeAt_isOpen_setOf {Tag : Type} {N : ℕ} (g : LiftedFunction Tag N)
    (lift : Tag) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ComplexSpace N} (hf : ContinuousOn f U) :
    IsOpen {z | z ∈ U ∧ Nonempty (RepresentativeAt g lift (f z))} := by
  have hV : IsOpen (⋃ r ∈ {r | g.tag r = lift}, g.domain r) :=
    isOpen_biUnion fun r _ => g.domain_open r
  convert hf.isOpen_inter_preimage hU hV using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hz, ⟨r⟩⟩
    exact ⟨hz, r.representative, r.same_lift, r.contains⟩
  · rintro ⟨hz, r, hr, hx⟩
    exact ⟨hz, ⟨⟨r, hx, hr⟩⟩⟩

/-- The selected chart evaluation uses the prescribed common coverage threshold.
Source: 03-separation.tex:91–147,1335–1354 and 04-calculus.tex:46–77,95–109. -/
theorem exists_chartEvaluation_with_threshold (X : ChartDispersal A word array E) {W : PacketRequest m n k b}
    (hchart : W.ordinary.larger ⊆ E.domain) (t : PacketTest F n b W)
    {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ t.ordinary.value U)
    (hsmall : ∀ z ∈ t.path.domain, t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z)
    (hdet : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value U hU hf)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z)
    (H : RateThreshold m) (hcov : ChartCovered X.toFlagRawJet t H)
    (hready : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) :
    ∃ Ev : PacketEvaluation X.core t, Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev ∧ Ev.coverageThreshold = H := by
  classical
  set P := t.path with hP
  have hinput : ∀ z, t.input z = chartInput P t.ordinary.value z := fun _ => rfl
  have hord : ∀ z, complexOrdinaryPart (t.input z) = t.ordinary.value z := fun z =>
    complexOrdinaryPart_chartInput P t.ordinary.value z
  have hroomPre : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartPreimage t E.domain :=
    fun sign j z hz => ⟨(t.room_ordinary_range hz).1,
      hchart (t.room_ordinary_range hz).2⟩
  have hroomDom : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      z ∈ chartDomain E P t.ordinary.value U := by
    intro sign j z hz
    have h := t.geometry.domain_inside sign j hz
    rw [hdet] at h
    exact h
  -- raw labels: the covered part of each requested room
  let rawDom : Bool → PacketLabel m → Set ℂ := fun sign α =>
    {z | z ∈ chartRawDomain t sign α ∧
      Nonempty (RepresentativeAt (X.core.raw sign α) (chartDepthLift P α.1) (t.input z))}
  have rawDom_open : ∀ sign α, IsOpen (rawDom sign α) := fun sign α =>
    representativeAt_isOpen_setOf (X.core.raw sign α) (chartDepthLift P α.1)
      (isOpen_chartRawDomain t sign α)
      ((input_continuousOn t).mono (chartRawDomain_subset t sign α))
  have rawCover : ∀ sign α z, z ∈ rawDom sign α →
      Nonempty (RepresentativeAt (X.core.raw sign α) (chartDepthLift P α.1) (t.input z)) :=
    fun _ _ _ hz => hz.2
  let raw := fun sign α => (X.core.raw sign α).evaluationOfPointCoverage (rawDom sign α)
    (rawDom_open sign α) t.input
    ((input_continuousOn t).mono fun _ hz => chartRawDomain_subset t sign α hz.1)
    (chartDepthLift P α.1) (rawCover sign α)
  -- global chart formulas
  let background := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (X.core.background sign j l) (t.geometry.room sign j).domain t.input (flagBandLift P j)
    (fun z _ => ⟨univ, flagBandLift P j, isOpen_univ, mem_univ _, rfl, fun w hw => by
      change complexOrdinaryPart (t.input w) ∈ E.domain
      rw [hord]; exact (hroomPre sign j hw.2).2⟩)
  let logarithm := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (X.core.logarithm sign j l) (t.geometry.room sign j).domain t.input (flagBandLift P j)
    (fun z _ => ⟨univ, flagBandLift P j, isOpen_univ, mem_univ _, rfl, fun w hw =>
      (flagLogarithms_chartInput E P t.ordinary.value hU hf hsmall (hroomDom sign j w hw.2)
        (hlog sign j w hw.2)).1⟩)
  let backgroundRaw := fun l sign α => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    ((X.core.backgroundAtlas l).raw sign α) (chartPreimage t E.domain) t.input
    (chartDepthLift P α.1)
    (fun z _ => ⟨univ, chartDepthLift P α.1, isOpen_univ, mem_univ _, rfl, fun w hw => by
      change complexOrdinaryPart (t.input w) ∈ E.domain
      rw [hord]; exact hw.2.2⟩)
  let cutoff := fun c => Hilbert16.PacketCalculus.evaluationOfLocalCoverage (X.core.cutoff c)
    (∅ : Set ℂ) t.input (none : FlagLift F) (fun z hz => hz.elim)
  refine ⟨{
    domain := rawDom
    domain_open := rawDom_open
    raw := raw
    coverageThreshold := H
    coverage_ready := (Filter.eventually_gt_atTop (t.geometry.room true ⟨0, X.nodes_pos⟩).start).mono
      fun u hu => by
        simpa using hready true ⟨0, X.nodes_pos⟩ (u : ℂ)
          (t.geometry.root_ray ⟨0, X.nodes_pos⟩ rfl true u hu)
    requested_band := ?_
    lift := fun _ j => flagBandLift P j
    root_lifts := rfl
    raw_lift := fun sign j α => chartDepthLift_castSucc P j
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := ?_
    logarithm_identity := ?_
    backgroundRawDomain := fun _ _ _ => chartPreimage t E.domain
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
    cutoffDomain := fun _ => ∅
    cutoff := cutoff }, rfl, ⟨hroomPre, ?_⟩, rfl⟩
  · intro sign j α hα z hz
    obtain ⟨r, hr, hdom⟩ := hcov sign ⟨j.castSucc, α⟩ z hz.2 (Or.inl ⟨j, α, rfl, hα, hz.1⟩)
    exact ⟨Or.inl (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨rfl, Or.inl hα⟩,
      t.ownerRegion_subset_domain sign j .band hz.1⟩⟩), ⟨⟨r, hdom, hr⟩⟩⟩
  · intro sign j l z hz
    have r : RepresentativeAt (X.core.background sign j l) (background sign j l).lift (t.input z) :=
      ⟨flagBandLift P j, by
        change complexOrdinaryPart (t.input z) ∈ E.domain
        rw [hord]; exact (hroomPre sign j hz).2, rfl⟩
    rw [Hilbert16.PacketCalculus.evaluation_jet_at_representative _ hz r [], hdet]
    change (if (0 : Space j.castSucc.val) = 0 then
      E.background (complexOrdinaryPart (t.input z)) l else 0) = E.background (t.ordinary.value z) l
    rw [if_pos rfl, hord]
  · intro sign j l z hz
    have hl := flagLogarithms_chartInput E P t.ordinary.value hU hf hsmall (hroomDom sign j z hz)
      (hlog sign j z hz)
    let r : RepresentativeAt (X.core.logarithm sign j l) (logarithm sign j l).lift (t.input z) :=
      ⟨flagBandLift P j, hl.1, rfl⟩
    rw [Hilbert16.PacketCalculus.evaluation_jet_at_representative _ hz r [], hdet]
    exact hl.2 l
  · intro l sign j word' z hz
    exact LiftedEvaluation.sameSourceJet (X.core.background_raw_identity sign j l).symm
      (backgroundRaw l sign ⟨j.castSucc, 0⟩) (background sign j l)
      (chartDepthLift_castSucc P j) (hroomPre sign j hz) hz word'
  · intro u hu
    have hreg : ∀ z, z ∈ t.ownerRegion u.sign u.owner u.region →
        z ∈ (t.geometry.room u.sign u.owner).domain :=
      fun z hz => t.ownerRegion_subset_domain u.sign u.owner u.region hz
    cases hn : u.backgroundNode with
    | none =>
      simp only
      intro hcase z hz
      have hrep : Nonempty (RepresentativeAt (X.core.raw u.sign u.label)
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
    have r : RepresentativeAt ((X.core.backgroundAtlas l).raw sign α)
        (backgroundRaw l sign α).lift (t.input z) :=
      ⟨chartDepthLift P α.1, by
        change complexOrdinaryPart (t.input z) ∈ E.domain
        rw [hord]; exact hz.2, rfl⟩
    exact Hilbert16.PacketCalculus.evaluation_jet_at_representative _ hz r word'

/-- A chart evaluation of a covered chart test.
Source: `04-calculus.tex:90–173`; `03-separation.tex:106–147`. -/
theorem exists_chartEvaluation (X : ChartDispersal A word array E) {W : PacketRequest m n k b}
    (hchart : W.ordinary.larger ⊆ E.domain) (t : PacketTest F n b W)
    {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ t.ordinary.value U)
    (hsmall : ∀ z ∈ t.path.domain, t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z)
    (hdet : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value U hU hf)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z)
    (H : RateThreshold m) (hcov : ChartCovered X.toFlagRawJet t H)
    (hready : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) :
    ∃ Ev : PacketEvaluation X.core t, Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := by
  obtain ⟨Ev, hl, hE, _⟩ := exists_chartEvaluation_with_threshold X hchart t hU hf hsmall hdet
    hlog H hcov hready
  exact ⟨Ev, hl, hE⟩

end Hilbert16.OneRateLayers.PathSupply
