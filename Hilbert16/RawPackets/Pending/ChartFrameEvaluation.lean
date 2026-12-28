import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Evaluations of a chart-frame packet on covered chart tests -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

/-- Representatives of equal lifted functions: a representative of the second function
gives one of the first with the same tag, domain and values. -/
private theorem lifted_representative_transport {Tag : Type} {d : ℕ}
    {G H : LiftedFunction Tag d} (h : G = H) (ρ : H.Representative) :
    ∃ σ : G.Representative, G.tag σ = H.tag ρ ∧ G.domain σ = H.domain ρ ∧
      G.value σ = H.value ρ := by
  subst h
  exact ⟨ρ, rfl, rfl, rfl⟩

/-- A packet in the chart frame of `E` has an evaluation on every chart test whose rooms lie in
the ordinary chart preimage of `E` and are covered by its raw functions beyond a ready
threshold: raw labels by their covering representatives in the band lifts of the path,
backgrounds, background raw labels and logarithms by the frame's global formulas, and no cutoff
domains. Its background raw labels are the frame's formulas on the whole ordinary chart preimage.
Source: `04-calculus.tex:90–173`; `03-separation.tex:106–147`.
Proof sketch: the proof of `OneRateLayers.PathSupply.exists_chartEvaluation`
(OneRateLayers/PathSupply/ChartEvaluation.lean:89–), with `Q.core` in place of the dispersal's
core and `hroom` in place of the room inclusion that proof derives from `hchart`. Raw labels:
intersect each open angular domain with the points carrying a representative
of its lift. The common coverage threshold admits all requested band and fringe occurrences.
Background raw labels:
`Q.backgroundAtlas_frame` makes them `flagFrameBackgroundRaw E Q.regular`, whose domain is the
ordinary chart preimage of `E.domain`; backgrounds are background raw labels
(`PacketCore.background_raw_identity`). Logarithms: `Q.logarithm_frame` and
`flagLogarithms_chartInput` on the chart domain (`hdet`, `hlog`, `hsmall`). Cutoffs: empty
domains. The jet identity of `ChartFrameBackgroundEvaluation` is the background raw jet of the
frame formula at `t.input z`, as in the dispersal proof. -/
theorem ChartFramePacket.exists_chartFrameEvaluation
    {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (Q : ChartFramePacket A word E V) {W : PacketRequest m n k b}
    (t : PacketTest F n b W)
    (hroom : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain)
    {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ t.ordinary.value U)
    (hsmall : ∀ z ∈ t.path.domain, t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z)
    (hdet : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value U hU hf)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z)
    (H : RateThreshold m) (hcov : ChartRawCovered Q.core.toPacketAtlas t H)
    (hready : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) :
    ∃ Ev : PacketEvaluation Q.core t, Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartFrameBackgroundEvaluation E Q.regular Ev := by
  classical
  have hraw : ∀ (l : Fin m) (sign : Bool) (α : PacketLabel m),
      (Q.core.backgroundAtlas l).raw sign α = flagFrameBackgroundRaw E Q.regular l α := by
    intro l sign α
    rw [congrFun Q.backgroundAtlas_frame l]
    rfl
  have hbg : ∀ (sign : Bool) (j l : Fin m),
      Q.core.background sign j l = flagFrameBackgroundRaw E Q.regular l ⟨j.castSucc, 0⟩ := by
    intro sign j l
    rw [Q.core.background_raw_identity, hraw]
  have hlogEq : ∀ (sign : Bool) (j l : Fin m),
      Q.core.logarithm sign j l = flagFrameLogarithm E Q.regular l := by
    intro sign j l
    rw [Q.logarithm_frame]
  have hframe0 : ∀ (l j : Fin m) (ρ : FlagLift F) (x : ComplexSpace (n + k)),
      (flagFrameBackgroundRaw E Q.regular l ⟨j.castSucc, 0⟩).value ρ x =
        E.background (complexOrdinaryPart x) l := by
    intro l j ρ x
    simp [flagFrameBackgroundRaw]
  have hord : ∀ z, complexOrdinaryPart (t.input z) = t.ordinary.value z := fun z =>
    complexOrdinaryPart_chartInput t.path t.ordinary.value z
  have hroomDom : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      z ∈ chartDomain E t.path t.ordinary.value U := by
    intro sign j z hz
    have h := t.geometry.domain_inside sign j hz
    rw [hdet] at h
    exact h
  let P := t.path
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
  -- background and logarithm formulas of the frame, on the room of each band
  let background := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (Q.core.background sign j l) (t.geometry.room sign j).domain t.input (flagBandLift t.path j)
    (fun z _ => by
      obtain ⟨σ, htag, hdom, -⟩ :=
        lifted_representative_transport (hbg sign j l) (flagBandLift t.path j)
      refine ⟨univ, σ, isOpen_univ, mem_univ _, htag, fun w hw => ?_⟩
      rw [hdom]
      show complexOrdinaryPart (t.input w) ∈ E.domain
      rw [hord]
      exact (hroom sign j hw.2).2)
  let logarithm := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (Q.core.logarithm sign j l) (t.geometry.room sign j).domain t.input (flagBandLift t.path j)
    (fun _ _ => by
      obtain ⟨σ, htag, hdom, -⟩ :=
        lifted_representative_transport (hlogEq sign j l) (flagBandLift t.path j)
      refine ⟨univ, σ, isOpen_univ, mem_univ _, htag, fun w hw => ?_⟩
      rw [hdom]
      exact (flagLogarithms_chartInput E t.path t.ordinary.value hU hf hsmall
        (hroomDom sign j w hw.2) (hlog sign j w hw.2)).1)
  let backgroundRaw := fun l sign α => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    ((Q.core.backgroundAtlas l).raw sign α) (chartFramePreimage t E.domain) t.input
    (chartDepthLift t.path α.1) (fun _ _ => by
      obtain ⟨σ, htag, hdom, -⟩ :=
        lifted_representative_transport (hraw l sign α) (chartDepthLift t.path α.1)
      refine ⟨univ, σ, isOpen_univ, mem_univ _, htag, fun w hw => ?_⟩
      rw [hdom]
      show complexOrdinaryPart (t.input w) ∈ E.domain
      rw [hord]
      exact hw.2.2)
  let cutoff := fun c => Hilbert16.PacketCalculus.evaluationOfLocalCoverage (Q.core.cutoff c)
    (∅ : Set ℂ) t.input (none : FlagLift F) (fun z hz => hz.elim)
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
    lift := fun _ j => flagBandLift t.path j
    root_lifts := rfl
    raw_lift := fun sign j α => chartDepthLift_castSucc t.path j
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := ?_
    logarithm_identity := ?_
    backgroundRawDomain := fun _ _ _ => chartFramePreimage t E.domain
    backgroundRawDomain_open := fun _ _ _ =>
      t.ordinary.holomorphic.continuousOn.isOpen_inter_preimage t.ordinary.domain_open E.domain_open
    backgroundRaw := backgroundRaw
    backgroundRaw_lift := fun l sign j α => chartDepthLift_castSucc t.path j
    terminalLift := fun _ => chartDepthLift t.path (Fin.last m)
    raw_terminal_lift := fun _ _ => rfl
    backgroundRaw_terminal_lift := fun _ _ _ => rfl
    background_zero_prefix := fun l sign j => hroom sign j
    background_zero_value := ?_
    requested_domains := ?_
    cutoffDomain := fun _ => ∅
    cutoff := cutoff }, rfl, ⟨hroom, ?_⟩⟩
  · intro sign j α hα z hz
    obtain ⟨r, hr, hdom⟩ := hcov sign ⟨j.castSucc, α⟩ z hz.2 (Or.inl ⟨j, α, rfl, hα, hz.1⟩)
    exact ⟨Or.inl (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨rfl, Or.inl hα⟩,
      t.ownerRegion_subset_domain sign j .band hz.1⟩⟩), ⟨⟨r, hdom, hr⟩⟩⟩
  · intro sign j l z hz
    show (background sign j l).jet [] z = _
    obtain ⟨σ, htag, hdom, hfun⟩ :=
      lifted_representative_transport (hbg sign j l) (flagBandLift t.path j)
    have hcon : t.input z ∈ (Q.core.background sign j l).domain σ := by
      rw [hdom]
      show complexOrdinaryPart (t.input z) ∈ E.domain
      rw [hord]
      exact (hroom sign j hz).2
    rw [Hilbert16.PacketCalculus.evaluation_jet_at_representative (background sign j l) hz
      (⟨σ, hcon, htag⟩ : RepresentativeAt (Q.core.background sign j l)
        (background sign j l).lift (t.input z)) [], hdet]
    show (Q.core.background sign j l).value σ (t.input z) = _
    rw [hfun, hframe0, hord]
    rfl
  · intro sign j l z hz
    show (logarithm sign j l).jet [] z = _
    obtain ⟨σ, htag, hdom, hfun⟩ :=
      lifted_representative_transport (hlogEq sign j l) (flagBandLift t.path j)
    have hl := flagLogarithms_chartInput E t.path t.ordinary.value hU hf hsmall
      (hroomDom sign j z hz) (hlog sign j z hz)
    have hcon : t.input z ∈ (Q.core.logarithm sign j l).domain σ := by
      rw [hdom]
      exact hl.1
    rw [Hilbert16.PacketCalculus.evaluation_jet_at_representative (logarithm sign j l) hz
      (⟨σ, hcon, htag⟩ : RepresentativeAt (Q.core.logarithm sign j l)
        (logarithm sign j l).lift (t.input z)) [], hdet]
    show (Q.core.logarithm sign j l).value σ (t.input z) = _
    rw [hfun]
    exact hl.2 l
  · intro l sign j word z hz
    exact LiftedEvaluation.sameSourceJet (Q.core.background_raw_identity sign j l).symm
      (backgroundRaw l sign ⟨j.castSucc, 0⟩) (background sign j l)
      (chartDepthLift_castSucc t.path j) (hroom sign j hz) hz word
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
      exact hroom u.sign u.owner (hreg z hz.1)
  · intro l sign α word z hz
    show (backgroundRaw l sign α).jet word z = _
    obtain ⟨σ, htag, hdom, hfun⟩ :=
      lifted_representative_transport (hraw l sign α) (chartDepthLift t.path α.1)
    have hcon : t.input z ∈ ((Q.core.backgroundAtlas l).raw sign α).domain σ := by
      rw [hdom]
      show complexOrdinaryPart (t.input z) ∈ E.domain
      rw [hord]
      exact hz.2
    rw [Hilbert16.PacketCalculus.evaluation_jet_at_representative (backgroundRaw l sign α) hz
      (⟨σ, hcon, htag⟩ : RepresentativeAt ((Q.core.backgroundAtlas l).raw sign α)
        (backgroundRaw l sign α).lift (t.input z)) word]
    show complexIndependentJet word (((Q.core.backgroundAtlas l).raw sign α).value σ) (t.input z) = _
    rw [hfun]
    rfl

end Hilbert16.Blueprint
