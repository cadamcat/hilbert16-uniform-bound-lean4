import Mathlib.Topology.Connected.LocallyConnected
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.RateTransport
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleComponent
/-!
Closed-column admission controls the entire closure of a preceding
rectangle pullback. Its angular tube walls miss the closed phase strip,
so the selected component has only coordinate edges and real-column
frontier pieces. Source: §3, lines 959–981.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.BoundedSlopeSuppression

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The existing actual preceding logarithm is analytic on a neighborhood
of the whole proxy closure. -/
theorem analyticOnNhd_proxy_preceding_logarithm (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) :
    AnalyticOnNhd ℂ (B.logarithm i (previousLevel p hp)) (closure (B.domain i)) := by
  apply B.logarithm_holomorphic i (previousLevel p hp)
  right
  dsimp only [previousLevel]
  omega

/-- Every admitted subdomain automatically has the analytic and closure
continuity input for the preceding-coordinate rectangle weight. -/
theorem diffContOnCl_proxy_preceding_logarithm (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) {U : Set ℂ} (hU : U ⊆ B.domain i) :
    DiffContOnCl ℂ (B.logarithm i (previousLevel p hp)) U := by
  have h := analyticOnNhd_proxy_preceding_logarithm B i hp
  exact ⟨h.differentiableOn.mono (hU.trans subset_closure), h.continuousOn.mono (closure_mono hU)⟩


/-- Open real columns give an open rectangle pullback. The physical tube
inequality is expressed as a continuous product on the actual domain. -/
theorem isOpen_precedingTubeRectangle (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) {columns : Set ℝ} (hcolumns : IsOpen columns)
    (X₀ B₁ W : ℝ) : IsOpen (precedingTubeRectangle B i hp columns X₀ B₁ W) := by
  let rect : Set ℂ := {w | X₀ - 1 < w.re ∧ w.re < B₁ * X₀ ∧ |w.im| < W}
  have hrect : IsOpen rect :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hlog : ContinuousOn (B.logarithm i (previousLevel p hp)) (B.domain i) :=
    (analyticOnNhd_proxy_preceding_logarithm B i hp).continuousOn.mono subset_closure
  have hproduct : Continuous (fun z : ℂ =>
      |z.im| * (A.test i).path.rate (previousLevel p hp) z.re) :=
    Complex.continuous_im.abs.mul
      ((continuous_path_rate (A.test i).path (previousLevel p hp)).comp Complex.continuous_re)
  have heq : precedingTubeRectangle B i hp columns X₀ B₁ W =
      ((B.domain i ∩ B.logarithm i (previousLevel p hp) ⁻¹' rect) ∩
        Complex.re ⁻¹' columns) ∩
        {z : ℂ | |z.im| * (A.test i).path.rate (previousLevel p hp) z.re < 2 * W} := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨⟨hz.1, hz.2.2.2⟩, hz.2.1⟩,
        (lt_div_iff₀ (rate_pos_of_proxy_mem B (previousLevel p hp) hz.1)).mp hz.2.2.1⟩
    · rintro ⟨⟨⟨hz, hrectz⟩, hcolumn⟩, htube⟩
      exact ⟨hz, hcolumn,
        (lt_div_iff₀ (rate_pos_of_proxy_mem B (previousLevel p hp) hz)).mpr htube, hrectz⟩
  rw [heq]
  exact ((hlog.isOpen_inter_preimage (B.domain_open i) hrect).inter
    (hcolumns.preimage Complex.continuous_re)).inter (isOpen_lt hproduct continuous_const)

/-- Continuous physical heights and proxy coordinates satisfy the closed
rectangle inequalities at every point of the pullback closure. -/
theorem closure_precedingTubeRectangle_bounds (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {columns : Set ℝ} {X₀ B₁ W : ℝ} {z : ℂ}
    (hz : z ∈ closure (precedingTubeRectangle B i hp columns X₀ B₁ W)) :
    z.re ∈ closure columns ∧
      |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ 2 * W ∧
      X₀ - 1 ≤ (B.logarithm i (previousLevel p hp) z).re ∧
      (B.logarithm i (previousLevel p hp) z).re ≤ B₁ * X₀ ∧
      |(B.logarithm i (previousLevel p hp) z).im| ≤ W := by
  let U := precedingTubeRectangle B i hp columns X₀ B₁ W
  have hsub : U ⊆ B.domain i := fun w hw => hw.1
  have hlog : ContinuousOn (B.logarithm i (previousLevel p hp)) (closure U) :=
    (analyticOnNhd_proxy_preceding_logarithm B i hp).continuousOn.mono (closure_mono hsub)
  have hre := Complex.continuous_re.comp_continuousOn hlog
  have him := (Complex.continuous_im.comp_continuousOn hlog).abs
  have hcolumn : z.re ∈ closure columns :=
    closure_minimal (s := U) (t := Complex.re ⁻¹' closure columns)
      (fun w hw => subset_closure hw.2.1)
      (isClosed_closure.preimage Complex.continuous_re) hz
  have hproduct : Continuous (fun w : ℂ =>
      |w.im| * (A.test i).path.rate (previousLevel p hp) w.re) :=
    Complex.continuous_im.abs.mul
      ((continuous_path_rate (A.test i).path (previousLevel p hp)).comp Complex.continuous_re)
  refine ⟨hcolumn, ?_, ?_, ?_, ?_⟩
  · exact le_on_closure (s := U) (fun w hw =>
      ((lt_div_iff₀ (rate_pos_of_proxy_mem B (previousLevel p hp) hw.1)).mp hw.2.2.1).le)
      hproduct.continuousOn continuousOn_const hz
  · exact le_on_closure (s := U) (fun w hw => hw.2.2.2.1.le) continuousOn_const hre hz
  · exact le_on_closure (s := U) (fun w hw => hw.2.2.2.2.1.le) hre continuousOn_const hz
  · exact le_on_closure (s := U) (fun w hw => hw.2.2.2.2.2.le) him continuousOn_const hz

/-- Once the closure is admitted and strictly inside the physical tube,
the component frontier consists only of rectangle edges or real-column
frontier points. -/
theorem frontier_precedingTubeRectangle_component_edges (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {columns : Set ℝ} (hcolumns : IsOpen columns)
    {X₀ B₁ W : ℝ}
    (hadmitted : closure (precedingTubeRectangle B i hp columns X₀ B₁ W) ⊆ B.domain i)
    (htube : ∀ z ∈ closure (precedingTubeRectangle B i hp columns X₀ B₁ W),
      |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re)
    (a : ℂ) {z : ℂ}
    (hz : z ∈ frontier (connectedComponentIn (precedingTubeRectangle B i hp columns X₀ B₁ W) a)) :
    z.re ∈ frontier columns ∨
      (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
      (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
      |(B.logarithm i (previousLevel p hp) z).im| = W := by
  let U := precedingTubeRectangle B i hp columns X₀ B₁ W
  have hopen : IsOpen U := isOpen_precedingTubeRectangle B i hp hcolumns X₀ B₁ W
  have hzclosure : z ∈ closure U :=
    closure_mono (connectedComponentIn_subset U a) (frontier_subset_closure hz)
  have hout : z ∉ U := by
    intro hzU
    have hcomponent : IsOpen (connectedComponentIn U a) := hopen.connectedComponentIn
    obtain ⟨w, hwz, hwa⟩ := mem_closure_iff.mp hz.1 _ hopen.connectedComponentIn
      (mem_connectedComponentIn hzU)
    have hzcomponent : z ∈ connectedComponentIn U a := by
      rw [connectedComponentIn_eq hwa, ← connectedComponentIn_eq hwz]
      exact mem_connectedComponentIn hzU
    exact hz.2 (by rwa [hcomponent.interior_eq])
  obtain ⟨hcol, _, hlo, hhi, hphase⟩ := closure_precedingTubeRectangle_bounds B hp hzclosure
  by_cases hcolfront : z.re ∈ frontier columns
  · exact Or.inl hcolfront
  right
  by_cases hleft : (B.logarithm i (previousLevel p hp) z).re = X₀ - 1
  · exact Or.inl hleft
  right
  by_cases hright : (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀
  · exact Or.inl hright
  right
  by_contra hphaseNe
  have hcolmem : z.re ∈ columns := by
    rw [closure_eq_self_union_frontier] at hcol
    exact hcol.resolve_right hcolfront
  exact hout ⟨hadmitted hzclosure, hcolmem, htube z hzclosure,
    lt_of_le_of_ne hlo (Ne.symm hleft), lt_of_le_of_ne hhi hright,
    lt_of_le_of_ne hphase hphaseNe⟩

/-- Closed real-column guards place the dependent rectangle closure in
the actual domain, exclude both angular tube walls, and classify all frontier pieces
of every selected component under one common threshold and slope cutoff. -/
theorem exists_dependent_preceding_rectangle_closure_frontier (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (columns : Set ℝ) (X₀ B₁ : ℝ),
        IsOpen columns → PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ closure columns, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (closure (precedingTubeRectangle B i hp columns X₀ B₁ W) ⊆ centralCoupledTargets B i) ∧
        (∀ z ∈ closure (precedingTubeRectangle B i hp columns X₀ B₁ W),
          |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) ∧
        ∀ a z, z ∈ frontier
          (connectedComponentIn (precedingTubeRectangle B i hp columns X₀ B₁ W) a) →
          z.re ∈ frontier columns ∨
            (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
            (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
            |(B.logarithm i (previousLevel p hp) z).im| = W := by
  obtain ⟨far, M, hM, hM64, hbase, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q base hW hε hεW
  refine ⟨far, M, hM, hM64, hbase, ?_⟩
  intro i hp columns X₀ B₁ hcolumns hdep hguards
  have hclosed : ∀ z ∈ closure (precedingTubeRectangle B i hp columns X₀ B₁ W),
      z ∈ centralCoupledTargets B i ∧
      |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re := by
    intro z hz
    obtain ⟨hcol, hproduct, _, _, hphase⟩ := closure_precedingTubeRectangle_bounds B hp hz
    obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards z.re hcol
    have hrate := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) z.re
      (by rwa [(B.narrowing i).geometry.common_start])
    have hheight := (le_div_iff₀ hrate).mpr hproduct
    have h := hgeometry i hp z hdep hstart hready hmargin hslope hheight
    refine ⟨h.2.2.2.1, ?_⟩
    by_contra hnot
    have heq := le_antisymm hheight (le_of_not_gt hnot)
    exact (not_lt_of_ge hphase) (h.2.2.2.2 heq)
  refine ⟨fun z hz => (hclosed z hz).1, fun z hz => (hclosed z hz).2, ?_⟩
  intro a z hz
  exact frontier_precedingTubeRectangle_component_edges B hp hcolumns
    (fun w hw => (hclosed w hw).1.1) (fun w hw => (hclosed w hw).2) a hz

end Hilbert16.PackageProofs.WideRectangleUpgrade
