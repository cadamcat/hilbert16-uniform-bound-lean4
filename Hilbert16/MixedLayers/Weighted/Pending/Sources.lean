import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Growth
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound
import Hilbert16.MixedLayers.Weighted.Pending.Sources.Assemble
import Hilbert16.MixedLayers.Weighted.Pending.Sources.Supported
import Hilbert16.MixedLayers.Weighted.Pending.Sources.TerminalLoss
import Hilbert16.MixedLayers.Weighted.Pending.TerminalRawJet
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
/-! # Supported sources of weighted charge charts -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem coordinateRule_real_derivative_ne {d : ℕ} (i : Fin d) (x : ComplexSpace d) :
    complexIndependentJet [(i, false)] (coordinateRule i) x ≠ 0 := by
  change fderiv ℝ (coordinateRule i) x (Pi.single i (1 : ℂ)) ≠ 0
  let L : ComplexSpace d →L[ℝ] ℝ := Complex.reCLM.comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).restrictScalars ℝ)
  have hinner : HasFDerivAt (fun y : ComplexSpace d => (y i).re) L x := by
    exact L.hasFDerivAt
  have houter : HasDerivAt (fun r : ℝ => 1 / 2 + Real.arctan r / Real.pi)
      ((1 / (1 + (x i).re ^ 2)) / Real.pi) (x i).re := by
    convert ((Real.hasDerivAt_arctan (x i).re).div_const Real.pi).const_add (1 / 2) using 1 <;>
      ring
  have hreal := houter.comp_hasFDerivAt x hinner
  have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp x hreal
  have hderiv : fderiv ℝ (coordinateRule i) x =
      Complex.ofRealCLM.comp (((1 / (1 + (x i).re ^ 2)) / Real.pi) • L) := by
    change fderiv ℝ (fun y : ComplexSpace d =>
      Complex.ofReal (1 / 2 + Real.arctan (y i).re / Real.pi)) x = _
    exact hcomplex.fderiv
  have hvalue : (Complex.ofRealCLM.comp
      (((1 / (1 + (x i).re ^ 2)) / Real.pi) • L)) (Pi.single i (1 : ℂ)) =
      (((1 / (1 + (x i).re ^ 2)) / Real.pi : ℝ) : ℂ) := by
    simp [L]
  rw [hderiv]
  rw [hvalue]
  exact Complex.ofReal_ne_zero.mpr
    (div_ne_zero (div_ne_zero one_ne_zero (by positivity)) Real.pi_ne_zero)

/- Proof sketch. Use `sourceDecompositionOfZero` when sourceMechanism is none. Otherwise split a defect between the auxiliary
coordinate rules. For n+k>0, a coordinateRule has nonzero first real derivative everywhere, so its cutoff region
contains every room point (the ordinary-domain condition follows from plan_chart). For n+k=0 every bin is constant
and all independent/path defects vanish. Restrict the source value to the ready room and take it zero elsewhere;
its exact sum is the actual defect. Use `sourceMechanism_spec` to construct the admissible cutoff mechanism,
`defectBound` for precision, and the flag simple/cosine source estimates for cost domination and losses. The raw
and normalizing losses are those in 08-mixed:1191–1214; fix the sources and normalizations before choosing each positive numerical loss level.
All sources have count <=1, none in the first band. At most 300 proof lines; do not infer support from a bump
whose derivative can vanish: the auxiliary coordinate rules were provided for this purpose.
At active source points every current scale of every band room containing the point has `|Re Z| + log⁺|Z| ≤ loss · cost + K` (`04-calculus.tex:455–489`; the same flag simple/cosine source estimates as for the raw losses, `08-mixed.tex:1191–1214`); choose common numerical constants and thresholds for each positive loss level. For terminal raw losses use `terminal_rawJet_bound array harray R'`, the chart re-evaluation identities and the planned ordinary-room inclusion; nonterminal raw losses remain on their own band rooms. -/
/-- Actual supported cutoff sources, with uniform precision and loss budgets, from the defect estimate.
Source: `08-mixed.tex:1185–1224`; `03-separation.tex:174–205`. -/
theorem MixedWeightedChart.eventualSources_of_defect (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hT : T.Covers (X.plan array R').comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (hdef : ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ w ∈ (X.plan array R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
            match X.sourceMechanism j.val with
            | none => 0
            | some (node, cos) => K * Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z)))) :
    EventuallyInThreshold T fun K H =>
      Nonempty (RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r)) := by
  classical
  obtain ⟨c₀, hc₀, hdef⟩ := hdef
  obtain ⟨K₀, H₀, hH₀, hbound⟩ := eventuallyInThreshold_and T hdef window.event
  refine ⟨max K₀ 1, H₀, hH₀, ?_⟩
  intro P H hP hH
  have hPpos : 0 < P := zero_lt_one.trans_le ((le_max_right K₀ 1).trans hP)
  obtain ⟨bound, ready⟩ := hbound P H ((le_max_left K₀ 1).trans hP) hH
  let c : Fin (n + k) := ⟨0,
    MixedWeightedChart.SourceFactory.input_dimension_positive F X.nodes_pos⟩
  exact MixedWeightedChart.SourceFactory.assemble_fixed_sources X array harray R' T hrooms seed E' hE
    c (coordinateRule_real_derivative_ne c) c₀ P hc₀ hPpos H ready bound

end Hilbert16.MixedLayers
