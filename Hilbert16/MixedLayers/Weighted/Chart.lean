import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Weighted charge charts of unbalanced mixed passages

When one clock leads (small slopes `W/L → 0`, fast damping `W/L → ∞`), the packets retain frozen
cutoffs (slopes `|B| ≤ M`, chart charges `< N`, Gevrey orders `≤ J`) comparable to `ε |Z_k|`, where
`k` is the node of the clock ratio `C = e^{f_k}·unit` (`08-mixed.tex:519–533,786–791`). The cutoffs
are frozen on the dyadic bins of `|Z_k|` and glued by the smooth partition `ψ_p(|Z_k|)`
(`08-mixed.tex:1215–1219`). A weighted charge chart bundles: holomorphic chart data on the ball of
radius `4r`, the continued passage up to the leading node, and for every charge `ν ≥ 0`, stage and bin
a flag presentation; all presentations of one charge share the small arguments (only rooms and values
change with the stage and the bin). Stage `false` is used on the bands up to `k` (frozen cutoffs),
stage `true` after `k` (cutoff-free full sums or full charts with Gevrey truncation at `k`). The raw
function of a label after the leading node is `∑_p ψ_p(|Z_k|) · extract(pres ν stage p)` up to the band
`σ(k)` of the first index of `e^{-f_k}` (the bin modulus `|Z_k| = e^{Re f_k}` reads only the free inputs
of the nodes from `σ(k)` on); from `σ(k) + 1` on it is the extraction of one far bin of the label, inherited
by its children (`08-mixed.tex:1196–1203`: beyond that index no expression uses the numerical cutoff).

Besides the data of an unweighted charge chart, it records the facts the weighted dispersal uses,
uniformly in the bins: bounds of the bin extractions on small balls, room membership for small late
arguments, the closeness of the two stages at band `k` (`e^{-a 2^p}`, `08-mixed.tex:707–712`), and the
closeness of neighbouring bins with the cost of the source mechanism of each band (`:695–702,1165–1186`).

Source: `08-mixed.tex:519–770,771–1137,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The charge of a label after the leading node: its leading-node entry over the leading coefficient
(`0` before). -/
def weightedCharge (lead : Fin m) (coeff : ℝ) {j : ℕ} (α : Space j) : ℝ :=
  if h : lead.val < j then α ⟨lead.val, h⟩ / coeff else 0

/-- The bin modulus of a complex independent input: the modulus `|Z_k|` of the flag scale of the bin
node. -/
def binModulus (E : FlagChartExtension D) (k₀ : Fin m) (x : ComplexSpace (n + k)) : ℝ :=
  ‖flagScales E x k₀‖

/-- The stage of a band: `true` after the bin node. -/
def bandStage (k₀ : Fin m) (j : ℕ) : Bool := decide (k₀.val < j)

/-- The cost of a cutoff source at a complex input: `|Z_node|`, times `cos (arg Z_l)` for a cosine node
`l` (the baseline `exp (Re log_node) cos (Im log_l)` of `SourceMechanism.cutoff`, which does not depend
on the branch of the logarithms). -/
def mechanismCost (E : FlagChartExtension D) (node : Fin m) (cos : Option (Fin m))
    (x : ComplexSpace (n + k)) : ℝ :=
  ‖flagScales E x node‖ * match cos with
    | none => 1
    | some l => (flagScales E x l).re / ‖flagScales E x l‖

/-- The same small arguments with another open room and an analytic value on it. -/
def _root_.Hilbert16.OneRateLayers.FlagPresentation.withRoomValue {E : FlagChartExtension D}
    (P : FlagPresentation E) (room : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hroom : IsOpen room)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv : AnalyticOnNhd ℂ v room) : FlagPresentation E :=
  { P with room := room, room_open := hroom, value := v, analytic := hv }

/-- The common controls of the packet tests on which the estimates of a weighted chart are used:
the ordinary part of every room lies in the box room, the band determinations carry the chart
backgrounds, the imaginary parts of those backgrounds are at most linear in the height at heights
at most one, the first two real jets of the ordinary test are bounded by `M` after the common start, the real
reference backgrounds of the path have bounded first derivatives after the common start (the bounded
background data `b_*` of the clock tie, whose rates then agree up to a constant), the chart backgrounds
at the ordinary values of the room points stay within a linear multiple of the height of the real
reference backgrounds at heights at most one (the vertical drift, `08-mixed.tex:129–140`; at a real
point of the first band they agree), the path follows the free continuation rules, the geometric constants and the real reference backgrounds are bounded, the
geometric error is at most the modulus `εg` on the forward range from the common start, and the ordinary values on each room differ from their real
reference by at most a linear multiple of the height at heights at most one. The sizes of
the rooms are not controlled; the real ray after the common start lies in the first band's rooms
(`AngularGeometry.root_ray`).
Source: `08-mixed.tex:118–140,615–628,1138–1155,1285–1297,1510–1520`; `04-calculus.tex:46–70`. -/
def ChartControlledTest (E : FlagChartExtension D) (box : Set (ComplexSpace n))
    {W : PacketRequest m n k b} (M : ℝ) (pw : ℕ) (εg : VanishingModulus) (T : PacketTest F n b W) :
    Prop :=
  (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ box) ∧
    (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → ∀ l,
      (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l) ∧
    (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.start < z.re →
      |z.im| < T.ordinary.halfWidth → |z.im| ≤ 1 → ∀ l,
      |((T.geometry.determination sign j).background z l).im| ≤ M * |z.im|) ∧
    (∀ (i : Fin n) (a : ℕ), 0 < a → a ≤ 2 → ∀ u : ℝ,
        T.geometry.commonStart < u → (u : ℂ) ∈ T.ordinary.domain →
          ‖realJet a (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ M) ∧
    (∀ (l : Fin m) (u : ℝ), T.geometry.commonStart < u →
      |deriv (fun v => T.path.referenceBackground v l) u| ≤ M) ∧
    (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 → ∀ l,
      ‖E.background (T.ordinary.value z) l - (T.path.referenceBackground z.re l : ℂ)‖ ≤ M * |z.im|) ∧
    FollowsFreeRules T.path ∧
    T.geometry.constant ≤ M ∧ T.geometry.bufferPower ≤ pw ∧
    T.geometry.polylogPower ≤ pw ∧
    (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εg.value u) ∧
    (∀ (u : ℝ) (l : Fin m), T.geometry.commonStart < u →
      |T.path.referenceBackground u l| ≤ M) ∧
    ∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 →
      ‖T.ordinary.value z - fun i => (T.ordinary.real_reference z.re i : ℂ)‖ ≤ M * |z.im|

/-- The shape of a retained ratio on a band: at every ready room point of every controlled test of a
request of side weight at least `2 + w` whose test has the chart rooms of `E` (a usable band with its
required side, where the later arguments are strictly small), its value at the test input is the bin
scale times a factor of norm between `c₁` and `c₁⁻¹` whose argument is at most any prescribed multiple
of the angular phase `|Im z| Λ_k(Re z)`. The constant `c₁` is chosen first.
Source: `08-mixed.tex:105–140,587–595,646–650`; `04-calculus.tex:46–52,128–133`. -/
def RetainedRatioShape (E : FlagChartExtension D) (box : Set (ComplexSpace n)) (kb j : Fin m)
    (V : ComplexSpace (n + k) → ℂ) (w : ℝ) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (W : PacketRequest m n k b), 2 + w ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus)
    (ε : ℝ), 0 < ε → ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartControlledTest E box M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re → ChartTestRooms E T →
        ∃ U : ℂ, V (T.input z) = flagScales E (T.input z) kb * U ∧ c₁ ≤ ‖U‖ ∧ ‖U‖ ≤ c₁⁻¹ ∧
          |Complex.arg U| ≤ ε * |z.im| * T.path.rate kb z.re

/-- A weighted charge chart of an unbalanced mixed substitution: chart data, the continued passage
up to the leading node, presentations for the nonnegative charges, stages and dyadic bins sharing the
arguments of each charge, a box room and the analytic facts of the weighted dispersal. -/
structure MixedWeightedChart (word : List (Fin a)) (A : PrimitiveFlagMap (.mixed S C) D) where
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  baseExtension : FlagChartExtension D
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  baseData : MixedChartData A baseExtension
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  radius : ℝ
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  radius_pos : 0 < radius
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  ball_inside : Metric.ball (fun j => (b j : ℂ)) (4 * radius) ⊆ baseData.ordinaryDomain
  /-- The continued passage jet, holomorphic on the central domain, equal to the actual jet on the
  real packet domain (`08-mixed.tex:209–305,1138–1225`; `lem:mixed-actual`).
  Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  centralDomain : Set (ComplexSpace (n + k))
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  centralDomain_open : IsOpen centralDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  centralValue : ComplexSpace (n + k) → ℂ
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  central_analytic : AnalyticOnNhd ℂ centralValue centralDomain
  /-- Central representatives stay on the inner ordinary chart ball.
  Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  central_ordinary : ∀ x ∈ centralDomain,
    complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) radius
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  freeDomain : Set (Space k)
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  freeDomain_open : IsOpen freeDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  freeDomain_inside : freeDomain ⊆ D.freeDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  reference : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ freeDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  real_central : ∀ x ∈ flagRealDomain (baseExtension.restrict radius radius_pos) freeDomain,
    complexify x ∈ centralDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  central_real : ∀ x ∈ flagRealDomain (baseExtension.restrict radius radius_pos) freeDomain,
    centralValue (complexify x) = (independentJet word K.transfer (A.arguments x) : ℂ)
  /-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  nodes_pos : 0 < m
  /-- The leading node of the passage (that of the leading clock) and its leading coefficient.
  Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  lead : Fin m
  /-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  leadCoeff : ℝ
  /-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  leadCoeff_pos : 0 < leadCoeff
  /-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  clock_lead : ∀ (i : Fin 2) (l : Fin m), l < lead → clockCoefficients (A.clockExpression i) l = 0
  /-- The continued central value uses no free input preceding the leading clock.
  Source: `08-mixed.tex:65–95,1140–1151`. -/
  central_independent : ∀ (j : Fin m), j ≤ lead → ∀ x ∈ centralDomain, ∀ y ∈ centralDomain,
    complexOrdinaryPart x = complexOrdinaryPart y →
    (∀ s : Fin k, j.val ≤ (F.freeNode s).val → complexFreePart x s = complexFreePart y s) →
    centralValue x = centralValue y
  /-- The node `k` of the clock ratio, whose scale modulus carries the bins.
  Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  binNode : Fin m
  /-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  lead_lt_binNode : lead < binNode
  /-- The first band without bins: the bin modulus reads the free inputs only from node
  `binLimit - 1` on (`binLimit = σ(k) + 1`, `σ(k)` the first index of `e^{-f_k}`).
  Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  binLimit : ℕ
  /-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  binNode_lt_binLimit : binNode.val < binLimit
  /-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  binLimit_le : binLimit ≤ m
  /-- The ratio logarithm is primary. Source: `08-mixed.tex:65–95,1166–1175`. -/
  bin_dependent : binNode ∉ Set.range F.freeNode
  /-- The bin modulus only reads scales from its first later index on.
  Source: `08-mixed.tex:1166–1183`. -/
  bin_row_later : ∀ l : Fin m, l.val + 1 < binLimit → F.coefficient binNode l = 0
  /-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  bin_independent : ∀ x y : ComplexSpace (n + k), complexOrdinaryPart x = complexOrdinaryPart y →
    (∀ s : Fin k, binLimit ≤ (F.freeNode s).val + 1 → complexFreePart x s = complexFreePart y s) →
    binModulus baseExtension binNode x = binModulus baseExtension binNode y
  /-- The bin of a label at the bands without bins; children inherit it there.
  Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  finalBin : ∀ {j : ℕ}, Space j → ℤ
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  finalBin_snoc : ∀ (j : ℕ) (α : Space j) (c : ℝ), binLimit ≤ j → finalBin (Fin.snoc α c : Space (j + 1)) = finalBin α
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  chargeSet : Set ℝ
  /-- The shared small arguments of the presentations of a charge.
  Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  basePres : (ν : ℝ) → 0 ≤ ν → FlagPresentation baseExtension
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  basePres_ordinary : ∀ ν hν, (basePres ν hν).ordinaryDomain = baseData.ordinaryDomain
  /-- The room and the value of the presentation of a charge at a stage and a bin.
  Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  room : (ν : ℝ) → (hν : 0 ≤ ν) → Bool → ℤ → Set ((Fin (basePres ν hν).count → ℂ) × ComplexSpace n)
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  room_open : ∀ ν hν s p, IsOpen (room ν hν s p)
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  value : (ν : ℝ) → (hν : 0 ≤ ν) → Bool → ℤ → (Fin (basePres ν hν).count → ℂ) × ComplexSpace n → ℂ
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  value_analytic : ∀ ν hν s p, AnalyticOnNhd ℂ (value ν hν s p) (room ν hν s p)
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  monoid_finite : Retest.PrefixLeftFinite (AddSubmonoid.closure {e | ∃ ν ∈ chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
    e = exponentOfCoordinates m ((basePres ν hν).exponent t)} : Set (Retest.FlagExponent m))
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  exponent_before : ∀ ν (hν : 0 ≤ ν) t (l : Fin m), l < lead → (basePres ν hν).exponent t l = 0
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  charge_slot : ∀ ν ∈ chargeSet, ∀ hν : 0 < ν, ∃ t, (basePres ν hν.le).exponent t lead = ν * leadCoeff
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  value_zero : ∀ ν (hν : 0 ≤ ν) s p, ν ∉ chargeSet → ((basePres ν hν).withRoomValue (room ν hν s p) (room_open ν hν s p) (value ν hν s p) (value_analytic ν hν s p)).value = 0
  /-- The numerator clock in the physical large ratio.
  Source: `08-mixed.tex:105–127`. -/
  poleDominant : Fin 2
  /-- The retained inverse-ratio coordinate and the two strict-small clock corrections.
  Source: `08-mixed.tex:120–126,1170–1175`. -/
  poleRatio : ∀ ν (hν : 0 ≤ ν), RationalPoleRatio (basePres ν hν).count n
  /-- A fixed finite list of positive-multiple lattices at each charge and extraction index.
  The list is independent of the numerical bin cutoff.
  Source: `08-mixed.tex:546–570,1285–1286`. -/
  poleLattices : ∀ (ν : ℝ) (hν : 0 ≤ ν), ℕ → PositivePoleLattices
  /-- A fixed inverse-ratio radius for the high-main-cost denominator bound.
  Source: `08-mixed.tex:544–548,579–610`. -/
  poleInverseRadius : (ν : ℝ) → 0 ≤ ν → ℝ
  /-- Source: `08-mixed.tex:544–548`. -/
  poleInverseRadius_positive : ∀ (ν : ℝ) (hν : 0 ≤ ν), 0 < poleInverseRadius ν hν
  /-- The size of the scalar detuning carried by the band point: on the meromorphic bands the presentation
  values are Taylor series in a detuning whose pole-free disk must contain it. Zero when no detuning is
  substituted. Source: `08-mixed.tex:579–613,646–651,1009–1032`. -/
  detuning : (ν : ℝ) → 0 ≤ ν → ℕ → ComplexSpace (n + k) → ℝ
  /-- Ordinary coefficients of the retained rational formula are analytic.
  Source: `08-mixed.tex:120–126,664–675,1170–1175`. -/
  pole_coefficients : ∀ ν (hν : 0 ≤ ν),
    AnalyticOnNhd ℂ (poleRatio ν hν).unit baseData.ordinaryDomain ∧
    (∀ t, AnalyticOnNhd ℂ ((poleRatio ν hν).numerator t) baseData.ordinaryDomain) ∧
    ∀ t, AnalyticOnNhd ℂ ((poleRatio ν hν).denominator t) baseData.ordinaryDomain
  /-- The ordinary unit never vanishes on its fixed complex chart.
  Source: `08-mixed.tex:120–126,1170–1175`. -/
  pole_unit_ne_zero : ∀ ν (hν : 0 ≤ ν) w, w ∈ baseData.ordinaryDomain →
    (poleRatio ν hν).unit w ≠ 0
  /-- The real ratio unit is positive and the strict-small correction coefficients are real on the
  real chart ball, where the chart backgrounds are the real ones. Source: `08-mixed.tex:120–126,615–628`. -/
  pole_coefficients_real : ∀ ν (hν : 0 ≤ ν) (w : Space n), complexify w ∈ baseData.ordinaryDomain →
    w ∈ Metric.ball b baseExtension.radius →
    ((poleRatio ν hν).unit (complexify w)).im = 0 ∧
    0 < ((poleRatio ν hν).unit (complexify w)).re ∧
    ∀ t, (((poleRatio ν hν).numerator t) (complexify w)).im = 0 ∧
      (((poleRatio ν hν).denominator t) (complexify w)).im = 0
  /-- The chosen strict-small argument factors are real on the real chart ball.
  Source: `08-mixed.tex:105–111,615–628,1144–1155`. -/
  pole_factors_real : ∀ ν (hν : 0 ≤ ν) t (w : Space n), complexify w ∈ baseData.ordinaryDomain →
    w ∈ Metric.ball b baseExtension.radius →
    ((basePres ν hν).factor t (complexify w)).im = 0
  /-- The inverse-ratio argument is retained through the ratio transition.
  Source: `08-mixed.tex:1170–1179`. -/
  pole_inverse_late : ∀ ν (hν : 0 ≤ ν),
    binNode.val < flagFirstIndex ((basePres ν hν).exponent (poleRatio ν hν).inverseSlot)
  /-- Its first extraction index is exactly the last index on which bins are used.
  Source: `08-mixed.tex:1170–1183,1196–1203`. -/
  pole_inverse_first : ∀ ν (hν : 0 ≤ ν),
    flagFirstIndex ((basePres ν hν).exponent (poleRatio ν hν).inverseSlot) = binLimit - 1
  /-- The selected argument is the inverse primary scale on the actual independent chart.
  Source: `08-mixed.tex:1170–1175`. -/
  pole_inverse_value : ∀ ν (hν : 0 ≤ ν) x, complexOrdinaryPart x ∈ baseData.ordinaryDomain →
    (∀ t : Fin k, complexFreePart x t ≠ 0) →
    (basePres ν hν).argument (poleRatio ν hν).inverseSlot x = (flagScales baseExtension x binNode)⁻¹
  /-- Before extraction the retained formula is the original physical clock ratio.
  Source: `08-mixed.tex:120–126,536–553`. -/
  pole_ratio_initial : ∀ ν (hν : 0 ≤ ν) (p : ℤ) x,
    x ∈ ((basePres ν hν).withRoomValue (room ν hν false p) (room_open ν hν false p)
      (value ν hν false p) (value_analytic ν hν false p)).extractDomain 0 →
    flagComplexClock baseExtension (A.clockExpression (otherMixedClock poleDominant))
      (baseData.clock (otherMixedClock poleDominant)) x ≠ 0 →
    (poleRatio ν hν).value ((basePres ν hν).pointAt 0 x) =
      flagComplexClock baseExtension (A.clockExpression poleDominant) (baseData.clock poleDominant) x /
        flagComplexClock baseExtension (A.clockExpression (otherMixedClock poleDominant))
          (baseData.clock (otherMixedClock poleDominant)) x
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  boxRoom : Set (ComplexSpace n)
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  boxRoom_open : IsOpen boxRoom
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  germ_mem_boxRoom : (fun j => (b j : ℂ)) ∈ boxRoom
  /-- Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  boxRoom_sub : boxRoom ⊆ (baseData.restrict radius radius_pos).ordinaryDomain ∩
    Metric.ball (fun j => (b j : ℂ)) radius
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  extraWeight : ℝ
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  extraWeight_nonneg : 0 ≤ extraWeight
  /-- Up to the leading node: the central function is holomorphic and bounded on balls of radius
  `ε₀ (C₀ W)^{-(m+1)}` about central points of the box room whose scales from the band on are `≤ W`.
  Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  central_ball : ∃ C₀ ε₀ M : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ ∀ (j : Fin m), j ≤ lead → ∀ W : ℝ, 1 ≤ W →
    ∀ x₀ ∈ centralDomain,
      (∀ l, j ≤ l → ‖flagScales baseExtension x₀ l‖ ≤ W) →
      AnalyticOnNhd ℂ centralValue (Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1))) ∧
      ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)), ‖centralValue x‖ ≤ M
  /-- After the ratio transition the regular bin extractions have margin-free ball bounds.
  Source: `08-mixed.tex:1152–1183`. -/
  prefix_ball : ∀ (j : Fin m) (α : Space j.val), binNode.val < j.val → j.val < binLimit →
    ∀ hν : 0 ≤ weightedCharge lead leadCoeff α,
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ (p : ℤ) (W s : ℝ), 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ (((basePres _ hν).withRoomValue (room _ hν (bandStage binNode j.val) p) (room_open _ hν (bandStage binNode j.val) p) (value _ hν (bandStage binNode j.val) p) (value_analytic _ hν (bandStage binNode j.val) p)).restrictBall radius radius_pos).extractDomain j.val,
        binModulus baseExtension binNode x₀ ∈ binRange p →
        (∀ l, j ≤ l → ‖flagScales baseExtension x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales baseExtension x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (((basePres _ hν).withRoomValue (room _ hν (bandStage binNode j.val) p) (room_open _ hν (bandStage binNode j.val) p) (value _ hν (bandStage binNode j.val) p) (value_analytic _ hν (bandStage binNode j.val) p)).extract j.val j.isLt.le α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖((basePres _ hν).withRoomValue (room _ hν (bandStage binNode j.val) p) (room_open _ hν (bandStage binNode j.val) p) (value _ hν (bandStage binNode j.val) p) (value_analytic _ hν (bandStage binNode j.val) p)).extract j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s)
  /-- On meromorphic bands the Cauchy radius and value bound retain a finite pole loss.
  All constants precede the bin and the positive separation parameter.
  Source: `08-mixed.tex:553–570,607–610,646–675,1299–1303`. -/
  prefix_pole_ball : ∀ (j : Fin m) (α : Space j.val), lead < j → j ≤ binNode →
    ∀ hν : 0 ≤ weightedCharge lead leadCoeff α,
    ∃ (C₀ ε₀ M c : ℝ) (N : ℕ), 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧
      ∀ (p : ℤ) (W s delta : ℝ), 1 ≤ W → 0 ≤ s → 0 < delta → delta ≤ 1 →
      ∀ x₀ ∈ (((basePres _ hν).withRoomValue (room _ hν false p) (room_open _ hν false p)
        (value _ hν false p) (value_analytic _ hν false p)).restrictBall radius radius_pos).extractDomain j.val,
        binModulus baseExtension binNode x₀ ∈ binRange p →
        (∀ l, j ≤ l → ‖flagScales baseExtension x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales baseExtension x₀ l).re| ≤ s) →
        (poleRatio _ hν).Regular ((basePres _ hν).pointAt j.val x₀) →
        poleRatioSector (poleInverseRadius _ hν)
          ((poleRatio _ hν).value ((basePres _ hν).pointAt j.val x₀)) →
        (poleLattices _ hν j.val).Separated
          ((poleRatio _ hν).value ((basePres _ hν).pointAt j.val x₀)) delta →
        AnalyticOnNhd ℂ (((basePres _ hν).withRoomValue (room _ hν false p) (room_open _ hν false p)
          (value _ hν false p) (value_analytic _ hν false p)).extract j.val j.isLt.le α)
            (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta)) ∧
        ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta),
          ‖((basePres _ hν).withRoomValue (room _ hν false p) (room_open _ hν false p)
            (value _ hν false p) (value_analytic _ hν false p)).extract j.val j.isLt.le α x‖ ≤
              M * W ^ N * delta⁻¹ ^ N * Real.exp (c * s)
  /-- At the bands without bins: the extraction of the label's bin is holomorphic and bounded on small balls.
  Source: `08-mixed.tex:664–675,1138–1183`. -/
  final_ball : ∀ (j : Fin m) (α : Space j.val), binLimit ≤ j.val →
    ∀ hν : 0 ≤ weightedCharge lead leadCoeff α,
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ (W s : ℝ), 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ (((basePres _ hν).withRoomValue (room _ hν true (finalBin α)) (room_open _ hν true (finalBin α)) (value _ hν true (finalBin α)) (value_analytic _ hν true (finalBin α))).restrictBall radius radius_pos).extractDomain j.val,
        (∀ l, j ≤ l → ‖flagScales baseExtension x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales baseExtension x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (((basePres _ hν).withRoomValue (room _ hν true (finalBin α)) (room_open _ hν true (finalBin α)) (value _ hν true (finalBin α)) (value_analytic _ hν true (finalBin α))).extract j.val j.isLt.le α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖((basePres _ hν).withRoomValue (room _ hν true (finalBin α)) (room_open _ hν true (finalBin α)) (value _ hν true (finalBin α)) (value_analytic _ hν true (finalBin α))).extract j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s)
  /-- Small late arguments cover later extractions only at pole-admissible evaluation points
  on the meromorphic stage that have a pole separation of which the detuning is a small fraction. After the ratio
  transition these extra conditions are absent.
  Source: `08-mixed.tex:553–570,646–675,1024–1032,1144–1183`. -/
  extract_small : ∀ ν (hν : 0 ≤ ν), ∃ eps : ℝ, 0 < eps ∧
    ∀ (p : ℤ) (j : ℕ) (x : ComplexSpace (n + k)), lead.val < j →
    complexOrdinaryPart x ∈ boxRoom → binModulus baseExtension binNode x ∈ binRange p →
    (j ≤ binNode.val → (poleRatio ν hν).Regular ((basePres ν hν).pointAt j x) ∧
      poleRatioSector (poleInverseRadius ν hν) ((poleRatio ν hν).value ((basePres ν hν).pointAt j x)) ∧
      ∃ delta : ℝ, 0 < delta ∧
        (poleLattices ν hν j).Separated ((poleRatio ν hν).value ((basePres ν hν).pointAt j x)) delta ∧
        detuning ν hν j x ≤ eps * delta) →
    (∀ t, ¬ (basePres ν hν).Early j t → ‖(basePres ν hν).argument t x‖ ≤ eps) →
    x ∈ (((basePres ν hν).withRoomValue (room ν hν (bandStage binNode j) p)
      (room_open ν hν (bandStage binNode j) p) (value ν hν (bandStage binNode j) p)
      (value_analytic ν hν (bandStage binNode j) p)).restrictBall radius radius_pos).extractDomain j
  /-- On a meromorphic band, at the evaluated room points of any test whose rooms lie in the chart domain,
  the retained ratio has a pole separation of which the detuning is at most any fixed fraction, beyond
  thresholds depending on that fraction. Source: `08-mixed.tex:579–613,646–651,941–944,1024–1032`. -/
  pole_detuning : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eps : ℝ), 0 < eps → ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T →
        ∃ delta : ℝ, 0 < delta ∧
          (poleLattices ν hν j.val).Separated
            ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z))) delta ∧
          detuning ν hν j.val (T.input z) ≤ eps * delta
  /-- On the meromorphic bands the retained ratio of a controlled test with the chart rooms is
  regular, and its inverse is small and stays away from the negative real direction, beyond common
  thresholds. Source: `08-mixed.tex:105–140,544–548,579–610`; `04-calculus.tex:46–52,128–133`. -/
  pole_band : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T →
        (poleRatio ν hν).Regular ((basePres ν hν).pointAt j.val (T.input z)) ∧
        poleRatioSector (poleInverseRadius ν hν) ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z)))
  /-- On a meromorphic band the angular scale separates the retained ratio from
  its pole lattices on the whole room domain of a test with the chart rooms. The
  logarithm of the margin is at most the permitted band growth plus the entering
  exceptional constant. On the fringe the same margin needs no exceptional constant.
  Source: `08-mixed.tex:105–140,595–613`; `04-calculus.tex:46–52,128–133`. -/
  pole_angular : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ (Ka : ℝ) (H : RateThreshold m), 0 ≤ Ka ∧
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
          (poleLattices ν hν j.val).Separated ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z))) delta ∧
          Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re +
            Ka * T.path.enteringExceptional j ∧
          (z ∈ (T.geometry.room sign j).fringe →
            Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re)
  /-- On the fringe of a meromorphic band of a test with the chart rooms the logarithm of the pole
  margin is smaller than any fixed multiple of the band's real scale, up to a constant fixed first.
  Source: `08-mixed.tex:105–115,611–613`; `02-flags.tex:627–633`. -/
  pole_fringe : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ Ka : ℝ, 0 ≤ Ka ∧ ∀ eps : ℝ, 0 < eps →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).fringe → H.Ready T.path z.re →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
          (poleLattices ν hν j.val).Separated ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z))) delta ∧
          Real.log delta⁻¹ ≤ Ka + eps * ((T.geometry.determination sign j).scale j z).re
  /-- On a meromorphic band, at the evaluated room points of any test with the chart rooms, of a request
  whose side weight exceeds `2 + extraWeight`, whose rooms lie in the chart domain, whose path follows the
  global free-node rules, whose anchor is at least minus an allowance and
  whose positive entering bands start within that allowance of the anchor, the retained ratio is regular and in the sector, and it is
  separated from its pole lattices with the permitted loss: the logarithm of the margin is at most the
  band growth plus the entering exceptional constant, and on the fringe at most the band growth. The
  constant is fixed before the request, the bounds of the test and the allowance; only the threshold
  depends on them. Source: `08-mixed.tex:129–140,579–613`; `02-flags.tex:627–633,793–836`. -/
  pole_family : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∃ Ka : ℝ, 0 ≤ Ka ∧ ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
      ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus)
      (floor : ℝ), ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos)
          (baseExtension.restrict radius radius_pos).domain M pw εm T →
        FollowsFreeRules T.path → -floor ≤ T.path.anchor →
        (∀ sign (i : Fin m), 0 < i.val → T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T →
        (∃ p : ℤ, T.input z ∈
          (((basePres ν hν).withRoomValue (room ν hν false p) (room_open ν hν false p)
            (value ν hν false p) (value_analytic ν hν false p)).restrictBall radius radius_pos).extractDomain j.val) →
        (poleRatio ν hν).Regular ((basePres ν hν).pointAt j.val (T.input z)) ∧
        poleRatioSector (poleInverseRadius ν hν) ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z))) ∧
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
          (poleLattices ν hν j.val).Separated ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z))) delta ∧
          Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re +
            Ka * T.path.enteringExceptional j ∧
          (z ∈ (T.geometry.room sign j).fringe →
            Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re)
  /-- The real lattice sweeps: on every ready real window after the common start of the rooms of a
  controlled test,
  each fixed positive multiple of the real retained ratio is a twice differentiable sweep whose
  value and speed exceed any prescribed numbers beyond common thresholds, with a curvature
  constant chosen before those numbers (and after a bound `Mj` of the first two real jets of the
  ordinary reference after the common start).
  Source: `08-mixed.tex:611–631,1285–1297,1510–1528`; `02-flags.tex:879–899`. -/
  pole_sweeps : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight → 2 ≤ W.jetOrder →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (Mj : ℝ), ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ Xv V : ℝ,
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
        (∀ (l : Fin n) (a : ℕ), 0 < a → a ≤ 2 → ∀ u : ℝ, T.geometry.commonStart < u →
          (u : ℂ) ∈ T.ordinary.domain →
            ‖realJet a (fun v => (T.ordinary.real_reference v l : ℂ)) u‖ ≤ Mj) →
      ∀ (i : Fin (poleLattices ν hν j.val).count) (a L : ℝ), T.geometry.commonStart < a →
        (∀ u ∈ Set.Icc a (a + L), H.Ready T.path u) →
        ∃ x : ℝ → ℝ, Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
          ∀ u ∈ Set.Icc a (a + L),
            x u = (poleLattices ν hν j.val).multiple i * ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input (u : ℂ)))).re ∧
            Xv ≤ x u ∧ V ≤ deriv x u ∧ |deriv (deriv x) u / (deriv x u) ^ 2| ≤ Cs / x u
  /-- Real detuning persists at small imaginary parts on the rooms of tests with the chart rooms:
  where a fixed multiple of the retained ratio has imaginary part below one, its real part is within
  any prescribed distance of the real sweep at the same column, beyond common thresholds.
  Source: `08-mixed.tex:105–140,631–634`; `02-flags.tex:858–865`. -/
  pole_complex_shift : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∀ eta : ℝ, 0 < eta → ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → T.ordinary.start < z.re →
        |z.im| < T.ordinary.halfWidth → H.Ready T.path z.re →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T →
      ∀ i : Fin (poleLattices ν hν j.val).count,
        |(((poleLattices ν hν j.val).multiple i : ℂ) * ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z)))).im| < 1 →
        |(((poleLattices ν hν j.val).multiple i : ℂ) * ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z)))).re -
          (poleLattices ν hν j.val).multiple i * ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input ((z.re : ℝ) : ℂ)))).re| ≤ eta
  /-- On an active exceptional entering collar every real sweep changes by less than any
  prescribed amount over the entering window after the common start of the rooms, beyond common thresholds and with one choice for
  the finite list. Source: `08-mixed.tex:636–644,1529–1534`; `02-flags.tex:901–916`. -/
  pole_collar : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (floor : ℝ), ∀ eta : ℝ, 0 < eta → ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
        -floor ≤ T.path.anchor →
        (∀ sign (i : Fin m), 0 < i.val →
          T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
      ∀ (i : Fin (poleLattices ν hν j.val).count) (u u' : ℝ),
        T.geometry.commonStart < u → T.geometry.commonStart < u' →
        H.Ready T.path u → H.Ready T.path u' →
        T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) <
          T.path.enteringExceptional j →
        |T.path.referenceLog ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ u' -
          T.path.referenceLog ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ u| ≤
            W.collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
        |(poleLattices ν hν j.val).multiple i * ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input (u' : ℂ)))).re -
          (poleLattices ν hν j.val).multiple i * ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input (u : ℂ)))).re| ≤ eta
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  final_small : ∀ ν (hν : 0 ≤ ν) (p : ℤ), ∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℕ) (x : ComplexSpace (n + k)), binLimit ≤ j →
    complexOrdinaryPart x ∈ boxRoom →
    (∀ t, ¬ (basePres ν hν).Early j t → ‖(basePres ν hν).argument t x‖ ≤ δ) →
    x ∈ (((basePres ν hν).withRoomValue (room ν hν true p) (room_open ν hν true p) (value ν hν true p) (value_analytic ν hν true p)).restrictBall radius radius_pos).extractDomain j
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  central_cover : ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus), ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ boxRoom) →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ lead →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re → T.input z ∈ centralDomain
  /-- The leading child: the band-`(i+1)` extraction of the child `c` of the zero prefix, times its
  exponential, is the charge part of the presentation of the charge `c / A`.
  Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
  lead_child : ∀ (c : ℝ) (hν : 0 ≤ weightedCharge lead leadCoeff
      (Fin.snoc (0 : Space lead.val) c : Space (lead.val + 1)))
    (hm : lead.val + 1 ≤ m) (p : ℤ) (x : ComplexSpace (n + k)),
    x ∈ ((basePres _ hν).withRoomValue (room _ hν false p) (room_open _ hν false p) (value _ hν false p) (value_analytic _ hν false p)).extractDomain (lead.val + 1) →
    Complex.exp (-(c : ℂ) * flagScales baseExtension x lead) *
        ((basePres _ hν).withRoomValue (room _ hν false p) (room_open _ hν false p) (value _ hν false p) (value_analytic _ hν false p)).extract _ hm (Fin.snoc (0 : Space lead.val) c : Space (lead.val + 1)) x =
      ((basePres _ hν).withRoomValue (room _ hν false p) (room_open _ hν false p) (value _ hν false p) (value_analytic _ hν false p)).chargePart x
  /-- The charge expansion of the passage at the leading fringe, on the expansion domain of a cutoff
  `N`, a slack `ε` and a bin (`08-mixed.tex:677–690`, `lem:mixed-fast-transition`).
  Source: `08-mixed.tex:677–690,918–1006`. -/
  expansionDomain : ℝ → ℝ → ℤ → Set (ComplexSpace (n + k))
  /-- Source: `08-mixed.tex:677–690,918–1006`. -/
  expansionDomain_sub : ∀ N ε p, expansionDomain N ε p ⊆ centralDomain ∩
    {x | binModulus baseExtension binNode x ∈ binRange p ∧
      ∀ ν (hν : 0 ≤ ν), ν ∈ chargeSet → ν < N → x ∈ ((basePres ν hν).withRoomValue (room ν hν false p) (room_open ν hν false p) (value ν hν false p) (value_analytic ν hν false p)).extractDomain 0}
  /-- Source: `08-mixed.tex:677–690,918–1006`. -/
  expansion : ∀ N ε : ℝ, 0 < ε → ∃ K₁ : ℝ, ∀ (p : ℤ), ∀ x ∈ expansionDomain N ε p,
    ‖centralValue x - ∑ᶠ ν ∈ {ν | ν ∈ chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then ((basePres ν hν).withRoomValue (room ν hν false p) (room_open ν hν false p) (value ν hν false p) (value_analytic ν hν false p)).chargePart x else 0)‖ ≤
      K₁ * Real.exp (-((N - ε) * leadCoeff * (flagScales baseExtension x lead).re))
  /-- Far fringe points of the leading band carry balls inside the expansion domains of the bins whose
  dyadic bin `[2^{p-1}, 2^{p+1}]` contains the bin modulus of the center, for requests whose side weight is scaled
  with the depth: at least `max 1 (N / ε)` times `2 + extraWeight` (the depth is at the leading scale
  `leadCoeff · Re Z_lead`, and a depth in the clock's real part is one at that scale only for such side weights).
  Source: `08-mixed.tex:677–690,918–1006,1216–1222`; `02-flags.tex:602–615`. -/
  expansion_cover : ∀ N ε : ℝ, 0 < ε → ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧
    ∀ (W : PacketRequest m n k b), max 1 (N / ε) * (2 + extraWeight) ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ boxRoom) →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ pw → T.geometry.polylogPower ≤ pw →
        (∀ u, T.geometry.error.value u ≤ εm.value u) →
        ∀ sign z, z ∈ (T.geometry.room sign lead).fringe → H.Ready T.path z.re →
        ∀ (p : ℤ) (Wb : ℝ), 1 ≤ Wb →
          binModulus baseExtension binNode (T.input z) ∈ Set.Icc ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1)) →
          (∀ l, lead ≤ l → ‖flagScales baseExtension (T.input z) l‖ ≤ Wb) →
          Metric.ball (T.input z) (ε₀ / (C₀ * Wb) ^ (m + 1)) ⊆ expansionDomain N ε p
  /-- Holomorphic extensions of the presentation values; final cutoff-free formulas use polydiscs
  in these rooms.
  Source: `08-mixed.tex:664–675,1138–1183`. -/
  wideRoom : (ν : ℝ) → (hν : 0 ≤ ν) → (s : Bool) → (p : ℤ) →
    Set ((Fin (basePres ν hν).count → ℂ) × ComplexSpace n)
  /-- Source: `08-mixed.tex:664–675,1138–1183`. -/
  wideRoom_open : ∀ ν hν s p, IsOpen (wideRoom ν hν s p)
  /-- Source: `08-mixed.tex:664–675,1138–1183`. -/
  room_sub_wide : ∀ ν hν s p, room ν hν s p ⊆ wideRoom ν hν s p
  /-- Source: `08-mixed.tex:664–675,1138–1183`. -/
  wide_analytic : ∀ ν hν s p, AnalyticOnNhd ℂ (value ν hν s p) (wideRoom ν hν s p)
  /-- Uniform fixed-degree transition tails on the actual bin domains. Late ratio arguments remain
  fixed. At their own first index, use geometric tails of the small proportional Gevrey polynomial;
  no fixed-radius ratio polydisc is asserted. On a meromorphic band the current-argument radius and
  the bound carry the finite pole-preserving loss of a separation margin of the retained ratio.
  The premises are asked at a centre `x₀`: ordinary part in the box room, the scales from node `j` on, the shifted bases
  and, on a meromorphic band, the ratio value at most `W` (the value is `≍ 2^p` on bin `p`), the arguments not extracted
  at band `j` at most `e₀`. The extraction domain and the bound then hold at every point of the ball of radius
  `ε₀ δ^{Np} (C₀ W)^{-(m+1+Np)}` about `x₀` whose bin modulus lies in the enlarged bin `p`, so that Cauchy estimates about
  a test input need the pole premises only at the test input. Every dropped pair has node exponent at least the
  cutoff (the Taylor degree is chosen with the cutoff). The current arguments at the centre are asked at most
  `ρ (δ / W)^{Np} / 4`: on safe sets a small inverse power of the ratio scale suffices for the pole margins. On a
  meromorphic band the detuning at the centre is also asked at most `e₀` times a separation margin of the ratio there
  (the form of `extract_small` and `pole_detuning`), so that the pole-free detuning disc of the room keeps a margin on
  the ball (before `min(n,k)` is passed the actual detuning is much smaller than the separation of the ratio).
  Source: `08-mixed.tex:587–597,646–675,1024–1032,1152–1183,1299–1303`. -/
  bin_transition_estimate :
    let pres : (ν : ℝ) → 0 ≤ ν → Bool → ℤ → FlagPresentation baseExtension := fun ν hν st p =>
      (basePres ν hν).withRoomValue (room ν hν st p) (room_open ν hν st p)
        (value ν hν st p) (value_analytic ν hν st p)
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j < m) (hl : lead.val < j) (hb : j < binLimit) (α : Space j) (cut : ℝ),
    ∃ (N Nw Np : ℕ) (Cst ρ M C₀ ε₀ e₀ : ℝ), 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
      (∀ q ∈ (basePres ν hν).droppedPairs j hj α cut N,
        cut ≤ (basePres ν hν).nodeExponent j hj (q.1 + q.2)) ∧
      ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, (basePres ν hν).Matches (j + 1) hj (Fin.snoc α a) β) → a ∈ terms) →
        ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
          x₀ ∈ (pres ν hν (bandStage binNode j) p).extractDomain j →
          complexOrdinaryPart x₀ ∈ boxRoom →
          (∀ l : Fin m, j ≤ l.val → ‖flagScales baseExtension x₀ l‖ ≤ W) →
          (j ≤ binNode.val → (poleRatio ν hν).Regular ((basePres ν hν).pointAt j x₀) ∧
            poleRatioSector (poleInverseRadius ν hν)
              ((poleRatio ν hν).value ((basePres ν hν).pointAt j x₀)) ∧
            (poleLattices ν hν j).Separated
              ((poleRatio ν hν).value ((basePres ν hν).pointAt j x₀)) delta ∧
            ‖(poleRatio ν hν).value ((basePres ν hν).pointAt j x₀)‖ ≤ W ∧
            ∃ delta' : ℝ, 0 < delta' ∧
              (poleLattices ν hν j).Separated
                ((poleRatio ν hν).value ((basePres ν hν).pointAt j x₀)) delta' ∧
              detuning ν hν j x₀ ≤ e₀ * delta') →
          (∀ t, ¬ (basePres ν hν).Early j t → ‖(basePres ν hν).argument t x₀‖ ≤ e₀) →
          (∀ t, (basePres ν hν).Current j t →
            ‖(basePres ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
          (∀ t, ‖(basePres ν hν).shifted (j + 1) t x₀‖ ≤ W) →
          ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
          binModulus baseExtension binNode x ∈ binRange p →
          x ∈ (pres ν hν (bandStage binNode j) p).extractDomain j ∧
          ‖(pres ν hν (bandStage binNode j) p).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales baseExtension x ⟨j, hj⟩) *
                (pres ν hν (bandStage binNode j) p).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
              ∑ q ∈ (basePres ν hν).droppedPairs j hj α cut N,
                ‖Complex.exp (-((basePres ν hν).nodeExponent j hj (q.1 + q.2) : ℂ) *
                  flagScales baseExtension x ⟨j, hj⟩)‖
  /-- A same-stage child extraction is defined on the quantitative bin ball.
  Source: `08-mixed.tex:587–597,1132–1155,1166–1183`. -/
  bin_child_ball :
    let pres : (ν : ℝ) → 0 ≤ ν → Bool → ℤ → FlagPresentation baseExtension := fun ν hν st p =>
      (basePres ν hν).withRoomValue (room ν hν st p) (room_open ν hν st p)
        (value ν hν st p) (value_analytic ν hν st p)
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m), lead.val < j → j < binLimit →
      ∃ (Np : ℕ) (ρ C₀ ε₀ e₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
        ∀ (p : ℤ),
          ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
            x₀ ∈ (pres ν hν (bandStage binNode j) p).extractDomain j →
            complexOrdinaryPart x₀ ∈ boxRoom →
            (∀ l : Fin m, j ≤ l.val → ‖flagScales baseExtension x₀ l‖ ≤ W) →
            (j ≤ binNode.val → (poleRatio ν hν).Regular ((basePres ν hν).pointAt j x₀) ∧
              poleRatioSector (poleInverseRadius ν hν)
                ((poleRatio ν hν).value ((basePres ν hν).pointAt j x₀)) ∧
              (poleLattices ν hν j).Separated
                ((poleRatio ν hν).value ((basePres ν hν).pointAt j x₀)) delta ∧
              ‖(poleRatio ν hν).value ((basePres ν hν).pointAt j x₀)‖ ≤ W ∧
              ∃ delta' : ℝ, 0 < delta' ∧
                (poleLattices ν hν j).Separated
                  ((poleRatio ν hν).value ((basePres ν hν).pointAt j x₀)) delta' ∧
                detuning ν hν j x₀ ≤ e₀ * delta') →
            (∀ t, ¬ (basePres ν hν).Early j t → ‖(basePres ν hν).argument t x₀‖ ≤ e₀) →
            (∀ t, (basePres ν hν).Current j t →
              ‖(basePres ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
            (∀ t, ‖(basePres ν hν).shifted (j + 1) t x₀‖ ≤ W) →
            ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
            binModulus baseExtension binNode x ∈ binRange p →
            x ∈ (pres ν hν (bandStage binNode j) p).extractDomain (j + 1)
  /-- Final cutoff-free extractions use ordinary fixed polydiscs. Source: `08-mixed.tex:1175–1183`. -/
  final_later_bound : ∀ ν (hν : 0 ≤ ν) (j : ℕ) (p : ℤ), binLimit ≤ j → ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ x ∈ ((basePres ν hν).withRoomValue (room ν hν true p) (room_open ν hν true p) (value ν hν true p) (value_analytic ν hν true p)).extractDomain j,
      (∀ t, (basePres ν hν).Early (j + 1) t → ¬ (basePres ν hν).Early j t →
        ‖(basePres ν hν).argument t x‖ ≤ ρ / 4) →
      ∀ y : (Fin (basePres ν hν).count → ℂ) × ComplexSpace n,
        y.2 = ((basePres ν hν).pointAt (j + 1) x).2 →
        (∀ t, ‖y.1 t - ((basePres ν hν).pointAt (j + 1) x).1 t‖ ≤ ρ) →
        y ∈ wideRoom ν hν true p ∧ ‖value ν hν true p y‖ ≤ M
  /-- Uniform zero-section polydiscs in the final presentation, including ordinary inputs.
  The radius and bound are chosen for each charge and bin before the ordinary centre.
  Source: `08-mixed.tex:1230–1252,1375–1400`. -/
  final_zero_section_bound : ∀ ν (hν : 0 ≤ ν) (p : ℤ), ∃ ρ M : ℝ, 0 < ρ ∧
    ∀ w ∈ boxRoom, ∀ y : (Fin (basePres ν hν).count → ℂ) × ComplexSpace n,
      (∀ t, ‖y.1 t‖ ≤ ρ) → ‖y.2 - w‖ ≤ ρ →
      y ∈ wideRoom ν hν true p ∧ ‖value ν hν true p y‖ ≤ M
  /-- From the first band without bins on, the far bins of a label agree with the label's bin.
  Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  final_agree : ∀ ν (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m) (α : Space j), binLimit ≤ j → ∀ p, finalBin α ≤ p →
    ∀ x ∈ ((basePres ν hν).withRoomValue (room ν hν true p) (room_open ν hν true p) (value ν hν true p) (value_analytic ν hν true p)).extractDomain j, x ∈ ((basePres ν hν).withRoomValue (room ν hν true (finalBin α)) (room_open ν hν true (finalBin α)) (value ν hν true (finalBin α)) (value_analytic ν hν true (finalBin α))).extractDomain j →
      ((basePres ν hν).withRoomValue (room ν hν true p) (room_open ν hν true p) (value ν hν true p) (value_analytic ν hν true p)).extract j hj α x = ((basePres ν hν).withRoomValue (room ν hν true (finalBin α)) (room_open ν hν true (finalBin α)) (value ν hν true (finalBin α)) (value_analytic ν hν true (finalBin α))).extract j hj α x
  /-- The crossing of the bin node: on the fringe of band `binNode`, at ready room points of a controlled test whose
  later arguments are small, the test input lies in the stage-false extraction domain at `binNode + 1` of each of its
  bins, and the retained ratio at the extraction point `pointAt (binNode + 1)` (the theta slots of first index
  `binNode` set to zero) is regular, in the sector and separated from the pole lattices of index `binNode + 1` with the
  fringe loss, and it is transverse (`poleRatioTransverse`: the lifted argument tends to `±π/2` at the fringe). On the
  fringe the theta slots are `≤ K exp (-c Re Z_k)` and the ratio is transverse, `|Im C| ≳ |C|`, so zeroing them keeps the
  pole-free disc and the margin.
  Source: `08-mixed.tex:129–140,611–613,1057–1061,1144–1183`. -/
  pole_crossing : ∀ ν (hν : 0 ≤ ν) (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ Ka e₀ : ℝ, 0 ≤ Ka ∧ 0 < e₀ ∧ ∀ eps : ℝ, 0 < eps →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign binNode).fringe → H.Ready T.path z.re →
        (ChartTestRooms (baseExtension.restrict radius radius_pos) T ∨ ∃ p : ℤ, T.input z ∈
          (((basePres ν hν).withRoomValue (room ν hν false p) (room_open ν hν false p)
            (value ν hν false p) (value_analytic ν hν false p)).restrictBall radius radius_pos).extractDomain binNode.val) →
      ∀ p : ℤ, binModulus baseExtension binNode (T.input z) ∈ binRange p →
        (∀ t, ¬ (basePres ν hν).Early (binNode.val + 1) t → ‖(basePres ν hν).argument t (T.input z)‖ ≤ e₀) →
        T.input z ∈ ((basePres ν hν).withRoomValue (room ν hν false p) (room_open ν hν false p) (value ν hν false p)
          (value_analytic ν hν false p)).extractDomain (binNode.val + 1) ∧
        (poleRatio ν hν).Regular ((basePres ν hν).pointAt (binNode.val + 1) (T.input z)) ∧
        poleRatioSector (poleInverseRadius ν hν)
          ((poleRatio ν hν).value ((basePres ν hν).pointAt (binNode.val + 1) (T.input z))) ∧
        poleRatioTransverse ((poleRatio ν hν).value ((basePres ν hν).pointAt (binNode.val + 1) (T.input z))) ∧
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
          (poleLattices ν hν (binNode.val + 1)).Separated
            ((poleRatio ν hν).value ((basePres ν hν).pointAt (binNode.val + 1) (T.input z))) delta ∧
          Real.log delta⁻¹ ≤ Ka + eps * ((T.geometry.determination sign binNode).scale binNode z).re
  /-- The two stages agree at band `k + 1` up to `e^{-a 2^p}` on bin `p` (Gevrey/full replacement at the
  ratio's fringe, `lem:mixed-small-formal`, `lem:mixed-fast-gevrey`), with the finite pole-preserving loss
  `delta⁻¹ ^ N` of a separation margin `delta` of the ratio at the extraction point (the stage-false value is
  meromorphic in the retained ratio; transversality at the fringe, `08-mixed.tex:728–733,1057–1061`: the inverse ratio
  lies in the cone `3‖h‖/4 < |Im h|` (`poleRatioTransverse`), inside the cone `‖h‖/2 < |Im h|` of the tail and
  optimal-truncation estimates), at points whose ordinary
  part lies in the box room, where the backgrounds bound the ratio unit (so `|h| ≍ 2^{-p}` on the bin), and whose
  scales from band `k + 1` on are at most `W` (the scales move by a factor `1 + O(ε)` only on balls of radius
  `ε / (C₀ W)^{m+1}`, `point_motion`, so the Cauchy radius of the comparison is `c₀ δ / (W^{m+1} 2^p)`).
  Source: `08-mixed.tex:664–670,707–768,1056–1137`. -/
  stage_close : ∀ ν (hν : 0 ≤ ν) (α : Space (binNode.val + 1))
    (word : List (ComplexDerivativeSlot (n + k))), ∃ (Kc ac : ℝ) (N : ℕ), 0 < ac ∧
    ∀ (p : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)), 1 ≤ W → 0 < delta → delta ≤ 1 →
      ((poleRatio ν hν).Regular ((basePres ν hν).pointAt (binNode.val + 1) x) ∧
        poleRatioSector (poleInverseRadius ν hν)
          ((poleRatio ν hν).value ((basePres ν hν).pointAt (binNode.val + 1) x)) ∧
        (poleLattices ν hν (binNode.val + 1)).Separated
          ((poleRatio ν hν).value ((basePres ν hν).pointAt (binNode.val + 1) x)) delta) →
      poleRatioTransverse ((poleRatio ν hν).value ((basePres ν hν).pointAt (binNode.val + 1) x)) →
      complexOrdinaryPart x ∈ boxRoom →
      x ∈ ((basePres ν hν).withRoomValue (room ν hν false p) (room_open ν hν false p) (value ν hν false p) (value_analytic ν hν false p)).extractDomain (binNode.val + 1) →
      x ∈ ((basePres ν hν).withRoomValue (room ν hν true p) (room_open ν hν true p) (value ν hν true p) (value_analytic ν hν true p)).extractDomain (binNode.val + 1) →
      binModulus baseExtension binNode x ∈ binRange p →
      (∀ l : Fin m, binNode.val + 1 ≤ l.val → ‖flagScales baseExtension x l‖ ≤ W) →
      (∀ t, ‖(basePres ν hν).shifted (binNode.val + 1) t x‖ ≤ W) →
      ‖complexIndependentJet word (fun y =>
        ((basePres ν hν).withRoomValue (room ν hν false p) (room_open ν hν false p) (value ν hν false p) (value_analytic ν hν false p)).extract (binNode.val + 1) binNode.isLt α y -
          ((basePres ν hν).withRoomValue (room ν hν true p) (room_open ν hν true p) (value ν hν true p) (value_analytic ν hν true p)).extract (binNode.val + 1) binNode.isLt α y) x‖ ≤
        Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * (2 : ℝ) ^ p))
  /-- The source mechanism of each band (`none`: neighbouring bins agree on far bins) and its validity
  as a cutoff mechanism of `SourceMechanism.cutoff`.
  Source: `08-mixed.tex:707–768,1041–1071,1185–1222`. -/
  sourceMechanism : ℕ → Option (Fin m × Option (Fin m))
  /-- Source: `08-mixed.tex:707–768,1041–1071,1185–1222`. -/
  sourceMechanism_spec : ∀ (j : Fin m) (node : Fin m) (cos : Option (Fin m)),
    sourceMechanism j.val = some (node, cos) →
      node < j ∧ node ∉ Set.range F.freeNode ∧ (∀ l, l < j → F.coefficient node l = 0) ∧
        ∀ l, cos = some l → j ≤ l
  /-- A cosine source uses the other primary clock at its positive leading node. The existing
  presentation weight reserves the coefficient ratios needed for side dominance.
  Source: `08-mixed.tex:105–127,438–517,1185–1188`. -/
  source_cos_clock : ∀ (j node l : Fin m),
    sourceMechanism j.val = some (node, some l) →
    ∃ p : Fin A.primaryCount,
      A.clockExpression (otherMixedClock poleDominant) = .primary p ∧
      0 < (A.primary p).coefficient l ∧
      (∀ s, s < l → (A.primary p).coefficient s = 0) ∧
      4 * ∑ s, |if s = l then 0 else
        (A.primary p).coefficient s / (A.primary p).coefficient l| ≤ extraWeight
  /-- Neighbouring bins agree up to the cost of the band's mechanism (`08-mixed.tex:695–702`).
  On a meromorphic band the bound carries the finite pole-preserving loss of a separation margin. On the leading band the bound is asked only where the real scale of the cosine node `l` is controlled by
  the other clock `R`, `Re Z_l ≤ Kr (Kr + Re R)` with `Kr` fixed before the constants: the usable-band comparison
  `Re R ≍ |Z_l| cos (Im f_l)` (`08-mixed.tex:111–117`) that identifies the two costs (`1185–1188`); on the band rooms
  of the tests where the chart is used it follows from the side dominance of the clock's primary combination.
  The scales from node `j` on are asked at most `W` at `x`, as in `bin_transition_estimate`: the Cauchy radius of the
  stage-false value about the band point is a power of `δ / W` (`08-mixed.tex:646–675`).
  Source: `08-mixed.tex:111–117,646–675,707–768,1041–1071,1185–1222`. -/
  neighbour_close : ∀ ν (hν : 0 ≤ ν) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n + k))) (Kr : ℝ), 0 < Kr → lead < j → j.val < binLimit →
    ∃ (p₀ : ℤ) (Kc ac : ℝ) (N : ℕ), 0 < ac ∧ ∀ (p : ℤ), p₀ ≤ p →
      ∀ (W delta : ℝ) (x : ComplexSpace (n + k)), 1 ≤ W → 0 < delta → delta ≤ 1 →
      (j ≤ binNode → (poleRatio ν hν).Regular ((basePres ν hν).pointAt j.val x) ∧
        poleRatioSector (poleInverseRadius ν hν)
          ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val x)) ∧
        (poleLattices ν hν j.val).Separated
          ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val x)) delta) →
      complexOrdinaryPart x ∈ boxRoom →
      x ∈ ((basePres ν hν).withRoomValue (room ν hν (bandStage binNode j.val) p) (room_open ν hν (bandStage binNode j.val) p) (value ν hν (bandStage binNode j.val) p) (value_analytic ν hν (bandStage binNode j.val) p)).extractDomain j.val →
      x ∈ ((basePres ν hν).withRoomValue (room ν hν (bandStage binNode j.val) (p + 1)) (room_open ν hν (bandStage binNode j.val) (p + 1)) (value ν hν (bandStage binNode j.val) (p + 1)) (value_analytic ν hν (bandStage binNode j.val) (p + 1))).extractDomain j.val →
      binModulus baseExtension binNode x ∈ binRange p →
      (∀ t, ‖(basePres ν hν).shifted j.val t x‖ ≤ W) →
      (∀ l : Fin m, j.val ≤ l.val → ‖flagScales baseExtension x l‖ ≤ W) →
      (∀ (node l : Fin m), sourceMechanism j.val = some (node, some l) →
        (flagScales baseExtension x l).re ≤
          Kr * (Kr + (flagComplexClock baseExtension (A.clockExpression (otherMixedClock poleDominant))
            (baseData.clock (otherMixedClock poleDominant)) x).re)) →
      ‖complexIndependentJet word (fun y =>
        ((basePres ν hν).withRoomValue (room ν hν (bandStage binNode j.val) p) (room_open ν hν (bandStage binNode j.val) p) (value ν hν (bandStage binNode j.val) p) (value_analytic ν hν (bandStage binNode j.val) p)).extract j.val j.isLt.le α y -
          ((basePres ν hν).withRoomValue (room ν hν (bandStage binNode j.val) (p + 1)) (room_open ν hν (bandStage binNode j.val) (p + 1)) (value ν hν (bandStage binNode j.val) (p + 1)) (value_analytic ν hν (bandStage binNode j.val) (p + 1))).extract j.val j.isLt.le α y) x‖ ≤
        match sourceMechanism j.val with
        | none => 0
        | some (node, cos) =>
          Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * mechanismCost baseExtension node cos x))
  /-- On a meromorphic band with a source mechanism, at tests with the chart rooms, the logarithm of
  the pole margin is smaller than any fixed multiple of the mechanism cost, up to a constant fixed
  first, so that the pole loss of `neighbour_close` is absorbed by decreasing its rate.
  Source: `08-mixed.tex:595–613,651–662,707–727`. -/
  pole_cost : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    ∀ (node : Fin m) (cos : Option (Fin m)), sourceMechanism j.val = some (node, cos) →
    ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ Ka : ℝ, 0 ≤ Ka ∧ ∀ eps : ℝ, 0 < eps →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (baseExtension.restrict radius radius_pos) boxRoom M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
          (poleLattices ν hν j.val).Separated ((poleRatio ν hν).value ((basePres ν hν).pointAt j.val (T.input z))) delta ∧
          Real.log delta⁻¹ ≤ Ka + eps * mechanismCost baseExtension node cos (T.input z)
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  array : PairedArray m n b
  /-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  array_before : ∀ sign (e : Space m), (array sign).coeff (exponentOfCoordinates m e) ≠ 0 →
    ∀ l : Fin m, l < lead → e l = 0
  /-- The terminal coefficient germs are those of the terminal extraction of the label's bin.
  Source: `08-mixed.tex:1138–1183,1366–1408`. -/
  leaf : ∀ sign (e : Space m), (array sign).coeff (exponentOfCoordinates m e) =
    ordinaryGermAt b (fun t => if hν : 0 ≤ weightedCharge lead leadCoeff e then
      ((basePres _ hν).withRoomValue (room _ hν true (finalBin e)) (room_open _ hν true (finalBin e)) (value _ hν true (finalBin e)) (value_analytic _ hν true (finalBin e))).extract m le_rfl e (Fin.append (complexify t) (0 : ComplexSpace k)) else 0)
  /-- On each meromorphic band the retained ratio at a test input is the bin scale times a bounded factor whose
  argument is small against the angular phase, at every ready room point of every controlled test with box room
  `boxRoom` (the pre-chart's shape on the box room); so the ratio value is at most a fixed multiple of the bin scale.
  Source: `08-mixed.tex:120–140,587–595,646–650`. -/
  ratio_shape : ∀ ν (hν : 0 ≤ ν) (j : Fin m), lead < j → j ≤ binNode →
    RetainedRatioShape (baseExtension.restrict radius radius_pos) boxRoom binNode j
      (fun x => (poleRatio ν hν).value ((basePres ν hν).pointAt j.val x)) extraWeight

namespace MixedWeightedChart

variable {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
variable (X : MixedWeightedChart word A)

/-- The chart extension of the raw functions. -/
def extension : FlagChartExtension D := X.baseExtension.restrict X.radius X.radius_pos

/-- The chart data of the raw functions. -/
def data : MixedChartData A X.extension := X.baseData.restrict X.radius X.radius_pos

/-- The presentation of a charge at a stage and a bin. -/
def pres (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (p : ℤ) : FlagPresentation X.baseExtension :=
  (X.basePres ν hν).withRoomValue (X.room ν hν s p) (X.room_open ν hν s p) (X.value ν hν s p)
    (X.value_analytic ν hν s p)

/-- The charge of a label. -/
def charge {j : ℕ} (α : Space j) : ℝ := weightedCharge X.lead X.leadCoeff α

/-- The presentation of the raw functions of a charge at a stage and a bin: restricted to the chart
ball. -/
def rawPres (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (p : ℤ) : FlagPresentation X.extension :=
  (X.pres ν hν s p).restrictBall X.radius X.radius_pos

/-- The weight of bin `p` at a complex independent input. -/
def weight (p : ℤ) (x : ComplexSpace (n + k)) : ℝ := binWeight p (binModulus X.extension X.binNode x)

end MixedWeightedChart

end Hilbert16.MixedLayers
