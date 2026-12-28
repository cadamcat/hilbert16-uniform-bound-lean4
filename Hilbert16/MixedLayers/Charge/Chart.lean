import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Charge charts of comparable mixed passages

A charge chart bundles what the flag dispersal of a comparable mixed passage uses: holomorphic
chart data on a complex ball of radius `4r` (raw functions live on the restriction to radius `r`),
the continued passage (central function up to the leading node of `L`), and for every charge
`ν ≥ 0` a flag presentation whose extractions are the raw functions after the leading node,
together with the analytic facts the growth, transition and coverage estimates need: bounds of
the extractions on small balls, room membership for small late arguments, coverage of the central
domain, the leading-child identity and the charge expansion of the passage, bounds of the
presentation values on polydiscs, and the terminal array with its coefficient germs. Proportional
and separated comparable clocks are two instances.

Source: `08-mixed.tex:209–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.FlagPresentation

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

variable {E : FlagChartExtension D}

/-- A flag presentation restricted to the chart of radius `ρ`: ordinary domain and room cut by the
complex ball of radius `ρ`; the same arguments, factors and value. -/
def restrictBall (P : FlagPresentation E) (ρ : ℝ) (hρ : 0 < ρ) : FlagPresentation (E.restrict ρ hρ) where
  count := P.count
  exponent := P.exponent
  exponent_positive := P.exponent_positive
  ordinaryDomain := P.ordinaryDomain ∩ Metric.ball (complexify b) ρ
  ordinaryDomain_open := P.ordinaryDomain_open.inter Metric.isOpen_ball
  ordinaryDomain_chart := fun _ hw => ⟨P.ordinaryDomain_chart hw.1, hw.2⟩
  factor := P.factor
  factor_analytic := fun t => (P.factor_analytic t).mono inter_subset_left
  room := P.room ∩ {y | y.2 ∈ Metric.ball (complexify b) ρ}
  room_open := P.room_open.inter (Metric.isOpen_ball.preimage continuous_snd)
  value := P.value
  analytic := P.analytic.mono inter_subset_left

/-- The charge part of a presentation at a complex independent input: its value at the actual
arguments. -/
def chargePart (P : FlagPresentation E) (x : ComplexSpace (n + k)) : ℂ := P.value (P.pointAt 0 x)

/-- The side weight a presentation needs: for every argument the ratio sum of its exponent against the
first nonzero entry, and the size of its exponent. -/
def sideWeight (P : FlagPresentation E) : ℝ :=
  ∑ t : Fin P.count, ((if h : flagFirstIndex (P.exponent t) < m then
    2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), h⟩ then 0
      else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), h⟩|
  else 0) + ∑ l, |P.exponent t l|)

end Hilbert16.OneRateLayers.FlagPresentation

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A charge chart of a comparable mixed substitution: chart data, the continued passage,
presentations for the nonnegative charges, a box room and the analytic facts of the dispersal. -/
structure MixedChargeChart (G : MixedTreeCoefficients S) (c₀ : ℝ) (word : List (Fin a))
    (A : PrimitiveFlagMap (.mixed S C) D) where
  baseExtension : FlagChartExtension D
  baseData : MixedChartData A baseExtension
  radius : ℝ
  radius_pos : 0 < radius
  ball_inside : Metric.ball (fun j => (b j : ℂ)) (4 * radius) ⊆ baseData.ordinaryDomain
  passage : MixedComparablePassage G c₀
  reference : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈
    mixedFreeDomain passage (baseData.restrict radius radius_pos)
  nodes_pos : 0 < m
  ratio_pos : 0 < c₀
  clock_lead : ∀ (i : Fin 2) (l : Fin m), l < mixedLeadNode A → clockCoefficients (A.clockExpression i) l = 0
  /-- The leading affine coefficients of the two clocks have the limiting ratio. The detuning
  therefore has only later affine nodes and bounded ordinary terms.
  Source: `08-mixed.tex:220–234`. -/
  clock_ratio : clockCoefficients (A.clockExpression 1) (mixedLeadNode A) =
    c₀ * clockCoefficients (A.clockExpression 0) (mixedLeadNode A)
  chargeSet : Set ℝ
  pres : (ν : ℝ) → 0 ≤ ν → FlagPresentation baseExtension
  pres_ordinary : ∀ ν hν, (pres ν hν).ordinaryDomain = baseData.ordinaryDomain
  monoid_finite : Retest.PrefixLeftFinite (AddSubmonoid.closure {e | ∃ ν ∈ chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
    e = exponentOfCoordinates m ((pres ν hν).exponent t)} : Set (Retest.FlagExponent m))
  exponent_before : ∀ ν (hν : 0 ≤ ν) t (l : Fin m), l < mixedLeadNode A → (pres ν hν).exponent t l = 0
  charge_slot : ∀ ν ∈ chargeSet, ∀ hν : 0 < ν, ∃ t, (pres ν hν.le).exponent t (mixedLeadNode A) = ν * mixedLeadCoeff A
  value_zero : ∀ ν (hν : 0 ≤ ν), ν ∉ chargeSet → (pres ν hν).value = 0
  boxRoom : Set (ComplexSpace n)
  boxRoom_open : IsOpen boxRoom
  germ_mem_boxRoom : (fun j => (b j : ℂ)) ∈ boxRoom
  boxRoom_sub : boxRoom ⊆ (baseData.restrict radius radius_pos).ordinaryDomain ∩
    Metric.ball (fun j => (b j : ℂ)) radius ∩
    {w | (mixedComplexLayout C (fun j => (baseData.bounded j).value w)).2 ∈
      mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius (mixedTreeSize G).parameterRadius}
  extraWeight : ℝ
  extraWeight_nonneg : 0 ≤ extraWeight
  prefix_ball : ∀ (j : Fin m) (α : Space j.val), (mixedLeadNode A).val < j.val → ∀ hν : 0 ≤ mixedLeadCharge A α,
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ ((pres _ hν).restrictBall radius radius_pos).extractDomain j.val,
        (∀ l, j ≤ l → ‖flagScales baseExtension x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales baseExtension x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ ((pres _ hν).extract j.val j.isLt.le α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖(pres _ hν).extract j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s)
  extract_small : ∀ ν (hν : 0 ≤ ν), ∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℕ) (x : ComplexSpace (n + k)),
    complexOrdinaryPart x ∈ boxRoom →
    (∀ t, ¬ (pres ν hν).Early j t → ‖(pres ν hν).argument t x‖ ≤ δ) →
    x ∈ ((pres ν hν).restrictBall radius radius_pos).extractDomain j
  central_cover : ∀ (W : PacketRequest m n k b), 2 + extraWeight ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus), ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ boxRoom) →
        ChartTestRooms (baseExtension.restrict radius radius_pos) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j.val ≤ (mixedLeadNode A).val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ mixedCentralDomain passage (baseData.restrict radius radius_pos)
  lead_child : ∀ (c : ℝ) (hν : 0 ≤ mixedLeadCharge A
      (Fin.snoc (0 : Space (mixedLeadNode A).val) c : Space ((mixedLeadNode A).val + 1)))
    (hm : (mixedLeadNode A).val + 1 ≤ m) (x : ComplexSpace (n + k)),
    x ∈ (pres _ hν).extractDomain ((mixedLeadNode A).val + 1) →
    Complex.exp (-(c : ℂ) * flagScales baseExtension x (mixedLeadNode A)) *
        (pres _ hν).extract _ hm (Fin.snoc (0 : Space (mixedLeadNode A).val) c : Space ((mixedLeadNode A).val + 1)) x =
      (pres _ hν).chargePart x
  expansion : ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ K₁ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x ∈ mixedCentralDomain passage baseData,
    (∀ ν (hν : 0 ≤ ν), ν ∈ chargeSet → ν < N → x ∈ (pres ν hν).extractDomain 0) →
    L₀ ≤ ((baseData.point x).1.1).re → ‖(baseData.point x).1.1‖ ≤ ((baseData.point x).1.1).re ^ σ →
    ‖(baseData.point x).1.2 - (c₀ : ℂ) * (baseData.point x).1.1‖ ≤ δ₁ * ‖(baseData.point x).1.1‖ →
    |((baseData.point x).1.2 - (c₀ : ℂ) * (baseData.point x).1.1).re| ≤ δ₁ * ((baseData.point x).1.1).re →
    ‖mixedComplexJet passage C word (baseData.point x) -
        ∑ᶠ ν ∈ {ν | ν ∈ chargeSet ∧ ν < N}, (if hν : 0 ≤ ν then (pres ν hν).chargePart x else 0)‖ ≤
      K₁ * Real.exp (-((N - ε) * ((baseData.point x).1.1).re))
  wideRoom : (ν : ℝ) → (hν : 0 ≤ ν) → Set ((Fin (pres ν hν).count → ℂ) × ComplexSpace n)
  wideRoom_open : ∀ ν hν, IsOpen (wideRoom ν hν)
  room_sub_wide : ∀ ν hν, (pres ν hν).room ⊆ wideRoom ν hν
  wide_analytic : ∀ ν hν, AnalyticOnNhd ℂ (pres ν hν).value (wideRoom ν hν)
  later_bound : ∀ ν (hν : 0 ≤ ν) (j : ℕ), (mixedLeadNode A).val < j → ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ x ∈ ((pres ν hν).restrictBall radius radius_pos).extractDomain j,
      (∀ t, (pres ν hν).Early (j + 1) t → ¬ (pres ν hν).Early j t → ‖(pres ν hν).argument t x‖ ≤ ρ / 4) →
      ∀ y : (Fin (pres ν hν).count → ℂ) × ComplexSpace n, y.2 = ((pres ν hν).pointAt (j + 1) x).2 →
        (∀ t, ‖y.1 t - ((pres ν hν).pointAt (j + 1) x).1 t‖ ≤ ρ) →
        y ∈ wideRoom ν hν ∧ ‖(pres ν hν).value y‖ ≤ M
  /-- The presentation values are bounded on a uniform polydisc about the zero section over the box
  room, in the small arguments and the ordinary inputs together: the box room keeps a positive
  distance to the ordinary conditions of the wide room, where every small argument may vanish.
  Source: `08-mixed.tex:1240–1246` (common compact boxes at positive distance from the larger
  analytic domains, with common suprema and Cauchy bounds). -/
  zero_section_bound : ∀ ν (hν : 0 ≤ ν), ∃ ρ M : ℝ, 0 < ρ ∧ ∀ w ∈ boxRoom,
    ∀ y : (Fin (pres ν hν).count → ℂ) × ComplexSpace n, (∀ t, ‖y.1 t‖ ≤ ρ) → ‖y.2 - w‖ ≤ ρ →
      y ∈ wideRoom ν hν ∧ ‖(pres ν hν).value y‖ ≤ M
  array : PairedArray m n b
  array_before : ∀ sign (e : Space m), (array sign).coeff (exponentOfCoordinates m e) ≠ 0 →
    ∀ l : Fin m, l < mixedLeadNode A → e l = 0
  leaf : ∀ sign (e : Space m), (array sign).coeff (exponentOfCoordinates m e) =
    ordinaryGermAt b (fun t => if hν : 0 ≤ mixedLeadCharge A e then
      (pres _ hν).extract m le_rfl e (Fin.append (complexify t) (0 : ComplexSpace k)) else 0)

namespace MixedChargeChart

variable {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
variable (X : MixedChargeChart G c₀ word A)

/-- The chart extension of the raw functions. -/
def extension : FlagChartExtension D := X.baseExtension.restrict X.radius X.radius_pos

/-- The chart data of the raw functions. -/
def data : MixedChartData A X.extension := X.baseData.restrict X.radius X.radius_pos

/-- The presentation of the raw functions of a charge: restricted to the chart ball. -/
def rawPres (ν : ℝ) (hν : 0 ≤ ν) : FlagPresentation X.extension :=
  (X.pres ν hν).restrictBall X.radius X.radius_pos

/-- The presentation of a charge on its wide room. -/
def widePres (ν : ℝ) (hν : 0 ≤ ν) : FlagPresentation X.baseExtension :=
  { X.pres ν hν with
    room := X.wideRoom ν hν
    room_open := X.wideRoom_open ν hν
    analytic := X.wide_analytic ν hν }

/-- The terminal value at an exponent tuple. -/
def leafValue (e : Space m) (w : ComplexSpace n) : ℂ :=
  if hν : 0 ≤ mixedLeadCharge A e then (X.pres _ hν).extract m le_rfl e (Fin.append w (0 : ComplexSpace k)) else 0

end MixedChargeChart

end Hilbert16.MixedLayers
