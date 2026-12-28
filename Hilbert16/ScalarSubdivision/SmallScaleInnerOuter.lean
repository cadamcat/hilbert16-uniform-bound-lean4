import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PhysicalScalarSmoothness
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedInnerOuterCoverage
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Outer and inner pieces of a small positive prepared chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open scoped Topology ContDiff
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a} (P : ScalarIdentityPiece A)
    {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

/-- Positive state below `η` whose prepared scale lies below `δ`.
Source: 09-subdivision.tex:467–493. -/
def smallScalePositiveRegion (Q : PreparedFamily V f) (i : Fin N) (δ η : ℝ) :
    Set (Space (a + 2)) :=
  {x | x ∈ preparedClockRegion P V ∧ 0 < (P.coordinate x).2 ∧
    (P.coordinate x).2 < η ∧ preparedScaleValue P Q i x < δ}

theorem smallScalePositiveRegion_definable (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N) (δ η : ℝ) :
    GloballySubanalytic (smallScalePositiveRegion P Q i δ η) := by
  let T := preparedClockPiece P hV hopen Q
  have hu : GloballySubanalyticOn T.region (fun x => (P.coordinate x).2) :=
    globallySubanalyticOn_mono (by simpa using P.coordinate_definable 1)
      T.region_definable (fun _ hx => hx.1)
  have hc (c : ℝ) : GloballySubanalyticOn T.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn T.region_definable (MvPolynomial.C c)
  have h := ((globallySubanalytic_lt (hc 0) hu).inter
    (globallySubanalytic_lt hu (hc η))).inter
      (globallySubanalytic_lt (preparedScaleValue_definable P hV hopen Q i) (hc δ))
  convert h using 1
  ext x
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _)) ∧ (_ ∧ _)
  tauto

theorem smallScalePositiveRegion_fiber_open (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N) (δ η : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈
      smallScalePositiveRegion P Q i δ η} := by
  let T := preparedClockPiece P hV hopen Q
  have hc (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ T.region} := continuousOn_const
  have hu (p : Space a) : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ T.region} :=
    fun z hz => (P.coordinate_analytic p z hz.1).continuousAt.snd.continuousWithinAt
  have hs (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue P Q i (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ T.region} := by
    apply (preparedClockScale_continuous P hV hopen Q i p).congr
    intro z _
    simp only [preparedScaleValue, Fin.append_left]
  have h := ((scalarComparison_fiber_open T (fun _ => 0) (fun x => (P.coordinate x).2)
    (hc 0) hu p).inter (scalarComparison_fiber_open T
      (fun x => (P.coordinate x).2) (fun _ => η) hu (hc η) p)).inter
    (scalarComparison_fiber_open T (preparedScaleValue P Q i) (fun _ => δ) hs (hc δ) p)
  convert h using 1
  ext z
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _)) ∧ (_ ∧ _)
  tauto

def smallScalePositivePiece (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N) (δ η : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece P (smallScalePositiveRegion P Q i δ η) (fun _ hx => hx.1.1)
    (smallScalePositiveRegion_fiber_open P hV hopen Q i δ η)
    (smallScalePositiveRegion_definable P hV hopen Q i δ η)

/-- A nonnegative scale below `δ` lies in the far outer chart or in the
inner chart of radius `2H`. Equality with the far threshold is inner.
Source: 09-subdivision.tex:467–493,566–573. -/
theorem smallScale_outer_or_inner (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    {H δ η : ℝ} (hH : 0 < H)
    (hnonneg : ∀ x ∈ preparedClockRegion P V, 0 ≤ preparedScaleValue P Q i x)
    {x : Space (a + 2)} (hx : x ∈ smallScalePositiveRegion P Q i δ η) :
    x ∈ preparedOuterRegion P Q i H η ∨
      x ∈ preparedInnerCoreRegion P hV hopen Q i hne δ (2 * H) := by
  have hstate : 0 < (P.coordinate x).2 := hx.2.1
  have hroom : (P.coordinate x).2 < η := hx.2.2.1
  have hsmall : preparedScaleValue P Q i x < δ := hx.2.2.2
  by_cases hz : preparedScaleValue P Q i x = 0
  · exact Or.inl (prepared_outer_of_zero_scale Q i hx.1 hstate hroom hz)
  · have hpos : 0 < preparedScaleValue P Q i x :=
      lt_of_le_of_ne (hnonneg x hx.1) (fun h => hz h.symm)
    exact prepared_outer_or_inner hV hopen Q i hne hH hx.1 hstate hroom hpos hsmall

def smallScaleOuterPiece (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N) {H : ℝ} (δ η : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece (smallScalePositivePiece P hV hopen Q i δ η)
    ((smallScalePositivePiece P hV hopen Q i δ η).region ∩ preparedOuterRegion P Q i H η)
    (fun _ hx => hx.1)
    (fun p => ((smallScalePositivePiece P hV hopen Q i δ η).region_fiber_open p).inter
      (preparedOuterRegion_fiber_open P hV hopen Q i H η p))
    ((smallScalePositivePiece P hV hopen Q i δ η).region_definable.inter
      (preparedOuterRegion_definable P hV hopen Q i H η))

def smallScaleInnerPiece (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece (smallScalePositivePiece P hV hopen Q i δ η)
    ((smallScalePositivePiece P hV hopen Q i δ η).region ∩
      preparedInnerCoreRegion P hV hopen Q i hne δ (2 * H))
    (fun _ hx => hx.1)
    (fun p => ((smallScalePositivePiece P hV hopen Q i δ η).region_fiber_open p).inter
      (preparedInnerCoreRegion_fiber_open P hV hopen Q i hne δ (2 * H) p))
    ((smallScalePositivePiece P hV hopen Q i δ η).region_definable.inter
      (preparedInnerCoreRegion_definable P hV hopen Q i hne δ (2 * H)))

/-- The part of the small positive chart already inside the strict inner
core of radius `H`. This is the chart a rank response can accept. The
doubled core still contains the overlap band. Source: 09-subdivision.tex:479–555. -/
def smallScaleStrictInnerPiece (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece (smallScalePositivePiece P hV hopen Q i δ η)
    ((smallScalePositivePiece P hV hopen Q i δ η).region ∩
      preparedInnerCoreRegion P hV hopen Q i hne δ H)
    (fun _ hx => hx.1)
    (fun p => ((smallScalePositivePiece P hV hopen Q i δ η).region_fiber_open p).inter
      (preparedInnerCoreRegion_fiber_open P hV hopen Q i hne δ H p))
    ((smallScalePositivePiece P hV hopen Q i δ η).region_definable.inter
      (preparedInnerCoreRegion_definable P hV hopen Q i hne δ H))

theorem smallScaleStrictInnerPiece_subset_core (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ) :
    (smallScaleStrictInnerPiece P hV hopen Q i hne H δ η).region ⊆
      (preparedInnerCorePiece P hV hopen Q i hne δ H).region :=
  fun _ hx => hx.2

/-- A positive state strictly below the far threshold lies in the strict
inner core, hence in the rank chart. Equality with the threshold is not
included. Source: 09-subdivision.tex:479–555. -/
theorem smallScale_strict_of_below (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    {H δ η : ℝ} {x : Space (a + 2)}
    (hx : x ∈ smallScalePositiveRegion P Q i δ η)
    (hscale : 0 < preparedScaleValue P Q i x)
    (hbelow : (P.coordinate x).2 < H * preparedScaleValue P Q i x) :
    x ∈ (smallScaleStrictInnerPiece P hV hopen Q i hne H δ η).region := by
  refine ⟨hx, hx.1, hscale, hx.2.2.2, ?_⟩
  rw [preparedStatePiece_coordinate P hV hopen Q i hne hx.1]
  have hrep : PreparedFamily.pureRepresentative Q i (clockBasePoint P x) =
      preparedScaleValue P Q i x := by
    rw [PreparedFamily.pureRepresentative_eq_clockScale Q i hx.1.2]
    simp only [preparedScaleValue, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
  change |(P.coordinate x).2 /
      PreparedFamily.pureRepresentative Q i (clockBasePoint P x)| < H
  rw [hrep, abs_of_pos (div_pos hx.2.1 hscale), div_lt_iff₀ hscale]
  simpa [mul_comm] using hbelow

/-- Equality of the state with `H * scale` on a positive small-scale fiber
lies in the closure of the strict inner core. The local chart inverse keeps
the clock, and therefore the prepared scale, while the state decreases.
Source: 09-subdivision.tex:467–493,540–571. -/
theorem smallScale_threshold_mem_strict_closure
    (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    {H δ η : ℝ} (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈
      (smallScalePositivePiece P hV hopen Q i δ η).region)
    (hscale : 0 < preparedScaleValue P Q i (Fin.append p (planeCoordinates z)))
    (heq : (P.coordinate (Fin.append p (planeCoordinates z))).2 =
      H * preparedScaleValue P Q i (Fin.append p (planeCoordinates z))) :
    z ∈ closure {w : Plane | Fin.append p (planeCoordinates w) ∈
      (smallScaleStrictInnerPiece P hV hopen Q i hne H δ η).region} := by
  let piece := smallScalePositivePiece P hV hopen Q i δ η
  let x := Fin.append p (planeCoordinates z)
  have hstate : 0 < (P.coordinate x).2 := hz.2.1
  have hcoordFn : piece.coordinate = P.coordinate := by
    dsimp only [piece, smallScalePositivePiece, restrictScalarPiece]
  let g : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  let L := fderiv ℝ g z
  have hbij : Function.Bijective L := by
    simpa only [g, hcoordFn] using piece.chart_regular p z hz
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hbij.injective) (LinearMap.range_eq_top.mpr hbij.surjective)
  have hanalytic : AnalyticOnNhd ℝ g
      {w | Fin.append p (planeCoordinates w) ∈ piece.region} := by
    simpa only [g, hcoordFn] using piece.coordinate_analytic p
  have hg : ContDiffAt ℝ ∞ g z := (hanalytic z hz).contDiffAt
  have hd : HasFDerivAt g (e : Plane →L[ℝ] Plane) z := by
    simpa only [e, ContinuousLinearEquiv.coe_ofBijective] using
      (hanalytic z hz).differentiableAt.hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let inv := hg.localInverse hd hn
  have hcont : ContinuousAt inv (g z) := (hg.to_localInverse hd hn).continuousAt
  have hpoint : inv (g z) = z := hg.localInverse_apply_image hd hn
  have hright : ∀ᶠ q in 𝓝 (g z), g (inv q) = q :=
    (hg.hasStrictFDerivAt' hd hn).eventually_right_inverse
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨εF, hεF, hballF⟩ := (Metric.isOpen_iff.mp (piece.region_fiber_open p)) z hz
  have htarget : 0 < min ε εF := lt_min hε hεF
  obtain ⟨εC, hεC, hnear⟩ := Metric.continuousAt_iff.mp hcont (min ε εF) htarget
  obtain ⟨εR, hεR, hballR⟩ := Metric.mem_nhds_iff.mp hright
  let radius := min (min εR εC) (P.coordinate x).2
  have hradius : 0 < radius := lt_min (lt_min hεR hεC) hstate
  let t := radius / 2
  have ht_pos : 0 < t := half_pos hradius
  have ht_radius : t < radius := half_lt_self hradius
  have htR : t < εR := ht_radius.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htC : t < εC := ht_radius.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  let q : Plane := ((g z).1, (g z).2 - t)
  have hdistq : dist q (g z) = t := by
    simp only [q, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
    have : ((g z).2 - t) - (g z).2 = -t := by ring
    rw [this, abs_neg, abs_of_pos ht_pos, max_eq_right ht_pos.le]
  have hqR : dist q (g z) < εR := by rw [hdistq]; exact htR
  have hqC : dist q (g z) < εC := by rw [hdistq]; exact htC
  have hgq : g (inv q) = q := hballR (Metric.mem_ball.mpr hqR)
  have hclose : dist (inv q) z < min ε εF := by simpa only [hpoint] using hnear hqC
  let w := inv q
  let y := Fin.append p (planeCoordinates w)
  have hy : Fin.append p (planeCoordinates w) ∈ piece.region :=
    hballF (Metric.mem_ball.mpr
      (lt_of_lt_of_le (by simpa only [w] using hclose) (min_le_right ε εF)))
  have hcoord : P.coordinate y = ((P.coordinate x).1, (P.coordinate x).2 - t) := by
    have hP : P.coordinate y = q := by simpa only [g, y, w] using hgq
    rw [hP]
  have hstateY : (P.coordinate y).2 = (P.coordinate x).2 - t := by
    rw [hcoord]
  have hclockY : (P.coordinate y).1 = (P.coordinate x).1 := by
    rw [hcoord]
  have hscaleEq : preparedScaleValue P Q i y = preparedScaleValue P Q i x := by
    simp only [preparedScaleValue]
    have hbase : (fun j : Fin a => y (Fin.castAdd 2 j)) =
        (fun j : Fin a => x (Fin.castAdd 2 j)) := by
      funext j
      simp only [y, x, Fin.append_left]
    rw [hbase, hclockY]
  have hscaleY : 0 < preparedScaleValue P Q i y := by rw [hscaleEq]; exact hscale
  have hbelow : (P.coordinate y).2 < H * preparedScaleValue P Q i y := by
    rw [hstateY, hscaleEq, heq]
    linarith [ht_pos]
  have hstrict : y ∈ (smallScaleStrictInnerPiece P hV hopen Q i hne H δ η).region :=
    smallScale_strict_of_below P hV hopen Q i hne hy hscaleY hbelow
  refine ⟨w, ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, y, w] using hstrict
  · rw [dist_comm]
    simpa only [w] using lt_of_lt_of_le hclose (min_le_left ε εF)

/-- The far outer chart and the strict inner chart of radius `H` cover
every small positive fiber. Equality `state = H * scale` lies in the
closure of the strict chart. Both charts keep the original coordinate.
Source: 09-subdivision.tex:467–493,540–571. -/
def smallScaleStrictInnerOuterSubdivision (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ)
    (hnonneg : ∀ x ∈ preparedClockRegion P V, 0 ≤ preparedScaleValue P Q i x) :
    ScalarPieceSubdivision (smallScalePositivePiece P hV hopen Q i δ η) where
  count := 2
  piece := ![smallScaleOuterPiece P hV hopen Q i (H := H) δ η,
    smallScaleStrictInnerPiece P hV hopen Q i hne H δ η]
  subset j x hx := by
    fin_cases j <;> exact hx.1
  dense p z hz := by
    by_cases hzero : preparedScaleValue P Q i (Fin.append p (planeCoordinates z)) = 0
    · exact mem_iUnion.mpr ⟨0, subset_closure ⟨hz,
        prepared_outer_of_zero_scale Q i hz.1 hz.2.1 hz.2.2.1 hzero⟩⟩
    · have hpos : 0 < preparedScaleValue P Q i (Fin.append p (planeCoordinates z)) :=
        lt_of_le_of_ne (hnonneg _ hz.1) (fun h => hzero h.symm)
      rcases lt_trichotomy (P.coordinate (Fin.append p (planeCoordinates z))).2
          (H * preparedScaleValue P Q i (Fin.append p (planeCoordinates z))) with
        hlt | heq | hgt
      · exact mem_iUnion.mpr ⟨1, subset_closure
          (smallScale_strict_of_below P hV hopen Q i hne hz hpos hlt)⟩
      · exact mem_iUnion.mpr ⟨1, smallScale_threshold_mem_strict_closure
          P hV hopen Q i hne p z hz hpos heq⟩
      · exact mem_iUnion.mpr ⟨0, subset_closure ⟨hz, ⟨hz.1, hz.2.1, hgt, hz.2.2.1⟩⟩⟩

theorem smallScaleStrictInnerOuterSubdivision_piece_outer (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ)
    (hnonneg : ∀ x ∈ preparedClockRegion P V, 0 ≤ preparedScaleValue P Q i x) :
    (smallScaleStrictInnerOuterSubdivision P hV hopen Q i hne H δ η hnonneg).piece
        (0 : Fin 2) =
      smallScaleOuterPiece P hV hopen Q i (H := H) δ η := rfl

theorem smallScaleStrictInnerOuterSubdivision_piece_inner (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ)
    (hnonneg : ∀ x ∈ preparedClockRegion P V, 0 ≤ preparedScaleValue P Q i x) :
    (smallScaleStrictInnerOuterSubdivision P hV hopen Q i hne H δ η hnonneg).piece
        (1 : Fin 2) =
      smallScaleStrictInnerPiece P hV hopen Q i hne H δ η := rfl

/-- The far outer chart and the doubled inner chart cover every small
positive point, including the far threshold. Both charts keep the
original coordinate and scalar. Source: 09-subdivision.tex:467–493,566–573. -/
def smallScaleInnerOuterSubdivision (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ) (hH : 0 < H)
    (hnonneg : ∀ x ∈ preparedClockRegion P V, 0 ≤ preparedScaleValue P Q i x) :
    ScalarPieceSubdivision (smallScalePositivePiece P hV hopen Q i δ η) where
  count := 2
  piece := ![smallScaleOuterPiece P hV hopen Q i (H := H) δ η,
    smallScaleInnerPiece P hV hopen Q i hne H δ η]
  subset j x hx := by
    fin_cases j <;> exact hx.1
  dense p z hz := by
    rcases smallScale_outer_or_inner P hV hopen Q i hne hH hnonneg hz with ho | hi
    · exact mem_iUnion.mpr ⟨0, subset_closure ⟨hz, ho⟩⟩
    · exact mem_iUnion.mpr ⟨1, subset_closure ⟨hz, hi⟩⟩

theorem smallScaleInnerOuterSubdivision_piece_outer (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ) (hH : 0 < H)
    (hnonneg : ∀ x ∈ preparedClockRegion P V, 0 ≤ preparedScaleValue P Q i x) :
    (smallScaleInnerOuterSubdivision P hV hopen Q i hne H δ η hH hnonneg).piece (0 : Fin 2) =
      smallScaleOuterPiece P hV hopen Q i (H := H) δ η := rfl

theorem smallScaleInnerOuterSubdivision_piece_inner (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    (H δ η : ℝ) (hH : 0 < H)
    (hnonneg : ∀ x ∈ preparedClockRegion P V, 0 ≤ preparedScaleValue P Q i x) :
    (smallScaleInnerOuterSubdivision P hV hopen Q i hne H δ η hH hnonneg).piece (1 : Fin 2) =
      smallScaleInnerPiece P hV hopen Q i hne H δ η := rfl

/-- A scale bound on the branch radius puts the far child strictly inside
the outer tube, and the state remains below any later cutoff.
Source: 09-subdivision.tex:487–495,540–571. -/
theorem smallScaleOuterPiece_radius_tube (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N) (radius : Space (a + 2) → ℝ)
    {H K α δ η δCut : ℝ} (hα : 0 < α) (hfac : K ≤ (α / 2) * H) (hη : η ≤ δCut)
    (hnonneg : ∀ x ∈ preparedClockRegion P V, 0 ≤ preparedScaleValue P Q i x)
    (hradius : ∀ x ∈ preparedClockRegion P V,
      radius x ≤ K * preparedScaleValue P Q i x)
    {x : Space (a + 2)}
    (hx : x ∈ (smallScaleOuterPiece P hV hopen Q i (H := H) δ η).region) :
    (P.coordinate x).2 < δCut ∧ radius x < (α / 2) * (P.coordinate x).2 := by
  have hclock : x ∈ preparedClockRegion P V := hx.2.1
  have hstate : 0 < (P.coordinate x).2 := hx.2.2.1
  have hfar : H * preparedScaleValue P Q i x < (P.coordinate x).2 := hx.2.2.2.1
  have hroom : (P.coordinate x).2 < η := hx.2.2.2.2
  have hscale : 0 ≤ preparedScaleValue P Q i x := hnonneg x hclock
  have hhalf : 0 < α / 2 := by positivity
  have hle : K * preparedScaleValue P Q i x ≤
      ((α / 2) * H) * preparedScaleValue P Q i x :=
    mul_le_mul_of_nonneg_right hfac hscale
  have hrewrite : ((α / 2) * H) * preparedScaleValue P Q i x =
      (α / 2) * (H * preparedScaleValue P Q i x) := by ring
  have hlt : (α / 2) * (H * preparedScaleValue P Q i x) <
      (α / 2) * (P.coordinate x).2 :=
    mul_lt_mul_of_pos_left hfar hhalf
  refine ⟨hroom.trans_le hη, (hradius x hclock).trans_lt ?_⟩
  exact hle.trans_lt (hrewrite.symm ▸ hlt)

#print axioms smallScalePositiveRegion_definable
#print axioms smallScalePositiveRegion_fiber_open
#print axioms smallScale_outer_or_inner
#print axioms smallScaleInnerOuterSubdivision
#print axioms smallScaleInnerOuterSubdivision_piece_outer
#print axioms smallScaleInnerOuterSubdivision_piece_inner
#print axioms smallScaleOuterPiece_radius_tube
#print axioms smallScaleStrictInnerPiece_subset_core
#print axioms smallScale_strict_of_below
#print axioms smallScale_threshold_mem_strict_closure
#print axioms smallScaleStrictInnerOuterSubdivision
#print axioms smallScaleStrictInnerOuterSubdivision_piece_outer
#print axioms smallScaleStrictInnerOuterSubdivision_piece_inner

end Hilbert16.ScalarSubdivision
