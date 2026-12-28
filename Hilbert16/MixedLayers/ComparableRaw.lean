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
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The raw functions of a comparable mixed passage

Up to the leading band of the first clock the raw functions are the jets of the
continued passage; after it the first-index extraction of the presentation of
the label's charge `ν = α_i / A_L`; terminal labels carry ordinary coefficients and
absent labels vanish. Every raw function is holomorphic: at proportional
comparable slopes no truncation weight enters.

Source: `08-mixed.tex:438–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- Room data for every main charge: the number of clock-weighted exponentials, the
inverse-clock radius, a detuning bound, openness of the rooms and holomorphy of the
charge values of a complex recipe there, on the wide rooms holomorphy and a bound
for clock-weighted exponentials of modulus at most one, and enough clock-weighted
exponentials for every cluster of the charge (`|J| - 1 ≤ 2ν / a`). -/
structure MixedChargeRooms (G : MixedTreeCoefficients S) {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (R : MixedComplexRecipe S) (c₀ : ℝ) where
  size : ℝ → ℕ
  radius : ℝ → ℝ
  detuningBound : ℝ
  room_open : ∀ ν, IsOpen (mixedRoom G Y c₀ (size ν) (radius ν) detuningBound)
  analytic : ∀ ν, 0 ≤ ν →
    AnalyticOnNhd ℂ (mixedRecipeChargeValue Y R c₀ ν (size ν)) (mixedRoom G Y c₀ (size ν) (radius ν) detuningBound)
  radius_pos : ∀ ν, 0 < radius ν
  detuningBound_pos : 0 < detuningBound
  wide_open : ∀ ν, IsOpen (mixedWideRoom G Y c₀ (size ν) (radius ν) detuningBound)
  wide_analytic : ∀ ν, 0 ≤ ν →
    AnalyticOnNhd ℂ (mixedRecipeChargeValue Y R c₀ ν (size ν)) (mixedWideRoom G Y c₀ (size ν) (radius ν) detuningBound)
  wide_bounded : ∀ ν, 0 ≤ ν → ∃ M : ℝ, ∀ y ∈ mixedWideRoom G Y c₀ (size ν) (radius ν) detuningBound,
    (∀ t : Fin (size ν + m + 2), t.val ≤ size ν → ‖y.1 t‖ ≤ 1) → ‖mixedRecipeChargeValue Y R c₀ ν (size ν) y‖ ≤ M
  size_bound : ∀ ν, ⌈2 * ν / S.fastLower⌉₊ ≤ size ν

namespace MixedChargeRooms

variable {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D} {Y : MixedChartData A E}
  {R : MixedComplexRecipe S} {c₀ : ℝ}

variable (G) in
theorem mixedRoom_restrict (Y : MixedChartData A E) (ρ : ℝ) (hρ : 0 < ρ) (c₀ : ℝ) (P : ℕ) (r Hb : ℝ) :
    mixedRoom G (Y.restrict ρ hρ) c₀ P r Hb = mixedRoom G Y c₀ P r Hb ∩ {y | y.2 ∈ Metric.ball (complexify b) ρ} := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨((Y.mem_restrict_ordinaryDomain ρ hρ).1 h1).1, h2, h3, h4, h5⟩, ((Y.mem_restrict_ordinaryDomain ρ hρ).1 h1).2⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hb⟩
    exact ⟨(Y.mem_restrict_ordinaryDomain ρ hρ).2 ⟨h1, hb⟩, h2, h3, h4, h5⟩

variable (G) in
theorem mixedWideRoom_restrict (Y : MixedChartData A E) (ρ : ℝ) (hρ : 0 < ρ) (c₀ : ℝ) (P : ℕ) (r Hb : ℝ) :
    mixedWideRoom G (Y.restrict ρ hρ) c₀ P r Hb =
      mixedWideRoom G Y c₀ P r Hb ∩ {y | y.2 ∈ Metric.ball (complexify b) ρ} := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨((Y.mem_restrict_ordinaryDomain ρ hρ).1 h1).1, h2, h3, h4, h5⟩, ((Y.mem_restrict_ordinaryDomain ρ hρ).1 h1).2⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hb⟩
    exact ⟨(Y.mem_restrict_ordinaryDomain ρ hρ).2 ⟨h1, hb⟩, h2, h3, h4, h5⟩

/-- The room data of restricted chart data: the same sizes and radii. -/
def restrict (M : MixedChargeRooms G Y R c₀) (ρ : ℝ) (hρ : 0 < ρ) : MixedChargeRooms G (Y.restrict ρ hρ) R c₀ where
  size := M.size
  radius := M.radius
  detuningBound := M.detuningBound
  room_open ν := by
    rw [mixedRoom_restrict G Y ρ hρ]
    exact (M.room_open ν).inter (Metric.isOpen_ball.preimage continuous_snd)
  analytic ν hν := by
    rw [mixedRoom_restrict G Y ρ hρ]
    exact (M.analytic ν hν).mono inter_subset_left
  radius_pos := M.radius_pos
  detuningBound_pos := M.detuningBound_pos
  wide_open ν := by
    rw [mixedWideRoom_restrict G Y ρ hρ]
    exact (M.wide_open ν).inter (Metric.isOpen_ball.preimage continuous_snd)
  wide_analytic ν hν := by
    rw [mixedWideRoom_restrict G Y ρ hρ]
    exact (M.wide_analytic ν hν).mono inter_subset_left
  wide_bounded ν hν := by
    obtain ⟨K₁, hK₁⟩ := M.wide_bounded ν hν
    refine ⟨K₁, fun y hy hq => hK₁ y ?_ hq⟩
    rw [mixedWideRoom_restrict G Y ρ hρ] at hy
    exact hy.1
  size_bound := M.size_bound

/-- The presentation of a nonnegative charge. -/
def presentation (M : MixedChargeRooms G Y R c₀) (ν : ℝ) (hν : 0 ≤ ν) : FlagPresentation E :=
  mixedChargePresentation G Y R c₀ ν hν (M.size ν) (M.radius ν) M.detuningBound (M.room_open ν) (M.analytic ν hν)

/-- The presentation of a nonnegative charge on its wide room: the same arguments,
factors and value. -/
def widePresentation (M : MixedChargeRooms G Y R c₀) (ν : ℝ) (hν : 0 ≤ ν) : FlagPresentation E :=
  { M.presentation ν hν with
    room := mixedWideRoom G Y c₀ (M.size ν) (M.radius ν) M.detuningBound
    room_open := M.wide_open ν
    analytic := M.wide_analytic ν hν }

/-- The charge-`ν` part at a complex independent input: the charge value at the actual
arguments (zero for a negative charge). -/
def chargePart (M : MixedChargeRooms G Y R c₀) (ν : ℝ) (x : ComplexSpace (n + k)) : ℂ :=
  if hν : 0 ≤ ν then (M.presentation ν hν).value ((M.presentation ν hν).pointAt 0 x) else 0

end MixedChargeRooms

/-- The charge of a prefix after the leading node: its entry at the leading node of the
first clock divided by the leading coefficient. -/
def mixedLeadCharge (A : PrimitiveFlagMap (.mixed S C) D) {j : ℕ} (α : Space j) : ℝ :=
  if h : (mixedLeadNode A).val < j then α ⟨(mixedLeadNode A).val, h⟩ / mixedLeadCoeff A else 0

/-- The central function: the jets of the continued passage at the complex passage point. -/
def mixedCentral {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (word : List (Fin a)) :
    LiftedFunction (FlagLift F) (n + k) :=
  ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) (mixedCentralDomain P Y)
    (fun x => mixedComplexJet P C word (Y.point x)) (isOpen_mixedCentralDomain P Y)
    (analyticOnNhd_mixedCentral P Y word)

/-- The prefix raw function of a label that is neither the root, absent nor terminal:
the central function up to the leading node, the extraction of its charge's
presentation after it (zero for a negative charge). -/
def mixedPrefixRaw {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (word : List (Fin a))
    {R : MixedComplexRecipe S} (M : MixedChargeRooms G Y R c₀) (_sign : Bool) (α : PacketLabel m) :
    LiftedFunction (FlagLift F) (n + k) :=
  if α.1.val ≤ (mixedLeadNode A).val then mixedCentral P Y word
  else if hν : 0 ≤ mixedLeadCharge A α.2 then
    ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
      ((M.presentation _ hν).extractDomain α.1.val)
      ((M.presentation _ hν).extract α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2)
      ((M.presentation _ hν).isOpen_extractDomain α.1.val)
      ((M.presentation _ hν).analyticOnNhd_extract α.1.val _ α.2)
  else zeroLifted (FlagLift F) (n + k)

/-- The raw function of a label: central at the root, zero at absent labels, the
ordinary coefficient at terminal labels and the prefix raw function otherwise. -/
def mixedRaw (central : LiftedFunction (FlagLift F) (n + k)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (α : PacketLabel m) : LiftedFunction (FlagLift F) (n + k) := by
  classical
  exact if α.1 = 0 then central
    else if labelAbsent T sign α then zeroLifted (FlagLift F) (n + k)
    else if h : α.1 = Fin.last m then
      ordinaryCoefficientLift
        (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m (leafExponent α h))))
        (FlagLift F)
    else prefixRaw sign α

/-- The charges of the comparable recipe at the limiting ratio `c₀`: the main charges of
all ordered trees, zero, and `c₀` (the free term `e^{-W}` of the damped passage). -/
def mixedMainChargeSet (S : MixedSpec) (c₀ : ℝ) : Set ℝ :=
  {ν | ν ∈ mixedTreeChargeSet S c₀ ∨ ν = 0 ∨ ν = c₀}

/-- The exponents of products of the small arguments of all nonnegative-charge
presentations. -/
def mixedExponentMonoid {G : MixedTreeCoefficients S} {c₀ : ℝ} (A : PrimitiveFlagMap (.mixed S C) D)
    {Y : MixedChartData A E} {R : MixedComplexRecipe S} (M : MixedChargeRooms G Y R c₀) :
    Set (Retest.FlagExponent m) :=
  (AddSubmonoid.closure {e | ∃ ν ∈ mixedMainChargeSet S c₀, 0 ≤ ν ∧
    ∃ t, e = exponentOfCoordinates m (mixedExponent A ν (M.size ν) t)} : Set (Retest.FlagExponent m))

/-- The free inputs at which every real point of the chart ball has its passage
point in the central domain (an open set). -/
def mixedFreeDomain {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) : Set (Space k) :=
  interior {s | s ∈ D.freeDomain ∧ ∀ t ∈ Metric.ball b E.radius,
    complexify (Fin.append t s) ∈ mixedCentralDomain P Y}

end Hilbert16.MixedLayers
