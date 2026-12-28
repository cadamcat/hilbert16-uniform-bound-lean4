import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotFactor
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.PrefixSupport
/-!
# The small-damping presentations

For each main charge the small-damping presentations share the small arguments of `FastSlotIndex g`
(dominant clock `P = L`) with the charge argument of `smallSlotExponent`. The value of a charge at a stage
and a bin is the retained residue sum with the moving cutoff of the bin before the ratio transition
(stage `false`; meromorphic in the ratio `C = L/W`), and the optimal Gevrey polynomial in `h = 1/C` of the
bin's degree after it (stage `true`), times the clock-power prefactors `L^l C^{s}` written in the small
arguments, plus the free term at charge zero. Rooms are polydiscs of the small arguments over the ordinary
chart; before the ratio transition they also keep the retained ratio in the retained sector, inside the slope
budget of the bin's cutoff and off the pole lattices.
Source: `08-mixed.tex:519–770,1138–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}

/-- The base presentation of a charge: the shared small arguments, with an empty room.
Source: `08-mixed.tex:529–538,691–705,1138–1183`. -/
def smallBasePres (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) : FlagPresentation E where
  count := Fintype.card (FastSlotIndex g)
  exponent t := smallSlotExponent g ν ((fastSlotEquiv g).symm t).1
  exponent_positive t := smallSlot_exponent_pos g hν _
  ordinaryDomain := Y.ordinaryDomain
  ordinaryDomain_open := isOpen_mixedChartData_ordinaryDomain Y
  ordinaryDomain_chart := fun _ hw => hw.1.1.1
  factor t := smallSlotFactor g Y ν ((fastSlotEquiv g).symm t).1
  factor_analytic t := smallSlotFactor_analytic g Y ν _
  room := ∅
  room_open := isOpen_empty
  value := fun _ => 0
  analytic := analyticOnNhd_const

/-- The main charges of the small-damping presentations: zero and the main charges of the trees at slope zero.
Source: `08-mixed.tex:529–538,691–705`. -/
def smallChargeSet (S : MixedSpec) : Set ℝ := insert 0 (mixedTreeChargeSet S 0)

/-- The strict-small correction `θ_c` of the clock `c` at the small arguments `z`. Source: `08-mixed.tex:105–111`. -/
def smallTheta (g : MixedUnbalancedGeometry A d) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : ℂ :=
  ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t

/-- The inverse ratio `h = 1/C` of the retained formula, written without its regularity condition:
`Z_k⁻¹ (1 + θ_R) / (unit (1 + θ_P))`. Source: `08-mixed.tex:120–126,755–768,1166–1175`. -/
def smallInverseRatio (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  y.1 (fastPoleRatio g E).inverseSlot * (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t) /
    ((fastPoleRatio g E).unit y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t))

/-- The charge argument, or one at charge zero. Source: `08-mixed.tex:529–538,691–705`. -/
def smallChargeFactor (g : MixedUnbalancedGeometry A d) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : ℂ := by
  classical
  exact if ν = 0 then 1 else fastSlotAt g z .charge trivial

/-- The clock-power prefactor of the clock power `l` relative to the charge argument:
`L^{l+s} R^{-s}` divided by `Z_lead^{P}`, i.e. `(A_P (1 + θ_P))^{l+s} (Z_lead⁻¹)^{P-l-s} ((A_R (1 + θ_R))⁻¹ Z_{R,lead}⁻¹)^{s}`
with `s` the inverse shift and `P` the leading power. Source: `08-mixed.tex:105–111,529–538,691–705`. -/
def smallClockPrefactor (g : MixedUnbalancedGeometry A d) (ν : ℝ) (l : ℕ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : ℂ :=
  ((g.leadingCoeff d : ℂ) * (1 + smallTheta g d z)) ^ (l + mixedSmallInverseShift S ν) *
    fastSlotAt g z (.leadInverse d) trivial ^ (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) *
    (((g.leadingCoeff (otherMixedClock d) : ℂ) * (1 + smallTheta g (otherMixedClock d) z))⁻¹ *
      fastSlotAt g z (.leadInverse (otherMixedClock d)) trivial) ^ mixedSmallInverseShift S ν

/-- The retained residue sum of a clock power with the slow-exponential index cut at `M` (the moving cutoff
`B ≤ (M - σ)/q` of a bin), at `(h, D, coefficient point)`. Source: `08-mixed.tex:525–553,691–705`. -/
def smallRetainedSum (S : MixedSpec) (ν : ℝ) (l M : ℕ) (w : ℂ × (ℂ × MixedCoefficientPoint S)) : ℂ := by
  classical
  exact ∑' i : MixedSmallActualIndex S, if i.1 ≤ M then mixedSmallActualTerm S ν l i w else 0

/-- The free term at charge zero: the state input, times `e^{-W} = D^q` when damped.
Source: `08-mixed.tex:65–95,691–705`. -/
def smallFreeTerm (S : MixedSpec) (ν : ℝ) (Dv : ℂ) (pt : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if ν = 0 then (if S.damped then Dv ^ mixedRateDenominator S else 1) * pt.2.2.1 else 0

/-- The presentation value of a charge at a stage and a bin at a free coefficient point `pt`: off the
charge set zero; otherwise the free term plus the charge argument times the clock-power prefactors times
the retained cutoff sum (stage `false`, cutoff `fastCutoff ε p`) or the optimal polynomial of degree
`fastGevreyDegree ε' p` (stage `true`) at `h = smallInverseRatio` and `D` the shift argument. At
`pt = fastCoefficientPoint Y y.2` this is the value of the empty word.
Source: `08-mixed.tex:525–553,677–770,1138–1183`. -/
def smallBaseValueAt (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (ε ε' ν : ℝ)
    (stage : Bool) (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if ν ∈ smallChargeSet S then
    smallFreeTerm S ν (fastSlotAt g y.1 .shift trivial) pt +
      smallChargeFactor g ν y.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l y.1 *
          (if stage then
            mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p)
              (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt))
          else
            smallRetainedSum S ν l (fastCutoff ε p)
              (smallInverseRatio g E y, (fastSlotAt g y.1 .shift trivial, pt)))
  else 0

/-- The small arguments after shifting the ordinary parts of the two clocks by `v`: the charge argument
gains `e^{-ν' v_P + σ ω v_R}`; all other arguments move as in `fastSlotShift` with `ω = 1/q`.
Source: `08-mixed.tex:105–127,691–705,1130–1135`. -/
def smallSlotShift (g : MixedUnbalancedGeometry A d) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : Fin (Fintype.card (FastSlotIndex g)) → ℂ :=
  fun t => match ((fastSlotEquiv g).symm t).1 with
    | .charge => z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
        ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))
    | _ => fastSlotShift g (smallOmega S : ℝ) ν v z t

/-- The presentation value at the point with the two clocks and the coefficient point shifted by `v`.
Source: `08-mixed.tex:1130–1135`. -/
def smallValueShift (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ :=
  smallBaseValueAt g E ε ε' ν stage p (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint Y y.2 + v.2)

/-- The presentation value of a charge at a stage and a bin along an ambient word: the jet along the word,
in the layout directions of the clocks and the coefficient point, of the shifted value at zero shift.
Source: `08-mixed.tex:1130–1135,1138–1183`. -/
def smallValue (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (word : List (Fin a)) (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  mixedOutputJet C (smallValueShift g Y ε ε' ν stage p y) word 0

/-- The size of the scalar detuning carried by a band point: the small-damping values substitute no detuning.
Source: `08-mixed.tex:579–613`. -/
def smallDetuning {n k : ℕ} (_ν : ℝ) (_hν : 0 ≤ _ν) (_j : ℕ) (_x : ComplexSpace (n + k)) : ℝ := 0

/-- The inverse-ratio radius of the retained sector at a charge: the retained radius, shrunk with the slope shift so
that every retained negative slope `B ≥ -σ/q` keeps `|B h| ≤ 1/8`. Source: `08-mixed.tex:529–553,579–610`. -/
def smallPoleInverseRadius (S : MixedSpec) (ν : ℝ) : ℝ :=
  mixedRetainedRadius S / (8 * (1 + (mixedSmallSlopeShift S ν : ℝ)))

/-- The pole lattices of a charge: the reciprocal lattices `ℤ/d`, `d` up to the retained lattice bound, of the
unequal-main-charge denominators. Source: `08-mixed.tex:546–553,579–631,1285–1286`. -/
def smallPoleLattices (S : MixedSpec) (ν : ℝ) : PositivePoleLattices where
  count := mixedRetainedLatticeBound S ν
  multiple i := (i.val : ℝ) + 1
  multiple_positive i := by positivity
  period _ := 1
  period_positive _ := one_pos
  offset _ := 0

/-- The ordinary coefficient room of the small-damping presentations: the coefficient box at twice the
room factor of the tree package, so that it lies inside the room of the analytic records with a margin.
Source: `08-mixed.tex:306–325,737–753`. -/
def smallCoefficientRoom (G : MixedTreeCoefficients S) : Set (MixedCoefficientPoint S) :=
  mixedSmallCoefficientRoom G (128 * mixedContourBase (mixedRoomData S))

/-- The room of the presentations of a charge at a stage and a bin, with slot radius `r` and charge-cutoff
fraction `ε`: the ordinary chart, the coefficient room, the slot polydisc, the two correction factors and
the ratio unit away from zero; before the ratio transition also the retained ratio in the retained sector
(strictly), inside the slope budget `4 M_p ‖h‖ < q` of the bin's cutoff `M_p`, and off the pole lattices.
Source: `08-mixed.tex:120–126,529–570,646–651,664–675,1138–1183`. -/
def smallPresRoom (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ε r ν : ℝ) (stage : Bool) (p : ℤ) :
    Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧ fastCoefficientPoint Y y.2 ∈ smallCoefficientRoom G ∧
    (∀ t, ‖y.1 t‖ < r) ∧
    g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 ∧
    1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0 ∧
    (stage = false → y.1 (fastPoleRatio g E).inverseSlot ≠ 0 ∧
      ‖smallInverseRatio g E y‖ < mixedRetainedRadius S ∧
      -‖smallInverseRatio g E y‖ / 2 < (smallInverseRatio g E y).re ∧
      4 * ((fastCutoff ε p : ℝ) + mixedSmallSlopeShift S ν) * ‖smallInverseRatio g E y‖ < (mixedRateDenominator S : ℝ) ∧
      (smallPoleLattices S ν).Admissible ((fastPoleRatio g E).value y)) ∧
    2048 * ε < ‖g.ratioUnit E y.2‖}

/-- The wide room: doubled slot radius and the coefficient room of the analytic records; the stage-`false`
conditions on the retained ratio are those of the room. Source: `08-mixed.tex:646–651,664–675,1138–1183`. -/
def smallPresWideRoom (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (ε r ν : ℝ) (stage : Bool) (p : ℤ) :
    Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    fastCoefficientPoint Y y.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
    (∀ t, ‖y.1 t‖ < 2 * r) ∧
    g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 ∧
    1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0 ∧
    (stage = false → y.1 (fastPoleRatio g E).inverseSlot ≠ 0 ∧
      ‖smallInverseRatio g E y‖ < mixedRetainedRadius S ∧
      -‖smallInverseRatio g E y‖ / 2 < (smallInverseRatio g E y).re ∧
      4 * ((fastCutoff ε p : ℝ) + mixedSmallSlopeShift S ν) * ‖smallInverseRatio g E y‖ < (mixedRateDenominator S : ℝ) ∧
      (smallPoleLattices S ν).Admissible ((fastPoleRatio g E).value y)) ∧
    2048 * ε < ‖g.ratioUnit E y.2‖}

/-- The wide room with a free coefficient point: the conditions of `smallPresWideRoom` with the coefficient
point of the ordinary point replaced by `q.2`. The shifted values of the word jets are evaluated here.
Source: `08-mixed.tex:664–675,1130–1135,1138–1183`. -/
def smallJointWideRoom (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (ε r ν : ℝ) (stage : Bool) (p : ℤ) :
    Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :=
  {q | q.1.2 ∈ Y.ordinaryDomain ∧ q.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
    (∀ t, ‖q.1.1 t‖ < 2 * r) ∧
    g.ratioUnit E q.1.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t q.1.2 * q.1.1 t) ≠ 0 ∧
    1 + ∑ t, (fastPoleRatio g E).denominator t q.1.2 * q.1.1 t ≠ 0 ∧
    (stage = false → q.1.1 (fastPoleRatio g E).inverseSlot ≠ 0 ∧
      ‖smallInverseRatio g E q.1‖ < mixedRetainedRadius S ∧
      -‖smallInverseRatio g E q.1‖ / 2 < (smallInverseRatio g E q.1).re ∧
      4 * ((fastCutoff ε p : ℝ) + mixedSmallSlopeShift S ν) * ‖smallInverseRatio g E q.1‖ < (mixedRateDenominator S : ℝ) ∧
      (smallPoleLattices S ν).Admissible ((fastPoleRatio g E).value q.1)) ∧
    2048 * ε < ‖g.ratioUnit E q.1.2‖}

end Hilbert16.MixedLayers
