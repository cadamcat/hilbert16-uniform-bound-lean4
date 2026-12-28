import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Lattice poles and retained rational clock ratios -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint
open scoped BigOperators

/-- A finite list of real pole lattices in fixed positive multiples of one ratio.
Source: `08-mixed.tex:536–570,579–585,1285–1286`. -/
structure PositivePoleLattices where
  /-- Source: `08-mixed.tex:546–551,1285–1286`. -/
  count : ℕ
  /-- Source: `08-mixed.tex:546–551,579–585`. -/
  multiple : Fin count → ℝ
  /-- Source: `08-mixed.tex:546–551,579–585`. -/
  multiple_positive : ∀ i, 0 < multiple i
  /-- Source: `08-mixed.tex:546–551,1514–1515`. -/
  period : Fin count → ℝ
  /-- Source: `08-mixed.tex:546–551,1514–1515`. -/
  period_positive : ∀ i, 0 < period i
  /-- Source: `08-mixed.tex:546–551,1514–1515`. -/
  offset : Fin count → ℝ

/-- Absolute complex separation from all poles in a fixed finite lattice list.
Source: `08-mixed.tex:595–596,631–634`. -/
def PositivePoleLattices.Separated (L : PositivePoleLattices) (z : ℂ) (delta : ℝ) : Prop :=
  ∀ i (q : ℤ), delta ≤ ‖(L.multiple i : ℂ) * z - ((L.offset i + L.period i * q : ℝ) : ℂ)‖

/-- Pole admissibility retains a positive, possibly point-dependent separation.
Source: `08-mixed.tex:553–570,664–675`. -/
def PositivePoleLattices.Admissible (L : PositivePoleLattices) (z : ℂ) : Prop :=
  ∃ delta : ℝ, 0 < delta ∧ L.Separated z delta

/-- The ratio is a bounded ordinary unit times the quotient of two retained strict-small
clock corrections, divided by the inverse-ratio argument.
Source: `08-mixed.tex:120–126,1170–1175`. -/
structure RationalPoleRatio (d n : ℕ) where
  /-- The argument carrying the inverse primary ratio scale.
  Source: `08-mixed.tex:1170–1175`. -/
  inverseSlot : Fin d
  /-- The fixed ordinary unit. Source: `08-mixed.tex:120–126,1170–1175`. -/
  unit : ComplexSpace n → ℂ
  /-- The numerator strict-small clock correction.
  Source: `08-mixed.tex:105–111,120–126`. -/
  numerator : Fin d → ComplexSpace n → ℂ
  /-- The denominator strict-small clock correction.
  Source: `08-mixed.tex:105–111,120–126`. -/
  denominator : Fin d → ComplexSpace n → ℂ

/-- The inverse ratio is small and lies in the closed sector `Re z⁻¹ ≥ -‖z⁻¹‖/4`, a fixed angle
inside the open sector `Re ≥ -‖·‖/2` where the ratio charts are analytic, so large main costs retain
their denominator margin and small balls about such points stay in the chart domains.
Source: `08-mixed.tex:544–548,579–610`. -/
def poleRatioSector (radius : ℝ) (z : ℂ) : Prop :=
  z ≠ 0 ∧ ‖z⁻¹‖ ≤ radius ∧ -‖z⁻¹‖ / 4 ≤ (z⁻¹).re

/-- The inverse ratio is transverse to the real axis: its imaginary part exceeds three quarters of its norm. This
leaves room inside the cone `‖h‖/2 < |Im h|` of the small actual sums: a move of `h` by at most `‖h‖/8` keeps it
in that cone. At the fringe of the bin node the lifted argument of the ratio tends to `±π/2`, so the ratio is
transverse there. Source: `08-mixed.tex:128–140,728–733`. -/
def poleRatioTransverse (z : ℂ) : Prop :=
  3 * ‖z⁻¹‖ / 4 < |(z⁻¹).im|

/-- The retained rational formula at an independent argument point.
Source: `08-mixed.tex:120–126,1170–1175`. -/
def RationalPoleRatio.value {d n : ℕ} (Q : RationalPoleRatio d n)
    (y : (Fin d → ℂ) × ComplexSpace n) : ℂ :=
  Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
    (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t))

/-- The two denominator factors in the retained ratio do not vanish.
Source: `08-mixed.tex:120–126,1170–1175`. -/
def RationalPoleRatio.Regular {d n : ℕ} (Q : RationalPoleRatio d n)
    (y : (Fin d → ℂ) × ComplexSpace n) : Prop :=
  y.1 Q.inverseSlot ≠ 0 ∧ 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0

/-- The product domain on which the retained ratio is an ordinary analytic quotient.
Source: `08-mixed.tex:664–675,1170–1175`. -/
def RationalPoleRatio.regularDomain {d n : ℕ} (Q : RationalPoleRatio d n)
    (U : Set (ComplexSpace n)) : Set ((Fin d → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ U ∧ Q.Regular y}

/-- A fixed pole-preserving factor in an independent-input Cauchy radius.
Source: `08-mixed.tex:646–650,664–675,1299–1303`. -/
def poleCauchyRadius (m N : ℕ) (C eps c W s delta : ℝ) : ℝ :=
  eps * delta ^ N * Real.exp (-(c * s)) / (C * W) ^ (m + 1 + N)

end Hilbert16.MixedLayers
