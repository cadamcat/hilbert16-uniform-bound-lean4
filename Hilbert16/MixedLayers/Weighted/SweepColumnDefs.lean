import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
/-! # Real columns of a flag chart

A real column over a free path is the path, its angular geometry and a real ordinary curve. It is controlled on an
open window after the common start when the curve is twice continuously differentiable there and in the box, the
chart backgrounds at it are the reference backgrounds of the path, its first two jets and the first jet of the
reference backgrounds are bounded, and the geometry has the constants of a controlled test. On such a window the flag
scales at the column input are the real reference scales, the ratio unit is positive real and the reference rates
have the bounds of the geometry. A slow real curve over a free path gives one.
Source: `08-mixed.tex:611–631,1285–1297`; `02-flags.tex:879–899`; `04-calculus.tex:101–127`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A real column over a free path: the path, its angular geometry and a real ordinary curve. -/
structure SweepColumn (F : FlagSignature m k) (n : ℕ) where
  path : FreePath F
  geometry : AngularGeometry path
  reference : ℝ → Space n

namespace SweepColumn

/-- The complex ordinary point of a real column. -/
def value (T : SweepColumn F n) (u : ℝ) : ComplexSpace n := complexify (T.reference u)

/-- The complex input of a real column: its ordinary point and the free scales of the path. -/
def input (T : SweepColumn F n) (u : ℝ) : ComplexSpace (n + k) :=
  Fin.append (T.value u) fun l => Complex.exp (T.path.freeLog (u : ℂ) l)

end SweepColumn

/-- A real column controlled on an open window after the common start: its ordinary point in the box with the chart
backgrounds equal to the reference backgrounds, twice differentiable with the first two jets of the ordinary point and
the first jet of the reference backgrounds bounded by `M`, and the geometric constants of a controlled test. -/
structure SweepColumnControlled (E : FlagChartExtension D) (box : Set (ComplexSpace n)) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) (O : Set ℝ) (T : SweepColumn F n) : Prop where
  window_open : IsOpen O
  after : ∀ u ∈ O, T.geometry.commonStart < u
  mem_box : ∀ u ∈ O, T.value u ∈ box
  background : ∀ u ∈ O, ∀ l, E.background (T.value u) l = (T.path.referenceBackground u l : ℂ)
  smooth : ∀ u ∈ O, ContDiffAt ℝ 2 T.reference u
  jets : ∀ u ∈ O, ∀ i, ‖deriv (fun v : ℝ => T.value v i) u‖ ≤ |M| ∧
    ‖deriv (deriv (fun v : ℝ => T.value v i)) u‖ ≤ |M|
  background_deriv : ∀ u ∈ O, ∀ l, |deriv (fun v => T.path.referenceBackground v l) u| ≤ M
  constant : T.geometry.constant ≤ M
  polylog : T.geometry.polylogPower ≤ pw
  error : ∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u

end Hilbert16.MixedLayers
