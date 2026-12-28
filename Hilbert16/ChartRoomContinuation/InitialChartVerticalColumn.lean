import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialChartVerticalCoordinates
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialMixedChartDomain
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # The real references and background on a selected vertical slice -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

/-- On each admitted slice, the chart gives the real reference logarithm
and first vertical jet at height zero. The same slice carries the smooth
chart background and the triangular dependency equation.
Source: `02-flags.tex:338–364,366–407`. -/
theorem initialSelectedChart_vertical_column
    {m n k N : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (P : FreePath F) (ordinary : OrdinaryTest n b N)
    (entire : P.domain = Set.univ) (strip : ordinary.domain = interpolationStrip 1)
    (range : MapsTo ordinary.value ordinary.domain E.domain) {start u : ℝ} (pastStart : start < u)
    (pastPath : P.start < u) (rate : ∀ j v, start < v → 8 ≤ P.rate j v)
    (reference : ∀ v, P.start < v → ∀ j,
      (P.referenceBackground v j : ℂ) = E.background (ordinary.value v) j) (i : Fin m) :
    let D := chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
    let U := initialVerticalSegment P i u
    let β := fun (j : Fin m) (w : ℝ) => D.background ((u : ℂ) + Complex.I * w) j
    let L := fun j => initialVerticalLog D j u
    (0 : ℝ) ∈ U ∧
    (∀ w ∈ U, (u : ℂ) + Complex.I * w ∈ D.domain ∩ P.domain ∧ w ∈ Ioo (-(1 / 2)) (1 / 2)) ∧
    (∀ j, L j 0 = (P.referenceLog j u : ℂ) ∧ deriv (L j) 0 = Complex.I * (P.rate j u : ℂ)) ∧
    (∀ j, VSm (L j) U) ∧
    (∀ j, VSm (β j) U) ∧
    (∀ j, j ∉ Set.range F.freeNode →
      EqOn (L j) (fun w => ∑ l, (F.coefficient j l : ℂ) * Complex.exp (L l w) + β j w) U) := by
  let D := chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
  let U := initialVerticalSegment P i u
  let point := fun w : ℝ => (u : ℂ) + Complex.I * w
  have large := rate i u pastStart
  have positive : 0 < P.rate i u := by linarith only [large]
  have zero : (0 : ℝ) ∈ U := by
    change (0 : ℝ) ∈ Ioo (-(4 / P.rate i u)) (4 / P.rate i u)
    exact ⟨neg_lt_zero.mpr (by positivity), by positivity⟩
  have admitted := initialSelectedChart_angularRange_inside E P ordinary entire strip range rate
  have includes : angularRange P i 4 start ⊆ D.domain := fun z hz => (admitted i z hz).1
  have pointInside (w : ℝ) (hw : w ∈ U) : point w ∈ D.domain :=
    includes (initialVerticalSegment_mem_angularRange pastStart hw)
  have atZero : (u : ℂ) ∈ D.domain := by simpa [point] using pointInside 0 zero
  refine ⟨zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hz := admitted i (point w) (initialVerticalSegment_mem_angularRange pastStart hw)
    exact ⟨⟨hz.1, entire.symm ▸ Set.mem_univ _⟩, abs_lt.mp (by simpa [point] using hz.2)⟩
  · exact initialChartDetermination_vertical_at_real E P ordinary.domain_open ordinary.holomorphic
      u pastPath reference atZero
  · exact fun j => initialVerticalLog_smooth D i j pastStart includes
  · intro j r
    have line : ContDiff ℝ r point :=
      contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have bg : ContDiffOn ℝ r (fun z => D.background z j) D.domain :=
      (contDiffOn_pi.mp D.background_smooth j).of_le (by exact_mod_cast le_top)
    exact bg.comp line.contDiffOn pointInside
  · intro j dependent w hw
    exact D.dependency_identity (point w) (pointInside w hw) j dependent

#print axioms initialSelectedChart_vertical_column

end Hilbert16.FramePolynomial.ChartRoomAssembly
