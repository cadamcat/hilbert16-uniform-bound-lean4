import Hilbert16.Blueprint.FlagCalculus.BandCompatibilityWitness
import Hilbert16.ChartRoomContinuation.InitialBandComparisonThreshold
import Hilbert16.ChartRoomContinuation.InitialChartTrials
import Hilbert16.ChartRoomContinuation.InitialShiftedSixthPowerGeometry
import Hilbert16.ChartRoomContinuation.InitialChartBandComparison
import Hilbert16.ChartRoomContinuation.InitialOldAboveSideDeficit
import Hilbert16.ChartRoomContinuation.InitialMatchedSideRadius
import Hilbert16.ChartRoomContinuation.InitialRealGeometryBounds
/-! # Corrected chart-band geometry at a selected column -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours

theorem geometryConstant_ge_four
    {m k : ℕ} {F : FlagSignature (m + 1) k} {P : FreePath F}
    (G : AngularGeometry P) {u : ℝ} (late : G.commonStart < u) : 4 ≤ G.constant := by
  let j : Fin (m + 1) := 0
  have roomLate := (G.common_start true j).trans_lt late
  have rate := G.rates_positive true j u roomLate
  have collar := (G.collar_width_lower true j u roomLate).trans
    (G.collar_width_quarter true j u roomLate)
  by_contra! less
  have denominator := mul_lt_mul_of_pos_right less (pow_pos rate 2)
  exact (not_lt_of_ge collar)
    (div_lt_div_of_pos_left (G.epsilon_positive j)
      (mul_pos G.constant_positive (pow_pos rate 2)) denominator)

end Hilbert16.FramePolynomial.ChartRoomAssembly
