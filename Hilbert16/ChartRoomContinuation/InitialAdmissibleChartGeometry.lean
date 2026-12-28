import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialChartBandGeometry
import Hilbert16.ChartRoomContinuation.InitialPastHalfOriginalSide
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # The selected chart band at its original side parameters -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PackageProofs.RetainedContours

/-- An admitted chart band comes with its actual path, contour setup and
the boundary comparisons at the matched column.
Source: `02-flags.tex:581–634` and `04-calculus.tex:695–745,795–812`. -/
structure InitialAdmissibleChartGeometry
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest (m + 1) n k b}
    (T : PacketTest F n b R) (z : ℂ) {J : ℕ} (ordinary : OrdinaryTest n b J) (cap : ℝ) where
  path : FreePath F
  geometry : AngularGeometry path
  order : ℕ
  start : ℝ
  estimates : PathEstimates path (fun _ _ =>
    chartDetermination E path ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    order 4 start
  setup : Setup estimates
  determination : ∀ sign j, geometry.determination sign j =
    chartDetermination E path ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
  weight : setup.w = T.geometry.sideWeight
  power : setup.K = T.geometry.sidePower
  setupLate : setup.S0 < z.re
  geometryLate : geometry.commonStart < z.re
  angle : ∀ j, T.geometry.epsilon j = geometry.epsilon j
  freeLog : path.freeLog = T.path.freeLog
  matched : ∀ j, T.path.referenceLog j z.re = path.referenceLog j z.re ∧ T.path.rate j z.re = path.rate j z.re
  error : geometry.error.value z.re ≤ 1 / 2
  collar : ∀ sign j, (geometry.room sign j).collarWidth z.re = geometry.epsilon j / (4 * (path.rate j z.re) ^ 2)
  root : ∀ sign, (geometry.room sign 0).lower z.re = -(1 / path.rate 0 z.re)
  capBound : geometry.constant ≤ cap
  compatible : geometry.constant ≤ T.geometry.constant
  side : ∀ sign j, setup.side sign j z.re ≤ (geometry.room sign j).side z.re
  aligned : ∀ sign j, PastHalfOriginalSide T z sign j →
    let v := atHeight sign z.re ((T.geometry.room sign j).side z.re)
    ordinary.value v = T.ordinary.value v →
    (T.geometry.room sign j).side z.re ≤ (geometry.room sign j).side z.re
  geometryWeight : geometry.sideWeight = T.geometry.sideWeight
  buffer_admissible : geometry.sidePower + 2 ≤ (geometry.bufferPower : ℝ)
  buffer_old : geometry.bufferPower ≤ T.geometry.bufferPower
  buffer_six : geometry.bufferPower ≤ 6
  rootLower : ∀ sign u, (geometry.room sign 0).start < u →
    (geometry.room sign 0).lower u = -(1 / path.rate 0 u)
  roomHeight : ∀ sign j z, z ∈ (geometry.room sign j).domain → |z.im| ≤ 2 / path.rate j z.re
  upperShape : ∀ sign j u, (geometry.room sign j).start < u →
    (geometry.room sign j).sideWidth u =
      2 / (geometry.constant * path.rate j u * (1 + path.referenceLog j u) ^ geometry.bufferPower) ∧
    (geometry.room sign j).upper u = (geometry.room sign j).side u + 2 * (geometry.room sign j).sideWidth u

end Hilbert16.FramePolynomial.ChartRoomAssembly
