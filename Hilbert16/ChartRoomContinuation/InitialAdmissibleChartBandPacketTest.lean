import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialChartBandGeometry
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartDomainOpen
/-! # The packet test attached to a corrected chart band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

/-- Put the corrected geometry and the chosen ordinary test at the sample's
working anchor. The geometry's chart domain supplies ordinary domain
membership throughout the angular rooms.
Source `03-separation.tex:78–112` and `04-calculus.tex:40–57,795–812`. -/
def initialAdmissibleChartBandPacketTest
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {R W : PacketRequest (m + 1) n k b} {T : PacketTest F n b R}
    {z : ℂ} {ordinary : OrdinaryTest n b W.jetOrder} {P : FreePath F}
    (G : AngularGeometry P)
    (determination : ∀ sign j, G.determination sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (geometryWeight : G.sideWeight = T.geometry.sideWeight) (angle : ∀ j, T.geometry.epsilon j = G.epsilon j)
    (refines : W.Refines R)
    (anchor : P.anchor ≤ z.re) (cut : G.commonStart = z.re - W.backstep)
    (order : W.jetOrder + W.taylorOrder ≤ G.jetOrder)
    (ordinaryStart : ordinary.start ≤ z.re - W.backstep)
    (inside : Set.MapsTo ordinary.value ordinary.domain W.ordinary.larger) : PacketTest F n b W := by
  refine {
    path := P
    ordinary := ordinary
    workingAnchor := z.re
    working_anchor_after_tuning := anchor
    geometry := G
    geometry_order := order
    side_weight_guard := ?_
    join_epsilon_guard := ?_
    full_ordinary_range := ?_
    backstep_room := ordinaryStart
    path_backstep := G.path_start.trans cut.le
    geometry_backstep := cut }
  · rw [geometryWeight]
    exact refines.2.2.2.2.1.trans T.side_weight_guard
  · intro j
    rw [← angle j]
    exact (T.join_epsilon_guard j).trans (refines.2.2.2.2.2.1 j)
  · intro sign j w hw _
    have domain := G.domain_inside sign j hw
    rw [determination sign j] at domain
    have ordinaryDomain : w ∈ ordinary.domain := domain.2.1
    exact ⟨ordinaryDomain, inside ordinaryDomain⟩

/-- The corrected packet test has the canonical chart rooms on its complete
forward range. Source `02-flags.tex:581–630` and `04-calculus.tex:795–812`. -/
theorem initialAdmissibleChartBandPacketTest_chart_rooms
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {R W : PacketRequest (m + 1) n k b} {T : PacketTest F n b R}
    {z : ℂ} {ordinary : OrdinaryTest n b W.jetOrder} {P : FreePath F}
    (G : AngularGeometry P)
    (determination : ∀ sign j, G.determination sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (geometryWeight : G.sideWeight = T.geometry.sideWeight) (angle : ∀ j, T.geometry.epsilon j = G.epsilon j)
    (refines : W.Refines R)
    (anchor : P.anchor ≤ z.re) (cut : G.commonStart = z.re - W.backstep)
    (order : W.jetOrder + W.taylorOrder ≤ G.jetOrder)
    (ordinaryStart : ordinary.start ≤ z.re - W.backstep)
    (inside : Set.MapsTo ordinary.value ordinary.domain W.ordinary.larger)
    (buffer : G.sidePower + 2 ≤ (G.bufferPower : ℝ))
    (shape : ∀ sign j u, (G.room sign j).start < u →
      (G.room sign j).sideWidth u ≤ 2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) ∧
      (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u)
    (rootLower : ∀ sign u, (G.room sign 0).start < u → -(1 / P.rate 0 u) ≤ (G.room sign 0).lower u) :
    ChartTestRooms E (initialAdmissibleChartBandPacketTest G determination geometryWeight angle
      refines anchor cut order ordinaryStart inside) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j w hw l
    change (G.determination sign j).background w l = E.background (ordinary.value w) l
    simp only [determination sign j, chartDetermination]
  · intro sign j u hu
    exact ⟨(shape sign j u hu).2, (shape sign j u hu).1⟩
  · exact buffer
  · intro sign j hj u hu
    have zero : j = 0 := Fin.ext hj
    subst j
    exact rootLower sign u hu

#print axioms initialAdmissibleChartBandPacketTest
#print axioms initialAdmissibleChartBandPacketTest_chart_rooms

end Hilbert16.FramePolynomial.ChartRoomAssembly
