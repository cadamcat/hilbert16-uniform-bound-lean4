import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
/-! # A center narrowing in the replay

Narrowing the center room keeps every slot value and changes the scales
only off the new room. Given the frozen balls about the lifted anchors
are selected into the narrowed room, the slot comparisons of the replay
hold for the narrowed center without any lifted change.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The slot comparisons of the replay pass to a narrowing of the center
room into which the lifted balls are selected. -/
theorem SlotsIn.narrow {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU}
    {cU : Space NU} {YU : Fin (dU + 1) → RealPacketField TU GU NU cU}
    {BU : PacketRegimeWitness (YU 0).core}
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW} {k₁ : ℕ} {freeW : Fin k₁ → Fin KW}
    {ρ : ℕ → ℝ} {s : ℕ → ℕ} {power budget r : ℕ} {γs : Fin r → Space MU}
    (h : SlotsIn YU BU YW BW σ τF freeW ρ s power budget γs)
    (U : Set (Space NU)) (W : Set (Space KU)) (hc : Stage.cuttable YU U W)
    (points : ∀ a, BU.point a ∈ productSet U W)
    (room : RoomIn BW.point ρ power (frozenSlice freeW BW.point)
      (select σ τF ⁻¹' (Stage.cut YU U W hc 0).core.realDomain))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    SlotsIn (Stage.cut YU U W hc) (Stage.cutAnchors YU BU U W hc points) YW BW σ τF freeW ρ s
      power budget γs := by
  obtain ⟨τB, τM, hs, anchor, roomW, -, leavesB, leavesM⟩ := h
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have restr := recutField_restriction (U := U) (W := W) (YU 0) (hc.choose 0) (hc.choose_spec.complex 0)
  have openC := (Stage.cut YU U W hc 0).core.realDomain_open
  refine ⟨τB, τM, hs, anchor, roomW, room, leavesB, fun o A hle t => ?_⟩
  obtain ⟨nM, gM⟩ := leavesM o A hle t
  have eqM : EqOn (monomialValue (YU 0) (γs t)) (monomialValue (Stage.cut YU U W hc 0) (γs t))
      (Stage.cut YU U W hc 0).core.realDomain := by
    intro y hy
    have e : (Stage.cut YU U W hc 0).scale y = (YU 0).scale y := restr.scale y hy
    simp only [monomialValue, e]
  exact ⟨NearIn.select_congr openC eqM nM room nonneg,
    GrowIn.select_congr openC eqM gM room nonneg⟩

#print axioms SlotsIn.narrow

end Hilbert16.CleanRoom
