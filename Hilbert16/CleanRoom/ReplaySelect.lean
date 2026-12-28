import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayOpening
import Hilbert16.CleanRoom.ReplaySlots
/-! # A center subsequence in the replay

Passing to a subsequence of the center anchors changes no slot and no
room. If the lifted anchors select the center anchors along indices that
factor through the subsequence, the slot comparisons of the replay hold
for the subsequence without any lifted change.
Source: `05-elimination.tex:256–262,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The slot comparisons of the replay pass to a subsequence of the center
anchors along which the selected indices factor. -/
theorem SlotsIn.subsequence {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU}
    {cU : Space NU} {YU : Fin (dU + 1) → RealPacketField TU GU NU cU}
    {BU : PacketRegimeWitness (YU 0).core}
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW} {k₁ : ℕ} {freeW : Fin k₁ → Fin KW}
    {ρ : ℕ → ℝ} {s : ℕ → ℕ} {power budget r : ℕ} {γs : Fin r → Space MU}
    (h : SlotsIn YU BU YW BW σ τF freeW ρ s power budget γs)
    (sel : ℕ → ℕ) (strict : StrictMono sel) {s' : ℕ → ℕ} (hs' : Tendsto s' atTop atTop)
    (factor : ∀ᶠ a in atTop, s a = sel (s' a)) :
    SlotsIn YU (reindex BU sel strict) YW BW σ τF freeW ρ s' power budget γs := by
  obtain ⟨τB, τM, -, anchor, roomW, roomWU, leavesB, leavesM⟩ := h
  refine ⟨τB, τM, hs', ?_, roomW, roomWU, leavesB, leavesM⟩
  filter_upwards [anchor, factor] with a h1 h2
  exact h1.trans (congrArg BU.point h2)

#print axioms SlotsIn.subsequence

end Hilbert16.CleanRoom
