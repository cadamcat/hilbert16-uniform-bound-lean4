import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.CollarInward
import Hilbert16.PackageProofs.TerminalIsolation.PieceTransport
import Hilbert16.PackageProofs.TerminalIsolation.Request
import Hilbert16.PackageProofs.TerminalIsolation.StateFacts
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.RootTargets.RootRequest
/-!
# The original join errors on the actual terminal continuation

The continuation preserves inputs, lifts, join costs and retained collars.
A gated clock comparison makes the parent estimate ready and transfers it
with the parent’s same common constant and precision.
Source: 03-separation.tex:91–112,270–294,1118–1150.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem terminal_old_join_errors {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (room : OrdinaryRoom n b) (hsmaller : room.smaller ⊆ G.request.ordinary.smaller)
    (hlarger : room.larger ⊆ G.request.ordinary.larger) :
    ∃ H₀ : RateThreshold m, familyGate (V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family H₀ ∧
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ H : RateThreshold m, ThresholdAbove (V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family H H₀ →
      ∀ (sign : Bool) (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation
          ((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).evaluation ())
          (coupledFormula sign j p ell)
          ((((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).geometry.room sign j).domain ∩
            ((V.state (V.next G.history (terminalRequest G a room)
              (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).evaluation ()).domain sign
              ⟨j.castSucc, prefixCoefficients ell j⟩))
        (j : Fin m) (hj : j < p) (z : ℂ),
        z ∈ (((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).geometry.room sign j).collar →
        H.Ready ((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).path z.re →
        ‖(piece j hj.le).jet [] z -
          (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          K * Real.exp (-c * ((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).path.joinCost j z.re) := by
  let R' := terminalRequest G a room
  have hext : LaterRequestExtension G.request R' :=
    terminalRequest_extension G a room hsmaller hlarger
  let h := V.next G.history R' hext (terminalRequest_heldDemandsKept G a room)
  let S := V.state h
  let T := S.family.test ()
  have hpath : SamePacketPath G.test T := by
    exact V.same_path G.history R' hext (terminalRequest_heldDemandsKept G a room)
  have hwindows : ∀ᶠ u in atTop,
      G.control.far.threshold.Ready G.test.path u ∧
      G.test.InWindow (G.evaluation ()).coverageThreshold u ∧
      T.InWindow (S.evaluation ()).coverageThreshold u := by
    filter_upwards [Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold
      G.control.far (), eventually_ge_atTop (G.test.workingAnchor - G.request.backstep),
      (G.evaluation ()).coverage_ready, eventually_ge_atTop (T.workingAnchor - S.request.backstep),
      (S.evaluation ()).coverage_ready] with u hf hw hr hw' hr'
    exact ⟨hf, ⟨hw, hr⟩, hw', hr'⟩
  obtain ⟨U₀, hreadyEventually⟩ := eventually_atTop.mp hwindows
  let cutoff := max U₀ (G.test.geometry.commonStart + 1)
  let H₀ : RateThreshold m := ⟨[(.logarithm T.path.smallestNode, Real.exp cutoff)]⟩
  have hgate : familyGate S.family H₀ := by
    intro e he
    change ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1
    have heq : e = (.logarithm T.path.smallestNode, Real.exp cutoff) := by
      simpa [H₀] using he
    subst e
    obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons T.path.smallestNode
    exact ⟨t, ht, hte.symm⟩
  refine ⟨H₀, hgate, ?_⟩
  refine ⟨G.coupled.commonBound, G.coupled.sourcePrecision,
    G.coupled.commonBound_positive, G.coupled.sourcePrecision_positive, ?_⟩
  intro H hAbove sign piece j hj z hzcollar hzReady
  have hLaterRoomStart : (T.geometry.room sign j).start < z.re := hzcollar.1.1
  have hLaterPathStart : T.path.start < z.re := by
    calc
      T.path.start ≤ T.geometry.commonStart := T.geometry.path_start
      _ = (T.geometry.room sign j).start := (T.geometry.common_start sign j).symm
      _ < z.re := hLaterRoomStart
  have hready₀ : H₀.Ready T.path z.re := hAbove () z.re hzReady
  have hclock : Real.exp cutoff ≤ T.path.referenceLog T.path.smallestNode z.re := by
    have h := hready₀ (.logarithm T.path.smallestNode, Real.exp cutoff) (by simp [H₀])
    simpa [RateExpression.eval] using h
  have hsmallestLog : T.path.referenceLog T.path.smallestNode z.re = Real.exp z.re :=
    T.path.smallest_log z.re hLaterPathStart
  rw [hsmallestLog] at hclock
  have hcutoff : cutoff ≤ z.re := Real.exp_le_exp.mp hclock
  have hU₀cutoff : U₀ ≤ cutoff := by
    dsimp [cutoff]
    exact le_max_left _ _
  have hparentStartCutoff : G.test.geometry.commonStart < cutoff := by
    dsimp [cutoff]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hparentPathStart : G.test.geometry.commonStart < z.re :=
    lt_of_lt_of_le hparentStartCutoff hcutoff
  obtain ⟨hparentFar, hwin, hwinNext⟩ :=
    hreadyEventually z.re (le_trans hU₀cutoff hcutoff)
  have hparentRoomStart : (G.test.geometry.room sign j).start < z.re :=
    G.control.far.room_ready () z.re hparentPathStart hparentFar sign j
  have hjm : j.val + 1 < m := by omega
  have hparentCollar : z ∈ (G.test.geometry.room sign j).collar :=
    V.join_collars G.history R' hext (terminalRequest_heldDemandsKept G a room) sign j (G.control.retained_joins j hj) hjm
      z hzcollar hparentRoomStart
  let Q := G.coupled.packet () sign
  have hparentReady : G.coupled.bounds.threshold.Ready G.test.path z.re :=
    G.control.far.packet_ready () z.re hparentFar
  have hparentError := Q.join_error j hj z hparentCollar ⟨hwin.1, hparentReady⟩
  have hparentSide :=
    Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.collar_inward_next
      G.test.geometry hjm hparentCollar
  have hnextSide :=
    Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.collar_inward_next
      T.geometry hjm hzcollar
  have hlabels := (terminalState_facts G a room hsmaller hlarger).1
  have hleft : (Q.piece j hj.le).jet [] z = (piece j hj.le).jet [] z :=
    samePath_piece_jet_eq hpath (V.lifts G.history R' hext (terminalRequest_heldDemandsKept G a room)) sign j p ell
      (Q.piece j hj.le) (piece j hj.le)
      ⟨hparentCollar.1, (G.evaluation ()).requested_band sign j _
        (G.control.raw_labels sign j hj.le) ⟨⟨hparentCollar.1, hparentSide.2.1.le⟩, hwin⟩⟩
      ⟨hzcollar.1, (S.evaluation ()).requested_band sign j _
        (hlabels sign j hj.le) ⟨⟨hzcollar.1, hnextSide.2.1.le⟩, hwinNext⟩⟩
  let jnext : Fin m := ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
  have hjnext : jnext ≤ p := by
    change j.val + 1 ≤ p.val
    exact Nat.succ_le_of_lt hj
  have hright : (Q.piece jnext hjnext).jet [] z = (piece jnext hjnext).jet [] z :=
    samePath_piece_jet_eq hpath (V.lifts G.history R' hext (terminalRequest_heldDemandsKept G a room)) sign jnext p ell
      (Q.piece jnext hjnext) (piece jnext hjnext)
      ⟨hparentSide.1, (G.evaluation ()).requested_band sign jnext _
        (G.control.raw_labels sign jnext hjnext) ⟨⟨hparentSide.1, hparentSide.2.2.le⟩, hwin⟩⟩
      ⟨hnextSide.1, (S.evaluation ()).requested_band sign jnext _
        (hlabels sign jnext hjnext) ⟨⟨hnextSide.1, hnextSide.2.2.le⟩, hwinNext⟩⟩
  have hcostEq : G.test.path.joinCost j z.re = T.path.joinCost j z.re :=
    Hilbert16.PackageProofs.ChildUpgradeTransport.samePacketPath_joinCost_eq G.test T hpath j z.re
  have hparentCostPos : 0 < G.test.path.joinCost j z.re := by
    change 0 < G.test.path.scale j z.re / G.test.path.rate j z.re
    exact div_pos (Real.exp_pos _) (G.test.geometry.rates_positive sign j z.re hparentRoomStart)
  have hcostNonneg : 0 ≤ T.path.joinCost j z.re := by
    rw [← hcostEq]
    exact hparentCostPos.le
  have htransfer :
      ‖(piece j hj.le).jet [] z - (piece jnext hjnext).jet [] z‖ ≤
        Q.joinConstant * Real.exp (-Q.joinPrecision * T.path.joinCost j z.re) := by
    calc
      _ = ‖(Q.piece j hj.le).jet [] z - (Q.piece jnext hjnext).jet [] z‖ := by
        rw [← hleft, ← hright]
      _ ≤ Q.joinConstant * Real.exp (-Q.joinPrecision * T.path.joinCost j z.re) := by
        simpa only [hcostEq] using hparentError
  have hprecision : G.coupled.sourcePrecision * T.path.joinCost j z.re ≤
      Q.joinPrecision * T.path.joinCost j z.re :=
    mul_le_mul_of_nonneg_right (G.coupled.join_precision () sign) hcostNonneg
  have hexp : Real.exp (-Q.joinPrecision * T.path.joinCost j z.re) ≤
      Real.exp (-G.coupled.sourcePrecision * T.path.joinCost j z.re) := by
    apply Real.exp_le_exp.mpr
    calc
      -Q.joinPrecision * T.path.joinCost j z.re =
          -(Q.joinPrecision * T.path.joinCost j z.re) := by ring
      _ ≤ -(G.coupled.sourcePrecision * T.path.joinCost j z.re) := neg_le_neg hprecision
      _ = -G.coupled.sourcePrecision * T.path.joinCost j z.re := by ring
  calc
    ‖(piece j hj.le).jet [] z - (piece jnext hjnext).jet [] z‖ ≤
        Q.joinConstant * Real.exp (-Q.joinPrecision * T.path.joinCost j z.re) := htransfer
    _ ≤ Q.joinConstant * Real.exp (-G.coupled.sourcePrecision * T.path.joinCost j z.re) :=
      mul_le_mul_of_nonneg_left hexp (le_of_lt Q.joinConstant_positive)
    _ ≤ G.coupled.commonBound * Real.exp (-G.coupled.sourcePrecision * T.path.joinCost j z.re) :=
      mul_le_mul_of_nonneg_right (G.coupled.join_constant () sign) (le_of_lt (Real.exp_pos _))

end Hilbert16.PackageProofs.TerminalIsolation
