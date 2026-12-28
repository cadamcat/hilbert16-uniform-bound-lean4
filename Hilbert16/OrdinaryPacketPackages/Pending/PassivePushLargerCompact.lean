import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
/-! # Compact closure of a passive ordinary tube -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Metric Hilbert16.Blueprint

/-- Each old coordinate is a coordinate of the passively inserted point, so the
sup norm does not decrease under insertion. -/
private theorem passiveInsertC_norm_le {n q : ℕ} (r : Space q) (x : ComplexSpace n) :
    ‖x‖ ≤ ‖passiveInsertC r x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  simpa [passiveInsertC] using
    (norm_le_pi_norm (passiveInsertC r x) (Fin.castAdd q j))

/-- The fixed-radius tube about the compact smaller ordinary slice is bounded.
Its inverse image under passive insertion is bounded as well, and its closure
is compact in finite dimension. The proof may copy the passive insertion
distance estimates from `PassiveRoomFacts` without importing that module.
Source: 04-calculus.tex:46–58,67–77,1089–1144. -/
theorem passivePushLarger_compact {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    IsCompact (closure (passivePushLarger r O)) := by
  let _ : ProperSpace (ComplexSpace n) := FiniteDimensional.proper ℂ (ComplexSpace n)
  obtain ⟨C, hC⟩ := O.compact_closure.isBounded.exists_norm_le
  have hSlice : Bornology.IsBounded (passivePushLarger r O) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C + O.slack / 2, fun t ht => ?_⟩
    rcases ht with ⟨x, hx, htx⟩
    have hsum : ‖passiveInsertC r t‖ ≤ dist (passiveInsertC r t) x + ‖x‖ := by
      rw [dist_eq_norm]
      simpa [sub_add_cancel] using norm_add_le (passiveInsertC r t - x) x
    have hTube : ‖t‖ < C + O.slack / 2 := by
      have hdist : dist (passiveInsertC r t) x + ‖x‖ < O.slack / 2 + C :=
        add_lt_add_of_lt_of_le htx (hC x hx)
      calc
        ‖t‖ ≤ ‖passiveInsertC r t‖ := passiveInsertC_norm_le r t
        _ ≤ dist (passiveInsertC r t) x + ‖x‖ := hsum
        _ < O.slack / 2 + C := hdist
        _ = C + O.slack / 2 := by rw [add_comm]
    exact hTube.le
  exact hSlice.isCompact_closure

end Hilbert16.OrdinaryPacketPackages
