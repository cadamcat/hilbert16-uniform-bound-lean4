import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
/-! # Earlier join gain on a working tail

A finite rate-gap threshold makes every strict earlier gap large on
the full forward windows of a cofinal tail.
Source: `03-separation.tex:91–112,521–557,1335–1379`;
`04-calculus.tex:59–77`.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- The source-point gap pays the prescribed factor from the working
cut onward, even when the source lies to the left of the target. -/
theorem exists_earlier_seam_gain_on_tail (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds) {gain : ℝ} (gain0 : 0 < gain) :
    ∃ N : ℕ, ∀ q j r u, j < r → (A.test (q + N)).geometry.commonStart ≤ u →
      gain ≤ Real.exp (((A.test (q + N)).path.referenceLog j u -
        (A.test (q + N)).path.referenceLog r u) / 2) := by
  classical
  let level := 2 * Real.log gain
  let comparisons := (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, level))
  let H : RateThreshold m := ⟨comparisons⟩
  have clockFree : H.ClockFree := by
    intro e used
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp used
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have named : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e used
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp used
    exact ⟨t, (List.mem_filter.mp h).1, rfl⟩
  obtain ⟨N, ready⟩ := forward H clockFree named R.backstep (by linarith)
  refine ⟨N, fun q j r u earlier past => ?_⟩
  obtain ⟨e, inList, formula⟩ := A.gap_comparisons j r earlier
  have eFree : e.1.ClockFree := by rw [formula]; trivial
  have member : (e.1, level) ∈ H.comparisons :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨inList, decide_eq_true eFree⟩, rfl⟩
  have h := ready (q + N) (Nat.le_add_left _ _) u ((A.test (q + N)).geometry_backstep ▸ past) _ member
  rw [formula] at h
  simp only [RateExpression.eval] at h
  have bound : Real.log gain ≤ ((A.test (q + N)).path.referenceLog j u -
      (A.test (q + N)).path.referenceLog r u) / 2 := by
    dsimp only [level] at h
    linarith only [h]
  simpa only [Real.exp_log gain0] using Real.exp_le_exp.mpr bound

#print axioms exists_earlier_seam_gain_on_tail

end Hilbert16.CleanRoom
