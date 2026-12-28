import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePushLargerCompact
/-! # The pushed room of a passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint

private theorem passiveInsertC_continuous {n q : ℕ} (r : Space q) :
    Continuous (passiveInsertC r : ComplexSpace n → ComplexSpace (n + q)) := by
  apply continuous_pi
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [passiveInsertC] using
      (continuous_apply j : Continuous fun t : ComplexSpace n => t j)
  · intro j
    simpa [passiveInsertC] using
      (continuous_const : Continuous fun _t : ComplexSpace n => (r j : ℂ))

private theorem passiveInsertC_combo {n q : ℕ} (r : Space q)
    (x y : ComplexSpace n) {a b : ℝ} (hab : a + b = 1) :
    passiveInsertC r (a • x + b • y) =
      a • passiveInsertC r x + b • passiveInsertC r y := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [passiveInsertC]
  · intro j
    simp only [passiveInsertC, Fin.append_right, Pi.add_apply, Pi.smul_apply]
    rw [← add_smul, hab, one_smul]

private theorem passiveInsertC_dist_le {n q : ℕ} (r : Space q)
    (x y : ComplexSpace n) :
    dist (passiveInsertC r x) (passiveInsertC r y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [passiveInsertC, dist_eq_norm] using (norm_le_pi_norm (x - y) j)
  · intro j
    simp [passiveInsertC]

private theorem passiveAppend_dist_le {n q : ℕ} (t : ComplexSpace n)
    (s u : ComplexSpace q) :
    dist (Fin.append t s) (Fin.append t u) ≤ dist s u := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (s - u))]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [Fin.append_left]
  · intro j
    simpa [Fin.append_right, dist_eq_norm] using (norm_le_pi_norm (s - u) j)

private theorem passiveInsertC_preimage_isCompact {n q : ℕ} (r : Space q)
    {K : Set (ComplexSpace (n + q))} (hK : IsCompact K) :
    IsCompact (passiveInsertC r ⁻¹' K) := by
  letI : ProperSpace (ComplexSpace n) := FiniteDimensional.proper ℂ (ComplexSpace n)
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  apply Metric.isCompact_of_isClosed_isBounded
  · exact hK.isClosed.preimage (passiveInsertC_continuous r)
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    intro x hx
    calc
      ‖x‖ ≤ ‖passiveInsertC r x‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        simpa [passiveInsertC] using
          (norm_le_pi_norm (passiveInsertC r x) (Fin.castAdd q j))
      _ ≤ C := hC _ hx

private theorem passivePushLarger_eq_preimage {n q : ℕ} {b : Space n}
    (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    passivePushLarger r O =
      passiveInsertC r ⁻¹' Metric.thickening (O.slack / 2) (closure O.smaller) := by
  ext t
  rw [Set.mem_preimage, Metric.mem_thickening_iff]
  rfl

/-- The slice room with the half-slack thickened larger set is an ordinary room
of the old germ with slack a quarter of the new one (the slice of a convex open
set and of the open thickening of a convex set are convex and open; the closure
of the slice lies in the slice of the compact closure), and old points of its
larger set stay in the new larger set for passive values within half the slack
(sup-norm triangle inequality with the slack ball of `O`).
Source: 04-calculus.tex:46–77 (nested convex ordinary boxes with fixed positive
slack), 1089–1144. -/
theorem passiveRoomFacts {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) : PassivePushRoomFacts r O := by
  have hcont := passiveInsertC_continuous (n := n) r
  have hL := passivePushLarger_eq_preimage r O
  have hthickConvex :
      Convex ℝ (Metric.thickening (O.slack / 2) (closure O.smaller)) :=
    O.smaller_convex.closure.thickening _
  have hclosureSub :
      closure (passivePushSmaller r O) ⊆
        passiveInsertC r ⁻¹' closure O.smaller := by
    apply closure_minimal ?_ ((O.compact_closure.isClosed).preimage hcont)
    intro t ht
    change passiveInsertC r t ∈ closure O.smaller
    exact subset_closure ht
  have hcompactPre : IsCompact (passiveInsertC r ⁻¹' closure O.smaller) :=
    passiveInsertC_preimage_isCompact r O.compact_closure
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact O.smaller_open.preimage hcont
    · rw [hL]
      exact Metric.isOpen_thickening.preimage hcont
    · intro x hx y hy a c ha hc hac
      change passiveInsertC r (a • x + c • y) ∈ O.smaller
      rw [passiveInsertC_combo r x y hac]
      exact O.smaller_convex hx hy ha hc hac
    · rw [hL]
      intro x hx y hy a c ha hc hac
      change passiveInsertC r (a • x + c • y) ∈
        Metric.thickening (O.slack / 2) (closure O.smaller)
      rw [passiveInsertC_combo r x y hac]
      exact hthickConvex hx hy ha hc hac
    · have hbase : passiveInsertC r (fun j => (b j : ℂ)) =
          (fun j => ((Fin.append b r j : ℝ) : ℂ)) := by
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp [passiveInsertC]
        · intro j
          simp [passiveInsertC]
      change passiveInsertC r (fun j => (b j : ℂ)) ∈ O.smaller
      rw [hbase]
      exact O.contains_germ
    · exact hcompactPre.of_isClosed_subset isClosed_closure hclosureSub
    · intro x hx
      have hx' : passiveInsertC r x ∈ closure O.smaller := hclosureSub hx
      change ∃ z ∈ closure O.smaller,
        dist (passiveInsertC r x) z < O.slack / 2
      refine ⟨passiveInsertC r x, hx', ?_⟩
      simpa using half_pos O.slack_positive
    · exact div_pos O.slack_positive (by norm_num)
    · intro x hx y hy
      change y ∈ passivePushLarger r O
      rw [hL]
      change dist y x < O.slack / 4 at hy
      change passiveInsertC r y ∈
        Metric.thickening (O.slack / 2) (closure O.smaller)
      rw [Metric.mem_thickening_iff]
      refine ⟨passiveInsertC r x, hclosureSub hx, ?_⟩
      calc
        dist (passiveInsertC r y) (passiveInsertC r x) ≤ dist y x :=
          passiveInsertC_dist_le r y x
        _ < O.slack / 4 := hy
        _ < O.slack / 2 := by nlinarith [O.slack_positive]
    · exact passivePushLarger_compact r O
  · intro t ht s hs
    rcases ht with ⟨x, hx, htx⟩
    have htx' : dist (Fin.append t (fun j => (r j : ℂ))) x < O.slack / 2 := by
      simpa [passiveInsertC] using htx
    apply O.slack_ball x hx
    rw [Metric.mem_ball]
    calc
      dist (Fin.append t s) x ≤
          dist (Fin.append t s) (Fin.append t (fun j => (r j : ℂ))) +
            dist (Fin.append t (fun j => (r j : ℂ))) x := dist_triangle _ _ _
      _ ≤ dist s (fun j => (r j : ℂ)) +
          dist (Fin.append t (fun j => (r j : ℂ))) x :=
        add_le_add (passiveAppend_dist_le t s _) le_rfl
      _ < O.slack / 2 + O.slack / 2 := add_lt_add hs htx'
      _ = O.slack := by ring

end Hilbert16.OrdinaryPacketPackages
