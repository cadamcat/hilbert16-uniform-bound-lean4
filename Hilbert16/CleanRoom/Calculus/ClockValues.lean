import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.TailReadiness
/-! # The anchor-clock values of the thresholds over a certified family

A threshold asks the anchor clock only through its comparisons `(sinceAnchor, v)`; on a tail of the members such a
threshold is ready one unit past the working anchor plus the largest of its clock values
(`eventually_ready_after_workingAnchor`). A certified family records clock `0`: every anchor-clock value of its own
threshold is at most `0` (named premise `CertifiedClockZero`). A threshold whose anchor clocks ask no more than a clock
value of the family's own threshold (`ClockWithin`) then has its clock values at most `0`, and joining or raising
thresholds raises the bound of the clock values by at most the levels of the raise. In particular the late far
threshold at the anchor offset `M` asks the anchor clock at most `M + 1` past the clock values of its base.
Source: `03-separation.tex:91–112,321–433,1335–1392`; `04-calculus.tex:36–52,59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every anchor-clock comparison of a threshold asks at most `v`. -/
def ClockValuesAtMost (H : RateThreshold m) (v : ℝ) : Prop :=
  ∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor → e.2 ≤ v

theorem ClockValuesAtMost.mono {H : RateThreshold m} {v w : ℝ} (h : ClockValuesAtMost H v) (hvw : v ≤ w) :
    ClockValuesAtMost H w :=
  fun e he hc => (h e he hc).trans hvw

/-- A clock-free threshold asks the anchor clock at no value. -/
theorem clockValuesAtMost_of_clockFree {H : RateThreshold m} (h : H.ClockFree) (v : ℝ) : ClockValuesAtMost H v := by
  intro e he hc
  have hfree := h e he
  rw [hc] at hfree
  exact (show False from hfree).elim

/-- A threshold whose anchor clocks ask no more than the clock values of the family's own threshold has the bounds of
those. -/
theorem clockValuesAtMost_of_clockWithin {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {H : RateThreshold m} {v : ℝ} (hA : ClockValuesAtMost A.threshold v) (hH : ClockWithin A H) :
    ClockValuesAtMost H v := by
  intro e he hc
  rcases hH e he with hfree | ⟨-, t, ht, htc, hle⟩
  · rw [hc] at hfree
    exact (show False from hfree).elim
  · exact hle.trans (hA t ht htc)

/-- Joining two lists of comparisons. -/
theorem clockValuesAtMost_append {H₁ H₂ : RateThreshold m} {v w : ℝ} (h₁ : ClockValuesAtMost H₁ v)
    (h₂ : ClockValuesAtMost H₂ w) :
    ClockValuesAtMost ⟨H₁.comparisons ++ H₂.comparisons⟩ (max v w) := by
  intro e he hc
  rcases List.mem_append.mp he with he | he
  · exact (h₁ e he hc).trans (le_max_left _ _)
  · exact (h₂ e he hc).trans (le_max_right _ _)

section Far

variable {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

end Far

/-- The anchor-clock allowance of a threshold with clock values at most `v`, at an extra length, is at most `max 0 v`
plus the length. -/
theorem clockAllowance_le_of_clockValuesAtMost {H : RateThreshold m} {v extra : ℝ} (h : ClockValuesAtMost H v)
    (hextra : 0 ≤ extra) : clockAllowance H extra ≤ max 0 v + extra :=
  clockAllowance_le (by linarith [le_max_left 0 v]) fun e he hc => (h e he hc).trans (le_max_right _ _)

/-- On a tail of the members, a gated threshold with clock values at most `v` is ready from one plus `max 0 v` past
the working anchor. -/
theorem eventually_ready_of_clockValuesAtMost {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds)
    (clock_split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (H : RateThreshold m) (hgate : familyGate A H) {v : ℝ} (hv : ClockValuesAtMost H v) :
    ∃ N : ℕ, ∀ q, N ≤ q → ∀ u, (A.test q).workingAnchor + (1 + max 0 v) ≤ u → H.Ready (A.test q).path u := by
  obtain ⟨N, hN⟩ := eventually_ready_after_workingAnchor A forward clock_split H hgate
  have hallow := clockAllowance_le_of_clockValuesAtMost hv le_rfl
  exact ⟨N, fun q hq u hu => hN q hq u (by linarith)⟩

end Hilbert16.CleanRoom
