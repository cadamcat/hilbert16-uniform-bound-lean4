import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TailReadiness
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The anchor-clock values of the thresholds over a certified family

A threshold asks the anchor clock only through its comparisons `(sinceAnchor, v)`; on a tail of the members such a
threshold is ready one unit past the working anchor plus the largest of its clock values
(`eventually_ready_after_workingAnchor`). A certified family records clock `0`: every anchor-clock value of its own
threshold is at most `0` (named premise `CertifiedClockZero`). A threshold whose anchor clocks ask no more than a clock
value of the family's own threshold (`ClockWithin`) then has its clock values at most `0`, and joining or raising
thresholds raises the bound of the clock values by at most the levels of the raise. In particular the late far
threshold at the anchor offset `M` asks the anchor clock at most `M + 1` past the clock values of its base.
Source: `03-separation.tex:91–112,321–433,1335–1392`; `04-calculus.tex:36–52,59–72`. -/

set_option autoImplicit false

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

/-- Raising the comparisons of a reference threshold to a level. -/
theorem clockValuesAtMost_raise {base reference : RateThreshold m} {v w : ℝ} (hb : ClockValuesAtMost base v)
    (hr : ClockValuesAtMost reference w) (level : ℝ) :
    ClockValuesAtMost (raiseComparisonThreshold base reference level) (max v (max w level)) := by
  intro e he hc
  rcases List.mem_append.mp he with he | he
  · exact (hb e he hc).trans (le_max_left _ _)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact (max_le_max (hr t ht hc) le_rfl).trans (le_max_right _ _)

section Far

variable {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- The far threshold enlarged to a level asks the anchor clock at most the level past the clock values of its base and
of the family's own threshold. -/
theorem clockValuesAtMost_enlarge {base : CoupledFarThreshold G} {v w : ℝ} (hb : ClockValuesAtMost base.threshold v)
    (hA : ClockValuesAtMost A.threshold w) (level : ℝ) :
    ClockValuesAtMost (enlargeCoupledFarThreshold base level).threshold (max v (max w level)) :=
  clockValuesAtMost_raise hb hA level

/-- Over a family whose own threshold has clock values at most `0`, the late far threshold at the anchor offset `M`
(`exists_late_far_threshold`: the base enlarged to `M + 1`) asks the anchor clock at most `max v (M + 1)`, with `v` a
bound of the clock values of its base, when `M` is nonnegative. -/
theorem clockValuesAtMost_late_far {base : CoupledFarThreshold G} {v M : ℝ} (hb : ClockValuesAtMost base.threshold v)
    (hA : ClockValuesAtMost A.threshold 0) (hM : 0 ≤ M) :
    ClockValuesAtMost (enlargeCoupledFarThreshold base (M + 1)).threshold (max v (M + 1)) := by
  have h := clockValuesAtMost_enlarge hb hA (M + 1)
  rwa [max_eq_right (by linarith : (0 : ℝ) ≤ M + 1)] at h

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

/-- Clock `0` recorded by certified (named premise): every anchor-clock value of the threshold of a certified family
of the datum, and of the threshold of its bounds, is at most `0`. Its payers are the producers of the certified
families, whose thresholds are clock-free or put the anchor clock at `0` before the old comparisons, and the replies
which give the bounds of those families. The bounds enter every coupled threshold over the family: the coupling raises
them (`exists_raised_bounds`) and the old-join decay appends them. -/
def CertifiedClockZero {Tag : Type} {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S →
    ClockValuesAtMost S.family.threshold 0 ∧ ClockValuesAtMost S.bounds.threshold 0

/-- Over a certified family with clock `0`, a gated threshold whose anchor clocks ask no more than the family's own is
ready, on a tail of the members, from one past the working anchor. -/
theorem eventually_ready_of_certified_clockWithin {Tag : Type} {C : PacketCore Tag F n b} {D : PacketData C}
    (clock0 : CertifiedClockZero D) {R : PacketRequest m n k b} (S : ControlledHistoryFamily D R)
    (hS : D.uniform_forward_anchors.certified R S) (H : RateThreshold m) (hgate : familyGate S.family H)
    (hH : ClockWithin S.family H) :
    ∃ N : ℕ, ∀ q, N ≤ q → ∀ u, (S.family.test q).workingAnchor + 1 ≤ u → H.Ready (S.family.test q).path u := by
  obtain ⟨N, hN⟩ := eventually_ready_of_clockValuesAtMost S.family S.forward S.clock_split H hgate
    (clockValuesAtMost_of_clockWithin (clock0 R S hS).1 hH)
  exact ⟨N, fun q hq u hu => hN q hq u (by rw [max_self]; linarith)⟩

#print axioms ClockValuesAtMost
#print axioms clockValuesAtMost_of_clockFree
#print axioms clockValuesAtMost_of_clockWithin
#print axioms clockValuesAtMost_append
#print axioms clockValuesAtMost_raise
#print axioms clockValuesAtMost_enlarge
#print axioms clockValuesAtMost_late_far
#print axioms clockAllowance_le_of_clockValuesAtMost
#print axioms eventually_ready_of_clockValuesAtMost
#print axioms CertifiedClockZero
#print axioms eventually_ready_of_certified_clockWithin

end Hilbert16.CleanRoom
