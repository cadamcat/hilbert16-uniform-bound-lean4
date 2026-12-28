import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.UniformFamilies
/-! # Readiness on a tail of the members, and the reference backstep from the rate constant

A gated threshold of a family with uniform clock-free forward thresholds is ready on every member after one offset,
but that offset adds the readiness times of finitely many early members and the values of the anchor-clock
comparisons of the threshold. On a tail of the members the early times are not needed: past the working anchor (or
past the common start, under a start floor) the threshold is ready after one plus its anchor-clock allowance, which
reads only the values of its anchor-clock comparisons and the backstep of the request, and is zero when the threshold
is clock-free. A selected family multiplies its reference logarithm by a factor after a backstep of the rate constant of
its datum, not of the common bound of the family.
Source: `03-separation.tex:91–112,321–433,1335–1392`; `04-calculus.tex:36–52,68–72`. -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
/-- The largest anchor-clock value of a list of comparisons plus an extra length, and zero. -/
def clockMax (extra : ℝ) : List (RateExpression m × ℝ) → ℝ
  | [] => 0
  | e :: l => max (if e.1 = RateExpression.sinceAnchor then max 0 (e.2 + extra) else 0) (clockMax extra l)

theorem clockMax_nonneg (extra : ℝ) : ∀ l : List (RateExpression m × ℝ), 0 ≤ clockMax extra l
  | [] => le_rfl
  | _ :: l => le_max_of_le_right (clockMax_nonneg extra l)

theorem le_clockMax {extra : ℝ} {e : RateExpression m × ℝ} (hc : e.1 = RateExpression.sinceAnchor) :
    ∀ {l : List (RateExpression m × ℝ)}, e ∈ l → e.2 + extra ≤ clockMax extra l
  | e' :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [clockMax, if_pos hc]
      exact (le_max_right 0 _).trans (le_max_left _ _)
    · simp only [clockMax]
      exact (le_clockMax hc h).trans (le_max_right _ _)

theorem clockMax_le {extra c : ℝ} (hc0 : 0 ≤ c + extra) :
    ∀ {l : List (RateExpression m × ℝ)}, (∀ e ∈ l, e.1 = RateExpression.sinceAnchor → e.2 ≤ c) →
      clockMax extra l ≤ c + extra
  | [], _ => hc0
  | e :: l, h => by
    simp only [clockMax]
    refine max_le ?_ (clockMax_le hc0 fun e' he' => h e' (List.mem_cons.mpr (Or.inr he')))
    split_ifs with he
    · exact max_le hc0 (by linarith [h e (List.mem_cons.mpr (Or.inl rfl)) he])
    · exact hc0

/-- The anchor-clock allowance of a threshold at an extra length: the largest value of its anchor-clock comparisons
plus the length, and zero. -/
def clockAllowance (H : RateThreshold m) (extra : ℝ) : ℝ :=
  clockMax extra H.comparisons

theorem clockAllowance_nonneg (H : RateThreshold m) (extra : ℝ) : 0 ≤ clockAllowance H extra :=
  clockMax_nonneg extra H.comparisons

/-- Every anchor-clock comparison of a threshold, at the extra length, is at most its allowance. -/
theorem le_clockAllowance {H : RateThreshold m} {extra : ℝ} {e : RateExpression m × ℝ} (he : e ∈ H.comparisons)
    (hc : e.1 = RateExpression.sinceAnchor) : e.2 + extra ≤ clockAllowance H extra :=
  le_clockMax hc he

/-- The allowance of a threshold whose anchor-clock values are at most `c` is at most `c` plus the extra length. -/
theorem clockAllowance_le {H : RateThreshold m} {extra c : ℝ} (hc0 : 0 ≤ c + extra)
    (below : ∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor → e.2 ≤ c) :
    clockAllowance H extra ≤ c + extra :=
  clockMax_le hc0 below

/-- On a tail of the members a gated threshold is ready from one plus its anchor-clock allowance past the working
anchor: the clock-free comparisons by the uniform clock-free forward thresholds, the anchor clock because the path
anchor lies at or before the working anchor. -/
theorem eventually_ready_after_workingAnchor {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds)
    (clock_split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (H : RateThreshold m) (hgate : familyGate A H) :
    ∃ N : ℕ, ∀ q, N ≤ q → ∀ u, (A.test q).workingAnchor + (1 + clockAllowance H 0) ≤ u →
      H.Ready (A.test q).path u := by
  classical
  let Hcf : RateThreshold m := ⟨H.comparisons.filter fun e => e.1.ClockFree⟩
  have hcfClockFree : Hcf.ClockFree := by
    intro e he
    change e ∈ H.comparisons.filter (fun e => e.1.ClockFree) at he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have hcfGate : ∀ e ∈ Hcf.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ H.comparisons.filter (fun e => e.1.ClockFree) at he
    exact hgate e (List.mem_filter.mp he).1
  obtain ⟨N, hN⟩ := forward Hcf hcfClockFree hcfGate (R.backstep + 1) le_rfl
  refine ⟨N, fun q hq u hu => ?_⟩
  have hallow := clockAllowance_nonneg H 0
  have hforward_ready := hN q hq u (by linarith [R.backstep_nonnegative])
  intro e he
  obtain ⟨t, ht, hexpr⟩ := hgate e he
  rcases clock_split t ht with hfree | hclock
  · have hefree : e.1.ClockFree := by rw [hexpr]; exact hfree
    exact hforward_ready e (by
      change e ∈ H.comparisons.filter (fun e => e.1.ClockFree)
      exact List.mem_filter.mpr ⟨he, by simpa using hefree⟩)
  · have heq : e.1 = RateExpression.sinceAnchor := hexpr.trans hclock
    have heval : e.1.eval (A.test q).path u = u - (A.test q).path.anchor := by
      rw [heq]
      rfl
    rw [heval]
    have hmargin := le_clockAllowance (extra := 0) he heq
    have hanchor := (A.test q).working_anchor_after_tuning
    linarith

/-- On a tail of the members, under a start floor, a gated threshold is ready from one plus its anchor-clock
allowance at the backstep of the request plus two, past the common start. -/
theorem eventually_ready_after_commonStart {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds)
    (clock_split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (floor : ∀ᶠ q in atTop, (A.test q).workingAnchor - R.backstep - 2 ≤ (A.test q).geometry.commonStart)
    (H : RateThreshold m) (hgate : familyGate A H) :
    ∃ N : ℕ, ∀ q, N ≤ q → ∀ u,
      (A.test q).geometry.commonStart + (1 + clockAllowance H (R.backstep + 2)) ≤ u →
      H.Ready (A.test q).path u := by
  classical
  let Hcf : RateThreshold m := ⟨H.comparisons.filter fun e => e.1.ClockFree⟩
  have hcfClockFree : Hcf.ClockFree := by
    intro e he
    change e ∈ H.comparisons.filter (fun e => e.1.ClockFree) at he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have hcfGate : ∀ e ∈ Hcf.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ H.comparisons.filter (fun e => e.1.ClockFree) at he
    exact hgate e (List.mem_filter.mp he).1
  obtain ⟨Ncf, hNcf⟩ := forward Hcf hcfClockFree hcfGate (R.backstep + 1) le_rfl
  obtain ⟨Nfloor, hNfloor⟩ := Filter.eventually_atTop.1 floor
  refine ⟨max Ncf Nfloor, fun q hq u hu => ?_⟩
  have hallow := clockAllowance_nonneg H (R.backstep + 2)
  have hflo := hNfloor q ((le_max_right _ _).trans hq)
  have hforward_ready := hNcf q ((le_max_left _ _).trans hq) u (by linarith)
  intro e he
  obtain ⟨t, ht, hexpr⟩ := hgate e he
  rcases clock_split t ht with hfree | hclock
  · have hefree : e.1.ClockFree := by rw [hexpr]; exact hfree
    exact hforward_ready e (by
      change e ∈ H.comparisons.filter (fun e => e.1.ClockFree)
      exact List.mem_filter.mpr ⟨he, by simpa using hefree⟩)
  · have heq : e.1 = RateExpression.sinceAnchor := hexpr.trans hclock
    have heval : e.1.eval (A.test q).path u = u - (A.test q).path.anchor := by
      rw [heq]
      rfl
    rw [heval]
    have hmargin := le_clockAllowance (extra := R.backstep + 2) he heq
    have hanchor := (A.test q).working_anchor_after_tuning
    linarith

/-- A selected family multiplies its reference logarithm by a factor `B ≥ 1` after the backstep `c log B` of the rate
constant `c` of its datum. -/
theorem reference_backstep_of_selected {Tag : Type} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} {V : PacketAvailability C plan} {c : ℝ}
    (hc : 0 < c) {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) (q : Fin m) (B : ℝ) (hB : 1 ≤ B) :
    ∀ i (v u : ℝ), (S.family.test i).geometry.commonStart < v → v + c * Real.log B ≤ u →
      B * (S.family.test i).path.referenceLog q v ≤ (S.family.test i).path.referenceLog q u :=
  reference_backstep_of_rate S.family hc (fun i q u hu => S.rate i q u hu) q B hB

#print axioms clockAllowance
#print axioms le_clockAllowance
#print axioms clockAllowance_le
#print axioms eventually_ready_after_workingAnchor
#print axioms eventually_ready_after_commonStart
#print axioms reference_backstep_of_selected

end Hilbert16.CleanRoom
