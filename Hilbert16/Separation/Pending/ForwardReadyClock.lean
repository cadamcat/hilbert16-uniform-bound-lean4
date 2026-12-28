import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.UniformFamilies
/-!
# Family-level forward readiness with the anchor clock

If the geometries of late members begin at most two units before the request's backstep from
the working anchor, and every threshold expression of the family is clock-free or the anchor
clock, the forward thresholds of the clock-free thresholds give one offset from the common start
after which a gated threshold is ready on every member: the `forward_ready` field of
`CoupledQuantitativeControl` over `ℕ`. The clock part is ready because the path anchor lies at
or before the working anchor; finitely many early members are handled one by one.
Source: 03-separation.tex:91–112,321–433,1335–1374,1380–1392; 04-calculus.tex:36–52.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A start floor, the forward thresholds of the clock-free thresholds and the clock split give the
family-level forward readiness of every threshold over the family's expressions.
Source: 03-separation.tex:91–112,321–433,1335–1374,1380–1392; 04-calculus.tex:36–52. -/
theorem forward_ready_of_floor_clock {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ) (forward : A.UniformClockFreeThresholds)
    (clock_split : ∀ e ∈ A.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (floor : ∀ᶠ q in atTop,
      (A.test q).workingAnchor - R.backstep - 2 ≤ (A.test q).geometry.commonStart)
    (H : RateThreshold m) (hgate : familyGate A H) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ q u, (A.test q).geometry.commonStart + s ≤ u →
      H.Ready (A.test q).path u := by
  classical
  let Hcf : RateThreshold m :=
    ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hHcf : Hcf.ClockFree := by
    intro e he
    have he' : e ∈ H.comparisons ∧ decide e.1.ClockFree = true := by
      simpa [Hcf] using he
    exact of_decide_eq_true he'.2
  have hgatecf : ∀ e ∈ Hcf.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    have he' : e ∈ H.comparisons ∧ decide e.1.ClockFree = true := by
      simpa [Hcf] using he
    exact hgate e he'.1
  obtain ⟨Ncf, hNcf⟩ :=
    forward Hcf hHcf hgatecf (R.backstep + 1) le_rfl
  obtain ⟨Nfloor, hNfloor⟩ := Filter.eventually_atTop.1 floor

  have hsingle : ∀ q : ℕ, ∃ T : ℝ, ∀ u : ℝ, T ≤ u →
      H.Ready (A.test q).path u := by
    intro q
    have hready : ∀ᶠ u : ℝ in atTop, H.Ready (A.test q).path u := by
      change ∀ᶠ u : ℝ in atTop,
        ∀ e ∈ H.comparisons, e.2 ≤ e.1.eval (A.test q).path u
      apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hexpr⟩ := hgate e he
      have hb := (A.comparisons_diverge q t ht).eventually
        (eventually_ge_atTop e.2)
      rwa [← hexpr] at hb
    exact Filter.eventually_atTop.1 hready
  choose T hT using hsingle

  let bound : ℕ := max Ncf Nfloor
  let earlyBudget : ℝ :=
    ∑ q ∈ Finset.range bound,
      max 0 (T q - (A.test q).geometry.commonStart)
  -- only the anchor-clock comparisons cost a length; the clock-free ones are paid by the forward readiness
  let clocks : List (RateExpression m × ℝ) :=
    H.comparisons.filter fun e => decide (e.1 = RateExpression.sinceAnchor)
  let clockBudget : ℝ :=
    ∑ e ∈ clocks.toFinset, max 0 (e.2 + R.backstep + 2)
  have hearly_nonneg : 0 ≤ earlyBudget := by
    dsimp [earlyBudget]
    exact Finset.sum_nonneg fun q _ => le_max_left 0 _
  have hclock_nonneg : 0 ≤ clockBudget := by
    dsimp [clockBudget]
    exact Finset.sum_nonneg fun e _ => le_max_left 0 _
  have hclock_bound {e : RateExpression m × ℝ} (he : e ∈ H.comparisons)
      (hc : e.1 = RateExpression.sinceAnchor) :
      e.2 + R.backstep + 2 ≤ clockBudget := by
    have hem : e ∈ clocks.toFinset := by simp [clocks, he, hc]
    have hsum := Finset.single_le_sum
      (f := fun e' => max 0 (e'.2 + R.backstep + 2))
      (fun e' _ => le_max_left 0 _) hem
    have hitem : e.2 + R.backstep + 2 ≤ max 0 (e.2 + R.backstep + 2) :=
      le_max_right 0 _
    dsimp [clockBudget]
    exact hitem.trans hsum

  let s : ℝ := 1 + earlyBudget + clockBudget
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    linarith
  have hs_one : 1 ≤ s := by
    dsimp [s]
    linarith
  have hs_clock {e : RateExpression m × ℝ} (he : e ∈ H.comparisons)
      (hc : e.1 = RateExpression.sinceAnchor) :
      e.2 + R.backstep + 2 ≤ s := by
    have hb := hclock_bound he hc
    dsimp [s]
    linarith

  refine ⟨s, hs_nonneg, ?_⟩
  intro q u hu
  by_cases hq : q < bound
  · have hmem : q ∈ Finset.range bound := Finset.mem_range.mpr hq
    have hsum := Finset.single_le_sum
      (f := fun r => max 0 (T r - (A.test r).geometry.commonStart))
      (fun r _ => le_max_left 0 _) hmem
    have hitem : T q - (A.test q).geometry.commonStart ≤
        max 0 (T q - (A.test q).geometry.commonStart) := le_max_right 0 _
    have hTq : T q ≤ (A.test q).geometry.commonStart + s := by
      dsimp [s, earlyBudget] at *
      linarith [hitem, hsum, hclock_nonneg]
    exact hT q u (by linarith)
  · have hqbound : bound ≤ q := Nat.le_of_not_lt hq
    have hqcf : Ncf ≤ q := (le_max_left Ncf Nfloor).trans hqbound
    have hqfloor : Nfloor ≤ q := (le_max_right Ncf Nfloor).trans hqbound
    have hflo := hNfloor q hqfloor
    have hu_backstep : (A.test q).workingAnchor - (R.backstep + 1) ≤ u := by
      linarith [hs_one, hu, hflo]
    have hcfready := hNcf q hqcf u hu_backstep
    change ∀ e ∈ H.comparisons, e.2 ≤ e.1.eval (A.test q).path u
    intro e he
    by_cases hecf : e.1.ClockFree
    · have hem : e ∈ Hcf.comparisons := by
        simp [Hcf, he, hecf]
      exact hcfready e hem
    · obtain ⟨t, ht, hexpr⟩ := hgate e he
      have htcf : ¬ t.1.ClockFree := by
        intro h
        exact hecf (hexpr ▸ h)
      obtain htc | hclock := clock_split t ht
      · exact (htcf htc).elim
      · have hexpr_clock : e.1 = RateExpression.sinceAnchor :=
          hexpr.trans hclock
        have hallow := hs_clock he hexpr_clock
        have hanchor := (A.test q).working_anchor_after_tuning
        have hreadyClock : e.2 ≤ u - (A.test q).path.anchor := by
          linarith [hu, hflo, hallow, hanchor]
        simpa [RateExpression.eval, hexpr_clock] using hreadyClock

end Hilbert16.Separation
