import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
/-! # Capped gaps on a finite selection of independent paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.FamilyCapControl

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- On one fixed path an adjacent free gap is at most its exponential input.
Source: 02-flags.tex:298–322,470–487. -/
private theorem adjacent (P : FreePath F) (rules : FollowsFreeRules P)
    (l next : Fin k) (link : (F.freeNode next).val = (F.freeNode l).val + 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, P.start < u →
      P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u ≤ M * Real.exp u := by
  obtain ⟨A, q, B, τ, rule⟩ := rules
  have input : ∃ x : ℝ, ∀ u, P.start < u →
      P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u ≤
        expGap x P.anchor u := by
    by_cases cap : ∃ d child, CapOwner A (F.freeNode l) d child
    · obtain ⟨d, c, owner⟩ := cap
      exact ⟨_, fun u hu => (globalFreeNodeRule_capped_reference_estimates A q P B τ l next c
        link d owner (rule l) u hu).2.2.2.1⟩
    · exact ⟨_, fun u hu => (globalFreeNodeRule_uncapped_reference_controls A q P B τ l next
        link cap (rule l) u hu).1.le⟩
  obtain ⟨x, hx⟩ := input
  refine ⟨|x| * Real.exp (-P.anchor), by positivity, fun u hu => (hx u hu).trans ?_⟩
  rw [expGap, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp u), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Add the exponential input bounds along the free part of a block.
The consecutive nodes are all free. The constants
come from the individual path's own rules.
Source: 02-flags.tex:288–322,470–487. -/
private theorem segment (P : FreePath F) (rules : FollowsFreeRules P)
    {e c : Fin m} (hec : e < c)
    (run : ∀ j, e ≤ j → j ≤ c → j ∈ Set.range F.freeNode) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, P.start < u →
      P.referenceLog e u - P.referenceLog c u ≤ M * Real.exp u := by
  have aux : ∀ t : ℕ, ∀ i : Fin m, e ≤ i → i.val + t = c.val →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u, P.start < u →
        P.referenceLog i u - P.referenceLog c u ≤ M * Real.exp u := by
    intro t
    induction t with
    | zero =>
      intro i _ h
      have eq : i = c := Fin.ext (by omega)
      exact ⟨0, le_rfl, fun _ _ => by simp [eq]⟩
    | succ t ih =>
      intro i hi h
      have hic : i < c := by rw [Fin.lt_def]; omega
      let j : Fin m := ⟨i.val + 1, by omega⟩
      have hj : j.val = i.val + 1 := rfl
      have hdj : e ≤ j := le_trans hi (by rw [Fin.le_def]; omega)
      have hjc : j ≤ c := by rw [Fin.le_def]; omega
      obtain ⟨l, hl⟩ := run i hi hic.le
      obtain ⟨r, hr⟩ := run j hdj hjc
      obtain ⟨M, hM, left⟩ := adjacent P rules l r (by rw [hl, hr, hj])
      rw [hl, hr] at left
      obtain ⟨N, hN, right⟩ := ih j hdj (by omega)
      refine ⟨M + N, add_nonneg hM hN, fun u hu => ?_⟩
      rw [add_mul]
      linarith only [left u hu, right u hu]
  exact aux (c.val - e.val) e le_rfl (by rw [Fin.lt_def] at hec; omega)

/-- On a single member the polynomial gap-speed losses are absorbed by the
leading scale. The threshold may depend on the member.
Source: 02-flags.tex:366–385,409–424,470–487. -/
theorem member (t : PacketTest F n b R) (rules : FollowsFreeRules t.path)
    {e c : Fin m} (hec : e < c)
    (run : ∀ j, e ≤ j → j ≤ c → j ∈ Set.range F.freeNode) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atTop,
      t.path.referenceLog e u - t.path.referenceLog c u ≤
        ε * Real.exp (t.path.referenceLog c u) ∧
      t.path.rate e u - t.path.rate c u ≤
        ε * Real.exp (t.path.referenceLog c u) * t.path.rate c u := by
  let P := t.path
  let G := t.geometry
  obtain ⟨M, hM, bound⟩ := segment P rules hec run
  have clock : ∀ᶠ u in atTop, Real.exp u ≤ P.referenceLog c u := by
    have le : c ≤ P.smallestNode := by
      have h := P.smallest_last
      rw [Fin.le_def]
      omega
    rcases le.eq_or_lt with same | lt
    · filter_upwards [eventually_gt_atTop P.start] with u hu
      rw [same, P.smallest_log u hu]
    · filter_upwards [eventually_gt_atTop P.start,
        (G.gap_diverges c P.smallestNode lt).eventually_ge_atTop 0] with u hu h
      rw [← P.smallest_log u hu]
      exact sub_nonneg.mp h
  let p := G.polylogPower + 1
  let C := (1 + G.constant) * M ^ p
  have comparison := ((Real.isLittleO_pow_exp_atTop (n := p)).const_mul_left C).bound hε
  filter_upwards [eventually_gt_atTop P.start, eventually_gt_atTop G.commonStart, clock,
    (G.gap_diverges e c hec).eventually_ge_atTop 1,
    (G.rate_diverges c).eventually_ge_atTop 1,
    (G.reference_diverges c).eventually comparison] with u hu hs hc hg hr h
  let g := P.referenceLog e u - P.referenceLog c u
  have hC := G.constant_positive
  have hscale : (1 + G.constant) * (M * P.referenceLog c u) ^ p ≤
      ε * Real.exp (P.referenceLog c u) := by
    rw [mul_pow, ← mul_assoc]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Real.abs_exp] using h)
  have hg0 : 0 ≤ g := zero_le_one.trans hg
  have hlarge : (1 + G.constant) * g ^ p ≤ ε * Real.exp (P.referenceLog c u) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0
      ((bound u hu).trans (mul_le_mul_of_nonneg_left hc hM)) p) (by positivity)).trans hscale
  constructor
  · have hgp : g ≤ g ^ p := by
      simpa only [pow_one] using pow_le_pow_right₀ (a := g) hg (show 1 ≤ p by unfold p; omega)
    exact hgp.trans ((le_mul_of_one_le_left (pow_nonneg hg0 p) (by linarith only [hC])).trans hlarge)
  · have room : (G.room true e).start < u := by rwa [G.common_start]
    have power : (1 + Real.log g) ^ G.polylogPower ≤ g ^ G.polylogPower := by
      have hh : 0 < g := zero_lt_one.trans_le hg
      exact pow_le_pow_left₀ (by linarith only [Real.log_nonneg (show 1 ≤ g from hg)])
        (by linarith only [Real.log_le_sub_one_of_pos hh]) _
    have bound : P.rate e u - P.rate c u ≤ G.constant * g ^ p := by
      refine (G.real_gap_bounds true e e c u room hec).2.trans ?_
      calc
        _ ≤ G.constant * g * g ^ G.polylogPower :=
          mul_le_mul_of_nonneg_left power (mul_nonneg hC.le hg0)
        _ = _ := by dsimp only [p]; rw [pow_succ]; ring
    refine bound.trans ?_
    exact (mul_le_mul_of_nonneg_right (show G.constant ≤ 1 + G.constant by linarith)
      (pow_nonneg hg0 p)).trans (hlarge.trans (le_mul_of_one_le_right (by positivity) hr))

/-- The comparison for a finite selection uses the maximum of the
individual thresholds. It is proved before forming the controlled family.
Source: 02-flags.tex:305–322,470–487 and 04-calculus.tex:46–57. -/
theorem of_finite [Finite ι] (T : ι → PacketTest F n b R)
    (rules : ∀ i, FollowsFreeRules (T i).path) : FamilyCapControl T := by
  intro d e c _ hec _ run ε hε
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (eventually_all.mpr fun i => member (T i) (rules i) hec run hε)
  exact ⟨U, fun i u hu _ => hU u hu i⟩

end Hilbert16.Blueprint.FamilyCapControl
