import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphCrossLoss
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.OneRateLayers.Pending.CutoffEnteringAffine
import Hilbert16.OneRateLayers.Pending.EnteringExceptionalLog
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinDecay
/-! # Entering losses at the fixed graph sources -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.PackageProofs.FirstLeafProbeFamilies

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (T.test i)}

private theorem join_cost_pays_linear_reference (T : ControlledPacketTests F b R ι)
    (D ε : ℝ) (nonnegative : 0 ≤ D) (positive : 0 < ε) :
    ∃ L : ℝ, ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      L ≤ (T.test i).path.referenceLog j z.re →
      D * (T.test i).path.referenceLog j z.re ≤ ε * (T.test i).path.joinCost j z.re := by
  let N := T.polylogBound + 1
  let M := D * T.commonBound * (2 : ℝ) ^ N / ε
  obtain ⟨L, floor⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop (N + 1)).eventually_ge_atTop M)
  refine ⟨L, fun i sign j z room ready => ?_⟩
  let f := (T.test i).path.referenceLog j z.re
  have f1 : 1 < f := (T.test i).geometry.reference_positive sign j j z.re room.1
  have fp : 0 < f := by linarith
  have rate := (div_le_div_iff₀ positive (pow_pos fp (N + 1))).mp
    (show M ≤ Real.exp f / f ^ (N + 1) from floor f ready)
  have powBound : (1 + f) ^ N ≤ (2 : ℝ) ^ N * f ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have pay : D * f ≤ ε * (Real.exp f / (T.commonBound * (1 + f) ^ N)) := by
    rw [mul_div_assoc', le_div_iff₀ (mul_pos T.commonBound_positive (pow_pos (by linarith) _))]
    calc
      D * f * (T.commonBound * (1 + f) ^ N) ≤
          D * f * (T.commonBound * ((2 : ℝ) ^ N * f ^ N)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left powBound T.commonBound_positive.le)
          (mul_nonneg nonnegative fp.le)
      _ = D * T.commonBound * (2 : ℝ) ^ N * f ^ (N + 1) := by rw [pow_succ]; ring
      _ ≤ ε * Real.exp f := by simpa [mul_comm] using rate
  exact pay.trans (mul_le_mul_of_nonneg_left (probe_join_cost_lower T i sign j z room) positive.le)

private def nonnegativeRateGaps (T : ControlledPacketTests F b R ι) : List (RateExpression m × ℝ) := by
  classical
  exact (T.threshold.comparisons.filter (fun v => decide (RateGapExpression v.1))).map (fun v => (v.1, 0))

private theorem nonnegativeRateGaps_named (T : ControlledPacketTests F b R ι)
    {v : RateExpression m × ℝ} (mem : v ∈ nonnegativeRateGaps T) : RateGapExpression v.1 := by
  classical
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
  exact of_decide_eq_true (List.mem_filter.mp he).2

private theorem gap_comparison (T : ControlledPacketTests F b R ι) {p q : Fin m} (h : p < q) :
    (RateExpression.add (.logarithm p) (.mul (.constant (-1)) (.logarithm q)), 0) ∈
      nonnegativeRateGaps T := by
  classical
  obtain ⟨v, hv, existsGap⟩ := T.gap_comparisons p q h
  refine List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, ?_⟩, ?_⟩
  · exact decide_eq_true (Or.inr (Or.inr (Or.inl ⟨p, q, h, existsGap⟩)))
  · rw [existsGap]

private theorem join_entering_rate_tail (T : ControlledPacketTests F b R ι)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar T H ∧
      ∀ i sign p z, z ∈ ((T.test i).geometry.room sign p).collar →
        H.Ready (T.test i).path z.re → ∀ j, p < j →
          (T.test i).path.enteringExceptional j ≤ ε * (T.test i).path.joinCost p z.re + K := by
  obtain ⟨D, Dnonneg, logarithmic⟩ := controlled_enteringExceptional_le_log T
  obtain ⟨L, paid⟩ := join_cost_pays_linear_reference T D ε Dnonneg positive
  let logs := List.ofFn fun p : Fin m => (RateExpression.logarithm p, L)
  let H : RateThreshold m := ⟨logs ++ nonnegativeRateGaps T⟩
  refine ⟨D, H, Dnonneg, ?_, ?_⟩
  · intro v mem
    rcases List.mem_append.mp mem with fromLog | fromGap
    · obtain ⟨p, hp⟩ := List.mem_ofFn.mp fromLog
      exact Or.inl ⟨p, (congrArg Prod.fst hp).symm⟩
    · exact nonnegativeRateGaps_named T fromGap
  · intro i sign p z collar ready j later
    let U := T.test i
    have p_lt_j : p.val < j.val := Fin.lt_def.mp later
    have jpos : 0 < j.val := (Nat.zero_le p.val).trans_lt p_lt_j
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    have p_le_prev : p ≤ prev := Fin.le_def.mpr (by dsimp [prev]; omega)
    have limits : U.path.referenceLog prev z.re ≤ U.path.referenceLog p z.re := by
      rcases lt_or_eq_of_le p_le_prev with lt | eq
      · have gap := ready _ (List.mem_append_right logs (gap_comparison T lt))
        simp only [RateExpression.eval] at gap
        linarith
      · rw [eq]
    have fpos := U.geometry.reference_positive sign p prev z.re collar.1.1
    have logle := Real.log_le_sub_one_of_pos (show 0 < U.path.referenceLog prev z.re by linarith)
    have start : U.geometry.commonStart < z.re := by
      rw [← U.geometry.common_start sign p]
      exact collar.1.1
    have Ebound := logarithmic i j jpos z.re start
    have logBound : Real.log (U.path.referenceLog prev z.re) ≤ U.path.referenceLog p z.re := by
      linarith
    have enter : U.path.enteringExceptional j ≤ D + D * U.path.referenceLog p z.re :=
      Ebound.trans (add_le_add (le_refl D) (mul_le_mul_of_nonneg_left logBound Dnonneg))
    have high : L ≤ U.path.referenceLog p z.re :=
      ready _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨p, rfl⟩))
    exact enter.trans (by linarith [paid i sign p z collar.1 high])

/-- The original numerical self-source estimates give the entering costs at both cutoff
and join sources. The added join comparisons are a logarithm floor and nonnegative gaps.
Source: `02-flags.tex:793–805`; `03-separation.tex:149–158,174–204`; `04-calculus.tex:407–429`. -/
theorem graphRateEnteringCosts_of_source (B : DifferentiatedPacketBounds T E)
    (self : NumericalSourceLossesOn E B) : GraphRateEnteringCosts T B := by
  obtain ⟨a, a_nonnegative, affine⟩ := cutoff_enteringExceptional_le_affine_of_scale T B.toUniformPacketBounds
  intro ε positive
  let δ := ε / (a + 1)
  have denom : 0 < a + 1 := by linarith
  have δpos : 0 < δ := div_pos positive denom
  have small : a * δ ≤ ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_le_iff₀ denom]
    nlinarith
  obtain ⟨K₀, H₀, K₀pos, far₀, loss⟩ := self δ δpos
  obtain ⟨K₁, H₁, _, far₁, joinLoss⟩ := join_entering_rate_tail T ε positive
  refine ⟨max (a + a * K₀) K₁, ⟨H₀.comparisons ++ H₁.comparisons⟩, ?_, ?_⟩
  · intro v mem
    exact (List.mem_append.mp mem).elim (far₀ v) (far₁ v)
  · intro K H larger extra baseline
    refine ⟨?_, ?_⟩
    · intro src cutoff z active ready sign j below outside
      have hdom := PacketSourceIndex.mem_room_of_mem_active active
      have late := (T.test src.member).cut_le_re_of_mem_room hdom
      have hcost := src.term.cost_positive z hdom (PacketSourceIndex.ready_of_mem_active active)
        (PacketSourceIndex.value_ne_zero_of_mem_active active)
      have baseReady : (⟨B.threshold.comparisons ++ H₀.comparisons⟩ : RateThreshold m).Ready
          (T.test src.member).path z.re := by
        intro v mem
        rcases List.mem_append.mp mem with base | numeric
        · exact ready v (baseline v base)
        · exact ready v (extra v (List.mem_append_left _ numeric))
      have estimate := affine src cutoff z active late (δ * src.term.cost z + K₀)
        (add_nonneg (mul_nonneg δpos.le hcost.le) K₀pos)
        (fun l hl => loss.cutoff_scale_loss src cutoff src.sign src.band l hl z active baseReady hdom)
        sign j below outside
      exact estimate.trans (by nlinarith [mul_le_mul_of_nonneg_right small hcost.le,
        (le_max_left (a + a * K₀) K₁).trans larger])
    · intro src p isJoin z active ready sign j later _ _
      exact (joinLoss src.member src.sign p z (graph_source_join_collar T src isJoin active)
        (fun v mem => ready v (extra v (List.mem_append_right _ mem))) j later).trans
        (add_le_add (le_refl _) ((le_max_right (a + a * K₀) K₁).trans larger))

/-- A rate-and-gap entering event also supplies the frame's ordinary named-threshold
event. Source: `04-calculus.tex:59–77,407–429`. -/
theorem GraphRateEnteringCosts.frame {B : DifferentiatedPacketBounds T E}
    (enter : GraphRateEnteringCosts T B) : NumericalChartFrameEnteringCosts T B := by
  intro ε positive
  obtain ⟨K, H, far, event⟩ := enter ε positive
  exact ⟨max K 0, H, far.expressions, fun c G larger extra =>
    ⟨(le_max_right K 0).trans larger, event c G ((le_max_left K 0).trans larger) extra⟩⟩

#print axioms graphRateEnteringCosts_of_source
#print axioms GraphRateEnteringCosts.frame

end Hilbert16.CleanRoom
