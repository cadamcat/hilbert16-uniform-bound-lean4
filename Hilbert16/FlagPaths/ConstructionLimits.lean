import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-!
# Good indices eventually, and vanishing cap tunings

In a saturated sequence every index after some point is good: anchor gaps
are positive by the hierarchy, and a free node followed by a dependent node
lies at a strictly larger height, which makes the block-boundary input
positive. The cap tunings tend to zero by the saturation cut.
-/

noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem sq_le_exp {w : ℝ} (hw : 0 ≤ w) : w ^ 2 ≤ Real.exp w := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ w / 2 by linarith)
  have h2 : w ≤ Real.exp (w / 2) := by nlinarith
  have h3 : Real.exp w = Real.exp (w / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h3]
  exact pow_le_pow_left₀ hw h2 2

theorem tower_sq_le {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    ((Real.exp^[k]) (y ^ 2)) ^ 2 ≤ (Real.exp^[k + 2]) y := by
  have h1 : (Real.exp^[k]) (y ^ 2) ≤ (Real.exp^[k + 1]) y := by
    rw [Function.iterate_succ_apply]
    exact (Real.exp_monotone.iterate k) (sq_le_exp hy)
  have h0 : 0 ≤ (Real.exp^[k]) (y ^ 2) := (sq_nonneg y).trans (le_exp_iterate _ k)
  have hw : 0 ≤ (Real.exp^[k + 1]) y := hy.trans (le_exp_iterate _ _)
  calc ((Real.exp^[k]) (y ^ 2)) ^ 2 ≤ ((Real.exp^[k + 1]) y) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ Real.exp ((Real.exp^[k + 1]) y) := sq_le_exp hw
    _ = (Real.exp^[k + 2]) y := (Function.iterate_succ_apply' _ _ _).symm

variable {A : FlagSequence F}

theorem eventually_gap_pos {i j : Fin m} (hij : i < j) :
    ∀ᶠ r in atTop, 0 < gapAt A r i j := by
  filter_upwards [eventually_scale_lt A hij] with r hr
  unfold gapAt
  linarith [Real.log_lt_log (A.positive r j) hr]

theorem eventually_towerX_pos (hA : Saturated A) {i : Fin m} (hfree : i ∈ Set.range F.freeNode)
    (hlt : i.val + 1 < m) (hn : succNode i hlt ∉ Set.range F.freeNode) :
    ∀ᶠ r in atTop, 0 < towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
      (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)) := by
  set n := succNode i hlt
  set ℓ := chainLength (F := F) n
  set t := descendant (F := F) n ℓ
  have hin : i < n := succNode_lt i hlt
  have hℓ : 0 < ℓ := chainLength_pos hn
  have hsep : ∀ N : ℕ, ∀ᶠ r in atTop, (Real.exp^[N]) (A.scale r n) < A.scale r i := by
    rcases hA.1 i n hin with hs | hs
    · exact absurd (hA.2 n i hn hfree (sameHeight_symm A hs)).1 (not_lt.2 hin.le)
    · exact hs
  filter_upwards [hsep (ℓ + 2), eventually_scale_le A (descendant_ge (F := F) n ℓ)] with r h1 h2
  unfold towerX
  have hZt : 0 ≤ A.scale r t := (A.positive r t).le
  have e1 : ((Real.exp^[ℓ - 1]) (A.scale r t ^ 2)) ^ 2 ≤ (Real.exp^[ℓ + 1]) (A.scale r t) := by
    have := tower_sq_le hZt (ℓ - 1)
    rwa [show ℓ - 1 + 2 = ℓ + 1 by omega] at this
  have e2 : (Real.exp^[ℓ + 1]) (A.scale r t) ≤ (Real.exp^[ℓ + 1]) (A.scale r n) :=
    (Real.exp_monotone.iterate _) h2
  have e3 : (Real.exp^[ℓ + 1]) (A.scale r n) < Real.log (A.scale r i) := by
    have hpos : 0 < (Real.exp^[ℓ + 2]) (A.scale r n) := by
      rw [Function.iterate_succ_apply']; exact Real.exp_pos _
    have := Real.log_lt_log hpos h1
    rwa [Function.iterate_succ_apply', Real.log_exp] at this
  linarith

theorem eventually_goodIndex (hA : Saturated A) (B : ℝ) (s : Fin m) :
    ∀ᶠ r in atTop, GoodIndex A s r := by
  have h1 : ∀ᶠ r in atTop, 1 < A.scale r s := (A.diverges s).eventually (eventually_gt_atTop 1)
  have h2 : ∀ᶠ r in atTop, ∀ i : Fin m, ∀ hlt : i.val + 1 < m,
      succNode i hlt ∈ Set.range F.freeNode → 0 < gapAt A r i (succNode i hlt) := by
    refine eventually_all.2 fun i => ?_
    by_cases hlt : i.val + 1 < m
    · filter_upwards [eventually_gap_pos (A := A) (succNode_lt i hlt)] with r hr _ _
      exact hr
    · exact Eventually.of_forall fun r h => absurd h hlt
  have h3 : ∀ᶠ r in atTop, ∀ i : Fin m, i ∈ Set.range F.freeNode → ∀ hlt : i.val + 1 < m,
      succNode i hlt ∉ Set.range F.freeNode →
      0 < towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
        (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)) := by
    refine eventually_all.2 fun i => ?_
    by_cases hfree : i ∈ Set.range F.freeNode
    · by_cases hlt : i.val + 1 < m
      · by_cases hn : succNode i hlt ∈ Set.range F.freeNode
        · exact Eventually.of_forall fun r _ _ h => absurd hn h
        · filter_upwards [eventually_towerX_pos hA hfree hlt hn] with r hr _ _ _
          exact hr
      · exact Eventually.of_forall fun r _ h => absurd h hlt
    · exact Eventually.of_forall fun r h => absurd h hfree
  filter_upwards [h1, h2, h3] with r a b c
  exact ⟨a, b, c⟩

theorem tendsto_gap_div_child (hA : Saturated A) {i : Fin m} (hfree : i ∈ Set.range F.freeNode)
    (hlt : i.val + 1 < m) (hc : ∃ d c, CapOwner A i d c) :
    Tendsto (fun r => 2 * gapAt A r i (succNode i hlt) / A.scale r (F.freeNode (capChild A hc)))
      atTop (𝓝 0) := by
  set d := Classical.choose hc
  set c := capChild A hc
  have hown : CapOwner A i d c := capChild_spec A hc
  have hd : d ∉ Set.range F.freeNode := hown.2.1.1
  obtain ⟨-, hratio⟩ := hA.2 d i hd hfree hown.1
  obtain ⟨K, hK, hlog⟩ := eventually_log_le_leading A hown.2.1
  have hup : Tendsto (fun r => 2 * K * (Real.log (A.scale r i) / Real.log (A.scale r d)))
      atTop (𝓝 0) := by simpa using hratio.const_mul (2 * K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gap_pos (A := A) (succNode_lt i hlt)] with r hr
    exact div_nonneg (by linarith) (A.positive _ _).le
  · have hdz : ∀ᶠ r in atTop, 1 < A.scale r d := (A.diverges d).eventually (eventually_gt_atTop 1)
    have hnz : ∀ᶠ r in atTop, 1 ≤ A.scale r (succNode i hlt) :=
      (A.diverges _).eventually (eventually_ge_atTop 1)
    have hiz : ∀ᶠ r in atTop, 1 ≤ A.scale r i := (A.diverges _).eventually (eventually_ge_atTop 1)
    filter_upwards [hlog, hdz, hnz, hiz] with r h1 h2 h3 h4
    have hZc : 0 < A.scale r (F.freeNode c) := A.positive _ _
    have hld : 0 < Real.log (A.scale r d) := Real.log_pos h2
    have hln : 0 ≤ Real.log (A.scale r (succNode i hlt)) := Real.log_nonneg h3
    have hli : 0 ≤ Real.log (A.scale r i) := Real.log_nonneg h4
    have hg : gapAt A r i (succNode i hlt) ≤ Real.log (A.scale r i) := by
      unfold gapAt; linarith
    rw [div_le_iff₀ hZc]
    have : Real.log (A.scale r i) * Real.log (A.scale r d) ≤
        Real.log (A.scale r i) * (K * A.scale r (F.freeNode c)) :=
      mul_le_mul_of_nonneg_left h1 hli
    have e : 2 * K * (Real.log (A.scale r i) / Real.log (A.scale r d)) * A.scale r (F.freeNode c) =
        2 * (Real.log (A.scale r i) * (K * A.scale r (F.freeNode c))) / Real.log (A.scale r d) := by
      field_simp
    rw [e, le_div_iff₀ hld]
    nlinarith

theorem tendsto_anchorAt (s : Fin m) : Tendsto (anchorAt A s) atTop atTop := by
  unfold anchorAt
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (A.diverges s))

theorem tendsto_tau (hA : Saturated A) (B : ℝ) (s : Fin m) {i : Fin m}
    (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c) :
    Tendsto (fun r => (nd A B s r i).τ) atTop (𝓝 0) := by
  have e : ∀ r, (nd A B s r i).τ = capTau (gapAt A r i (succNode i hlt))
      (A.scale r (F.freeNode (capChild A hc)))
      ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) := by
    intro r; rw [nd_capped hfree hlt hn hc]
  simp only [e, capTau]
  have h2 : Tendsto (fun r => Real.exp (-((nd A B s r (F.freeNode (capChild A hc))).R
      (anchorAt A s r - B)) / 4)) atTop (𝓝 0) := by
    have hR : Tendsto (fun r => (nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))
        atTop atTop := by
      have hlow : Tendsto (fun r => Real.exp (anchorAt A s r - B)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_anchorAt s))
      refine tendsto_atTop_mono' _ ?_ hlow
      filter_upwards [eventually_goodIndex hA B s] with r hr
      exact nd_exp_le hr _ ⟨_, rfl⟩ _
    have : Tendsto (fun r => -((nd A B s r (F.freeNode (capChild A hc))).R
        (anchorAt A s r - B)) / 4) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hR).atBot_div_const (by norm_num)
    exact Real.tendsto_exp_atBot.comp this
  simpa using (tendsto_gap_div_child hA hfree hlt hc).max h2

end Hilbert16.FlagPaths
