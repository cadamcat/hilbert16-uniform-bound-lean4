import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.ConstructionPackage
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.FlagPaths.Pending.GlobalRuleAt
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-! # Regular sequences

The construction of the free paths reads three properties of a selected sequence only: a free node of a
block comes after its dependent nodes, a free node before a dependent node exceeds its block-boundary
tower, and a capped increment is small against the scale of its cap child. A saturated sequence has them.
They also hold for sequences whose heights are not separated, like the values of tuned paths far beyond
their anchors.
Source: `02-flags.tex:51–71,288–350,467–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The properties of a selected sequence which the path construction and its estimates read.
Source: `02-flags.tex:51–71,305–322,467–493`. -/
structure RegularBlocks (A : FlagSequence F) : Prop where
  later : ∀ i j, i ∉ range F.freeNode → j ∈ range F.freeNode → SameHeight A i j → i < j
  tower : ∀ i, i ∈ range F.freeNode → ∀ hlt : i.val + 1 < m, succNode i hlt ∉ range F.freeNode →
    ∀ᶠ r in atTop, 0 < towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
      (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))
  cap : ∀ i, i ∈ range F.freeNode → ∀ hlt : i.val + 1 < m, ∀ d (c : Fin k), CapOwner A i d c →
    Tendsto (fun r => 2 * gapAt A r i (succNode i hlt) / A.scale r (F.freeNode c)) atTop (𝓝 0)

/-- A saturated sequence is regular. Source: `02-flags.tex:51–71,467–493`. -/
theorem _root_.Hilbert16.Blueprint.Saturated.regularBlocks {A : FlagSequence F} (hA : Saturated A) :
    RegularBlocks A where
  later i j hi hj same := (hA.2 i j hi hj same).1
  tower _ free hlt next := eventually_towerX_pos hA free hlt next
  cap i free hlt d c owner := by
    have h := tendsto_gap_div_child hA free hlt ⟨d, c, owner⟩
    rwa [(capOwner_unique (capChild_spec A ⟨d, c, owner⟩) owner).2] at h

namespace RegularBlocks

variable {A : FlagSequence F}

/-- A dependent node followed by a free node is the last dependent node of its block. -/
theorem last_dependent (hA : RegularBlocks A) {d : Fin m} (_hd : d ∉ range F.freeNode)
    {d₁ : Fin m} (hd₁ : d₁.val = d.val + 1) (hfree : d₁ ∈ range F.freeNode) :
    ∀ e, SameHeight A d e → e ∉ range F.freeNode → e ≤ d := by
  intro e he hedep
  by_contra hlt
  push Not at hlt
  have hd₁e : d₁ ≤ e := by
    simp only [Fin.lt_def] at hlt; rw [Fin.le_def]; omega
  have hdd₁ : d ≤ d₁ := by rw [Fin.le_def]; omega
  have hsame : SameHeight A d₁ e := (sameHeight_of_between A hdd₁ hd₁e he).2
  exact absurd hd₁e (not_le.2 (hA.later e d₁ hedep hfree (sameHeight_symm A hsame)))

/-- Every node strictly after a last dependent node and up to its leading child is free. -/
theorem free_of_between_leading (hA : RegularBlocks A) {d : Fin m} (_hd : d ∉ range F.freeNode)
    {d₁ : Fin m} (hd₁ : d₁.val = d.val + 1) (hfree : d₁ ∈ range F.freeNode)
    {c : Fin m} (hc : LeadingChild F d c) {e : Fin m} (hde : d < e) (hec : e ≤ c) :
    e ∈ range F.freeNode := by
  by_contra hedep
  have hsame : SameHeight A d e := (sameHeight_of_between A hde.le hec (sameHeight_leading A hc)).1
  exact absurd (last_dependent hA _hd hd₁ hfree e hsame hedep) (not_le.2 hde)

/-- The free nodes between a last dependent node and its leading child own a cap with that owner and
child. -/
theorem capOwner_of_between (hA : RegularBlocks A) {d : Fin m} (hd : d ∉ range F.freeNode)
    {d₁ : Fin m} (hd₁ : d₁.val = d.val + 1) (hfree : d₁ ∈ range F.freeNode)
    {c : Fin k} (hc : LeadingChild F d (F.freeNode c)) {i : Fin m} (hdi : d < i)
    (hic : i < F.freeNode c) : CapOwner A i d c :=
  ⟨(sameHeight_of_between A hdi.le hic.le (sameHeight_leading A hc)).1, hc, hic,
    last_dependent hA hd hd₁ hfree⟩

theorem eventually_goodIndex (hA : RegularBlocks A) (s : Fin m) :
    ∀ᶠ r in atTop, GoodIndex A s r := by
  have h1 : ∀ᶠ r in atTop, 1 < A.scale r s := (A.diverges s).eventually (eventually_gt_atTop 1)
  have h2 : ∀ᶠ r in atTop, ∀ i : Fin m, ∀ hlt : i.val + 1 < m,
      succNode i hlt ∈ range F.freeNode → 0 < gapAt A r i (succNode i hlt) := by
    refine eventually_all.2 fun i => ?_
    by_cases hlt : i.val + 1 < m
    · filter_upwards [eventually_gap_pos (A := A) (succNode_lt i hlt)] with r hr _ _
      exact hr
    · exact Eventually.of_forall fun r h => absurd h hlt
  have h3 : ∀ᶠ r in atTop, ∀ i : Fin m, i ∈ range F.freeNode → ∀ hlt : i.val + 1 < m,
      succNode i hlt ∉ range F.freeNode →
      0 < towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
        (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)) := by
    refine eventually_all.2 fun i => ?_
    by_cases hfree : i ∈ range F.freeNode
    · by_cases hlt : i.val + 1 < m
      · by_cases hn : succNode i hlt ∈ range F.freeNode
        · exact Eventually.of_forall fun r _ _ h => absurd hn h
        · filter_upwards [hA.tower i hfree hlt hn] with r hr _ _ _
          exact hr
      · exact Eventually.of_forall fun r _ h => absurd h hlt
    · exact Eventually.of_forall fun r h => absurd h hfree
  filter_upwards [h1, h2, h3] with r a b c
  exact ⟨a, b, c⟩

theorem tendsto_tau (hA : RegularBlocks A) (B : ℝ) (s : Fin m) {i : Fin m}
    (hfree : i ∈ range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ range F.freeNode) (hc : ∃ d c, CapOwner A i d c) :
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
      filter_upwards [hA.eventually_goodIndex s] with r hr
      exact nd_exp_le hr _ ⟨_, rfl⟩ _
    have : Tendsto (fun r => -((nd A B s r (F.freeNode (capChild A hc))).R
        (anchorAt A s r - B)) / 4) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hR).atBot_div_const (by norm_num)
    exact Real.tendsto_exp_atBot.comp this
  simpa using (hA.cap i hfree hlt _ _ (capChild_spec A hc)).max h2

/-- The explicit paths of a regular sequence pass through all its late values, follow the free rules of the sequence
at every complex argument with their own tunings, live on the half planes after their starts and have small tunings.
Source: `02-flags.tex:288–350,429–487`. -/
theorem exists_globalPaths (hA : RegularBlocks A) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) :
    ∃ (X : ExplicitFlagPaths A B) (q₀ : ℕ), (∀ q, X.subsequence q = q + q₀) ∧
      (∀ q, CleanRoom.TunedFreeRules (X.path q)) ∧
      (∀ q l, GlobalFreeNodeRule A (X.subsequence q) (X.path q) B (X.tuning q) l) ∧
      ∀ q, (X.path q).domain = {z | (X.path q).start < z.re} := by
  classical
  let s : Fin m := ⟨m - 1, by omega⟩
  have hs : s.val + 1 = m := by dsimp only [s]; omega
  have zero (l : Fin k) : Tendsto (fun r => (nd A B s r (F.freeNode l)).τ) atTop (𝓝 0) := by
    by_cases h : F.freeNode l ∈ range F.freeNode ∧ ∃ hlt : (F.freeNode l).val + 1 < m,
        succNode (F.freeNode l) hlt ∈ range F.freeNode ∧ ∃ d c, CapOwner A (F.freeNode l) d c
    · obtain ⟨hfree, hlt, hn, hc⟩ := h
      exact tendsto_tau hA B s hfree hlt hn hc
    · simp only [tau_of_not_capped h]
      exact tendsto_const_nhds
  have small : ∀ᶠ r in atTop, ∀ l, (nd A B s r (F.freeNode l)).τ ≤ 1 :=
    eventually_all.mpr fun l => (zero l).eventually_le_const one_pos
  obtain ⟨q₀, late⟩ := eventually_atTop.mp ((hA.eventually_goodIndex s).and small)
  have good (q : ℕ) : GoodIndex A s (q + q₀) := (late _ (by omega)).1
  refine ⟨{
    subsequence := fun q => q + q₀
    strictMono := fun a b h => by simpa using h
    smallest := s
    smallest_last := hs
    path := fun q => freePathAt hB hs (q + q₀) (good q)
    backstep := fun q => by
      change anchorAt A s (q + q₀) - B - 1 < anchorAt A s (q + q₀) - B
      linarith
    anchor_parameter := fun q => rfl
    anchors_diverge := (tendsto_anchorAt s).comp (tendsto_add_atTop_nat q₀)
    through_anchor := fun q i => nd_anchor (good q) hs i
    background_constant := fun q u => rfl
    dependent_uncapped := fun q i hi => uAnchor_dep hi
    tuning := fun q l => (nd A B s (q + q₀) (F.freeNode l)).τ
    tuning_zero := fun l => (zero l).comp (tendsto_add_atTop_nat q₀)
    rules := fun q l => rule_at hB hs (good q) l }, q₀, fun _ => rfl, fun q => ?_,
    fun q l => global_rule_at A B s hB hs (q + q₀) (good q) l, fun q => pathDomain_eq _ _ _ _ _⟩
  exact ⟨A, q + q₀, B, fun l => (nd A B s (q + q₀) (F.freeNode l)).τ,
    fun l => global_rule_at A B s hB hs (q + q₀) (good q) l, (late _ (by omega)).2⟩

/-- The explicit paths of a regular sequence pass through all its late values, follow the free rules at
every complex argument and have small tunings. Source: `02-flags.tex:288–350,429–487`. -/
theorem exists_paths (hA : RegularBlocks A) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) :
    ∃ (X : ExplicitFlagPaths A B) (q₀ : ℕ), (∀ q, X.subsequence q = q + q₀) ∧
      ∀ q, CleanRoom.TunedFreeRules (X.path q) := by
  obtain ⟨X, q₀, sub, tuned, -, -⟩ := exists_globalPaths hA hm hB
  exact ⟨X, q₀, sub, tuned⟩

#print axioms exists_globalPaths
#print axioms exists_paths

end RegularBlocks

end Hilbert16.FlagPaths
