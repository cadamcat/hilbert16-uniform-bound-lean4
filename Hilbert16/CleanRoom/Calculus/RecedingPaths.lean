import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.Calculus.EarlierColumnTower
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.InterleavedFlags
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.CleanRoom.Calculus.RegularRealControl
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealBlockEnd
import Hilbert16.FlagPaths.RealCapped
import Hilbert16.FlagPaths.RealDependent
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.Tail
/-! # Explicit paths with receding anchors

Let a regular sequence carry a height separated sequence in its even places and a saturated one in its odd places.
Its explicit paths, read a growing time before their anchors, have values which form one more selected sequence with
the heights of the even part. With the saturated sequence in the odd places it is again regular: the dependent nodes
of a block come first by the odd part, the towers are positive by the tower rules, and the capped gaps are small by
the capped rules with small tunings. The same paths about the earlier columns are explicit paths of it, and they pass
through the late terms of the even part the growing times after their anchors.
Source: `02-flags.tex:17–71,288–350,429–493`; `03-separation.tex:911–919,959–980`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.CleanRoom.EarlierColumn
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A leading chain to a free node has the length and the end of the chain of descendants of its first node. -/
theorem chainLength_eq_of_chain {length : ℕ} {chain : Fin (length + 1) → Fin m}
    (hlink : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ))
    (hfree : chain (Fin.last length) ∈ Set.range F.freeNode) :
    chainLength (F := F) (chain 0) = length ∧ descendant (F := F) (chain 0) length = chain (Fin.last length) := by
  have last : chain (Fin.last length) = descendant (F := F) (chain 0) length := chain_eq_descendant hlink length le_rfl
  refine ⟨le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_), last.symm⟩
  · exact chainLength_min (F := F) (chain 0) h (last ▸ hfree)
  · have hc := chainLength_spec (F := F) (chain 0)
    have e := chain_eq_descendant hlink (chainLength (F := F) (chain 0)) h.le
    have dep := (hlink ⟨chainLength (F := F) (chain 0), h⟩).1
    rw [Fin.castSucc_mk, e] at dep
    exact dep hc

/-- A cap owner of an interleaving with a saturated odd part is a cap owner of the odd part. -/
theorem capOwner_odd {E S : FlagSequence F} (sat : Saturated S) (limit : E.backgroundLimit = S.backgroundLimit)
    {i d : Fin m} {c : Fin k} (hi : i ∈ Set.range F.freeNode) (owner : CapOwner (interleaveFlags E S limit) i d c) :
    CapOwner S i d c := by
  have same {a b : Fin m} (h : SameHeight (interleaveFlags E S limit) a b) : SameHeight S a b :=
    ((sameHeight_interleaveFlags E S limit a b).1 h).2
  refine ⟨same owner.1, owner.2.1, owner.2.2.1, fun e he dep => ?_⟩
  by_contra later
  have de : d < e := not_le.mp later
  have ei : e < i := (sat.2 e i dep hi (sameHeight_trans S (sameHeight_symm S he) (same owner.1))).1
  exact later (owner.2.2.2 e (sameHeight_of_between _ de.le ei.le owner.1).1 dep)

/-- On a regular sequence the node after a capped free node is free. -/
theorem _root_.Hilbert16.FlagPaths.RegularBlocks.succ_free_of_capOwner {A : FlagSequence F} (hA : RegularBlocks A) {i d : Fin m} {c : Fin k}
    (hi : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m) (owner : CapOwner A i d c) :
    succNode i hlt ∈ Set.range F.freeNode := by
  have before : d < i := hA.later d i owner.2.1.1 hi owner.1
  have next : d.val + 1 < m := by have := i.isLt; rw [Fin.lt_def] at before; omega
  have nextLe : succNode d next ≤ i := by
    rw [Fin.lt_def] at before
    rw [Fin.le_def]
    change d.val + 1 ≤ i.val
    omega
  have nextFree : succNode d next ∈ Set.range F.freeNode := by
    by_contra dep
    have h := owner.2.2.2 _ (sameHeight_of_between A (succNode_lt d next).le nextLe owner.1).1 dep
    exact absurd (succNode_lt d next) (not_lt.mpr h)
  have after : d < succNode i hlt := before.trans (succNode_lt i hlt)
  have upTo : succNode i hlt ≤ F.freeNode c := by
    have := owner.2.2.1
    rw [Fin.lt_def] at this
    rw [Fin.le_def]
    change i.val + 1 ≤ _
    omega
  exact hA.free_of_between_leading owner.2.1.1 rfl nextFree owner.2.1 after upTo

/-- The node after the last one follows the exponential clock at every column after the start. -/
theorem last_referenceLog {A : FlagSequence F} {q : ℕ} {P : FreePath F} {B : ℝ} {tuning : Fin k → ℝ}
    (rules : ∀ l, GlobalFreeNodeRule A q P B tuning l) {s : Fin m} (hs : s.val + 1 = m) {a : ℝ}
    (late : P.start < a) : P.referenceLog s a = Real.exp a := by
  obtain ⟨l, rfl⟩ := last_mem_range (F := F) hs
  rcases rules l with ⟨-, formula⟩ | ⟨next, hnext, -⟩ | ⟨length, chain, terminal, -, h0, -⟩
  · have h := (formula (a : ℂ)).1
    rw [freePath_freeLog_ofReal P a late l, ← Complex.ofReal_exp] at h
    exact Complex.ofReal_injective h
  · have := (F.freeNode next).isLt
    omega
  · have := (chain 0).isLt
    omega

/-- A tower rule makes the tower value positive at every column after the start. -/
theorem towerX_pos_at {P : FreePath F} {l terminal : Fin k} {length : ℕ} {x₀ : ℝ} (positive : 0 < x₀)
    (formula : ∀ z : ℂ, P.freeLog z l = ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
      (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))) {a : ℝ} (late : P.start < a) :
    0 < towerX (P.scale (F.freeNode l) a) (P.scale (F.freeNode terminal) a) length := by
  have h : ((P.referenceLog (F.freeNode l) a : ℝ) : ℂ) =
      ((((Real.exp^[length - 1]) (Real.exp (P.referenceLog (F.freeNode terminal) a) ^ 2)) ^ 2 +
        x₀ * Real.exp (a - P.anchor) : ℝ) : ℂ) := by
    rw [← freePath_freeLog_ofReal P a late l, formula, freePath_freeLog_ofReal P a late terminal]
    push_cast
    rw [← EarlierColumn.complex_exp_iterate_ofReal]
    push_cast
    try rfl
  have h' := Complex.ofReal_injective h
  unfold towerX FreePath.scale
  rw [Real.log_exp, h']
  have := mul_pos positive (Real.exp_pos (a - P.anchor))
  linarith

/-- A capped rule keeps the gap at every column after the start between zero and the tuned child scale. -/
theorem cappedGap_at {P : FreePath F} {l next child : Fin k} {t x₀ : ℝ} (ht : 0 < t) (hx : 0 < x₀)
    (formula : ∀ z : ℂ, P.freeLog z l = P.freeLog z next + (t : ℂ) * Complex.exp (P.freeLog z child) *
      (1 - Complex.exp (-((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)) / ((t : ℂ) * Complex.exp (P.freeLog z child))))))
    {a : ℝ} (late : P.start < a) :
    0 ≤ P.referenceLog (F.freeNode l) a - P.referenceLog (F.freeNode next) a ∧
      P.referenceLog (F.freeNode l) a - P.referenceLog (F.freeNode next) a ≤
        t * Real.exp (P.referenceLog (F.freeNode child) a) := by
  have hY : 0 < t * Real.exp (P.referenceLog (F.freeNode child) a) := mul_pos ht (Real.exp_pos _)
  have hX : 0 < x₀ * Real.exp (a - P.anchor) := mul_pos hx (Real.exp_pos _)
  have h : ((P.referenceLog (F.freeNode l) a : ℝ) : ℂ) = ((P.referenceLog (F.freeNode next) a +
      t * Real.exp (P.referenceLog (F.freeNode child) a) * (1 - Real.exp (-(x₀ * Real.exp (a - P.anchor) /
        (t * Real.exp (P.referenceLog (F.freeNode child) a))))) : ℝ) : ℂ) := by
    rw [← freePath_freeLog_ofReal P a late l, formula, freePath_freeLog_ofReal P a late next,
      freePath_freeLog_ofReal P a late child]
    push_cast
    try rfl
  have eq := Complex.ofReal_injective h
  have e1 : Real.exp (-(x₀ * Real.exp (a - P.anchor) / (t * Real.exp (P.referenceLog (F.freeNode child) a)))) < 1 :=
    (Real.exp_lt_exp.mpr (neg_neg_of_pos (div_pos hX hY))).trans_eq Real.exp_zero
  have e0 := Real.exp_pos (-(x₀ * Real.exp (a - P.anchor) / (t * Real.exp (P.referenceLog (F.freeNode child) a))))
  rw [eq]
  constructor
  · have := mul_pos hY (sub_pos.mpr e1)
    linarith
  · have := mul_pos hY e0
    nlinarith

/-- Let a regular sequence carry a height separated sequence `E` in its even places and a saturated sequence in its
odd places. Then there are a subsequence `τ` of `E`, one more selected sequence `A'` with the limit of the backgrounds
of the saturated one, regular when interleaved with it, and explicit paths of the interleaving with the given backstep,
tuned, through its even places, whose free points `q` after the anchors are the free scales of `E` at `τ q`.
Source: `02-flags.tex:17–71,288–350,429–493`; `03-separation.tex:911–919,959–980`. -/
theorem exists_recedingPaths {E S : FlagSequence F} (sat : Saturated S) (limit : E.backgroundLimit = S.backgroundLimit)
    (separated : HeightSeparated E) (regular : RegularBlocks (interleaveFlags E S limit)) (hm : 0 < m) {B : ℝ}
    (hB : 0 < B) :
    ∃ (τ : ℕ → ℕ) (A' : FlagSequence F) (limit' : A'.backgroundLimit = S.backgroundLimit)
      (X : ExplicitFlagPaths (interleaveFlags A' S limit') B),
      StrictMono τ ∧ RegularBlocks (interleaveFlags A' S limit') ∧ (∀ q, X.subsequence q = 2 * q) ∧
      (∀ q, TunedFreeRules (X.path q)) ∧
      (∀ q l, GlobalFreeNodeRule (interleaveFlags A' S limit') (X.subsequence q) (X.path q) B (X.tuning q) l) ∧
      (∀ q l, F.SmallTuning (X.tuning q l)) ∧
      ∀ q, pathFreePoint (X.path q) ((X.path q).anchor + q) = fun l => E.scale (τ q) (F.freeNode l) := by
  classical
  let A₀ := interleaveFlags E S limit
  have hA₀ : RegularBlocks A₀ := regular
  obtain ⟨B_bg, hB_bg, hbg_all⟩ := flagSequence_background_bound A₀
  let B_q : ℕ → ℝ := fun q => (q : ℝ) + B
  have hB_q : ∀ q, 0 ≤ B_q q := fun q => by dsimp only [B_q]; positivity
  choose X_fam q₀ sub tunedF globF domF using fun q => hA₀.exists_globalPaths hm (hB_q q)
  let V_fam : ∀ q, ControlledPathVariations (X_fam q) 1 := fun q => constantVariations hB_bg hbg_all (X_fam q) (domF q)
  let a_fn : ℕ → ℕ → ℝ := fun q n => ((X_fam q).path n).anchor - (q : ℝ)
  have hstart_lt_a : ∀ q n, startOf (V_fam q) n < a_fn q n := by
    intro q n
    change ((X_fam q).path n).anchor - ((q : ℝ) + B) < ((X_fam q).path n).anchor - (q : ℝ)
    linarith
  have hp_start_back : ∀ q n, ((X_fam q).path n).start < a_fn q n - B := by
    intro q n
    have h1 := (X_fam q).backstep n
    change ((X_fam q).path n).start < ((X_fam q).path n).anchor - ((q : ℝ) + B) at h1
    change ((X_fam q).path n).start < ((X_fam q).path n).anchor - (q : ℝ) - B
    linarith
  have hp_start_a : ∀ q n, ((X_fam q).path n).start < a_fn q n := fun q n => by linarith [hp_start_back q n]
  have ha_le_anc : ∀ q n, a_fn q n ≤ ((X_fam q).path n).anchor := by
    intro q n
    change ((X_fam q).path n).anchor - (q : ℝ) ≤ _
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  let GoodAimedN : ℕ → ℕ → Prop := fun q n =>
    max (Real.log (aimedCoeffBound A₀ B_bg)) (2 * ((q : ℝ) + 1)) ≤ a_fn q n ∧
    (tuningMass (X_fam q) n ≤ 1 / ((q : ℝ) + 1) ∧ ∀ l, F.SmallTuning ((X_fam q).tuning n l)) ∧
    (∀ i : Fin m, ∀ u : ℝ, startOf (V_fam q) n < u →
      Real.exp u ≤ ((X_fam q).path n).referenceLog i u ∧ 0 < deriv (((X_fam q).path n).referenceLog i) u) ∧
    (∀ i j : Fin m, i ≤ j → ((X_fam q).path n).referenceLog j (a_fn q n) ≤
      ((X_fam q).path n).referenceLog i (a_fn q n)) ∧
    (∀ i j : Fin m, i < j → (q : ℝ) ≤ ((X_fam q).path n).referenceLog i (a_fn q n) -
      ((X_fam q).path n).referenceLog j (a_fn q n)) ∧
    (∀ i j : Fin m, i < j → ¬ SameHeight E i j →
      (Real.exp^[towerBoundSteps m i + q]) (E.scale ((X_fam q).subsequence n / 2) j) <
        E.scale ((X_fam q).subsequence n / 2) i)
  have hev_good : ∀ q, ∀ᶠ n in atTop, GoodAimedN q n := by
    intro q
    have hall : ∀ i : Fin m, Good (V_fam q) 1 i := hA₀.good_all (V := V_fam q) le_rfl le_rfl
    have hev1 : ∀ᶠ n in atTop, max (Real.log (aimedCoeffBound A₀ B_bg)) (2 * ((q : ℝ) + 1)) ≤ a_fn q n := by
      have hdiv : Tendsto (a_fn q) atTop atTop := by
        simpa [a_fn, sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(q : ℝ)) (X_fam q).anchors_diverge
      exact hdiv.eventually_ge_atTop _
    have hev2 : ∀ᶠ n in atTop,
        tuningMass (X_fam q) n ≤ 1 / ((q : ℝ) + 1) ∧ ∀ l, F.SmallTuning ((X_fam q).tuning n l) := by
      have hlt := (tendsto_order.1 (tendsto_tuningMass (X := X_fam q))).2 (1 / ((q : ℝ) + 1)) (by positivity)
      exact (hlt.mono fun _ h => h.le).and (X_fam q).eventually_smallTuning
    have hev3 : ∀ᶠ n in atTop, ∀ i : Fin m, ∀ u : ℝ, startOf (V_fam q) n < u →
        Real.exp u ≤ ((X_fam q).path n).referenceLog i u ∧ 0 < deriv (((X_fam q).path n).referenceLog i) u := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨n₀, hn₀⟩ := (hall i).exp_le.and (rate_pos (hall i))
      exact eventually_atTop.2 ⟨n₀, hn₀⟩
    have hev4 : ∀ᶠ n in atTop, ∀ i j : Fin m, i ≤ j →
        ((X_fam q).path n).referenceLog j (a_fn q n) ≤ ((X_fam q).path n).referenceLog i (a_fn q n) := by
      have hp : ∀ p : Fin m × Fin m, ∀ᶠ n in atTop, p.1 ≤ p.2 →
          ((X_fam q).path n).referenceLog p.2 (a_fn q n) ≤ ((X_fam q).path n).referenceLog p.1 (a_fn q n) := by
        intro p
        by_cases hle : p.1 ≤ p.2
        · obtain ⟨n₀, hn₀⟩ := value_le_of_le hle (hall p.1)
          exact eventually_atTop.2 ⟨n₀, fun n hn _ => hn₀ n hn (a_fn q n) (hstart_lt_a q n)⟩
        · exact Eventually.of_forall fun _ h => absurd h hle
      exact (eventually_all.2 hp).mono fun n hn i j hij => hn (i, j) hij
    have hev5 : ∀ᶠ n in atTop, ∀ i j : Fin m, i < j →
        (q : ℝ) ≤ ((X_fam q).path n).referenceLog i (a_fn q n) - ((X_fam q).path n).referenceLog j (a_fn q n) := by
      have hp : ∀ p : Fin m × Fin m, ∀ᶠ n in atTop, p.1 < p.2 →
          (q : ℝ) ≤ ((X_fam q).path n).referenceLog p.1 (a_fn q n) -
            ((X_fam q).path n).referenceLog p.2 (a_fn q n) := by
        intro p
        by_cases hlt : p.1 < p.2
        · obtain ⟨n₀, hn₀⟩ := (hall p.1).gap_large p.2 hlt (q : ℝ)
          exact eventually_atTop.2 ⟨n₀, fun n hn _ => hn₀ n hn (a_fn q n) (hstart_lt_a q n)⟩
        · exact Eventually.of_forall fun _ h => absurd h hlt
      exact (eventually_all.2 hp).mono fun n hn i j hij => hn (i, j) hij
    have hev6 : ∀ᶠ n in atTop, ∀ i j : Fin m, i < j → ¬ SameHeight E i j →
        (Real.exp^[towerBoundSteps m i + q]) (E.scale ((X_fam q).subsequence n / 2) j) <
          E.scale ((X_fam q).subsequence n / 2) i := by
      have half : Tendsto (fun n => (X_fam q).subsequence n / 2) atTop atTop :=
        tendsto_half_nat.comp (X_fam q).strictMono.tendsto_atTop
      have hp : ∀ p : Fin m × Fin m, ∀ᶠ n in atTop, p.1 < p.2 → ¬ SameHeight E p.1 p.2 →
          (Real.exp^[towerBoundSteps m p.1 + q]) (E.scale ((X_fam q).subsequence n / 2) p.2) <
            E.scale ((X_fam q).subsequence n / 2) p.1 := by
        intro p
        by_cases hcond : p.1 < p.2 ∧ ¬ SameHeight E p.1 p.2
        · rcases separated p.1 p.2 hcond.1 with hs | hsep
          · exact absurd hs hcond.2
          · exact (half.eventually (hsep (towerBoundSteps m p.1 + q))).mono fun _ h _ _ => h
        · exact Eventually.of_forall fun _ h1' h2' => absurd ⟨h1', h2'⟩ hcond
      exact (eventually_all.2 hp).mono fun n hn i j hij hns => hn (i, j) hij hns
    filter_upwards [hev1, hev2, hev3, hev4, hev5, hev6] with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hex_step : ∀ q M : ℕ, ∃ n : ℕ, GoodAimedN q n ∧ M < (X_fam q).subsequence n ∧
      (X_fam q).subsequence n % 2 = 0 := by
    intro q M
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hev_good q).and ((X_fam q).strictMono.tendsto_atTop.eventually_gt_atTop M))
    by_cases even : (X_fam q).subsequence N % 2 = 0
    · exact ⟨N, (hN N le_rfl).1, (hN N le_rfl).2, even⟩
    · refine ⟨N + 1, (hN (N + 1) (by omega)).1, (hN (N + 1) (by omega)).2, ?_⟩
      rw [sub q (N + 1)]
      rw [sub q N] at even
      omega
  let n_seq : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_step 0 0))
    (fun q prev => Classical.choose (hex_step (q + 1) ((X_fam q).subsequence prev)))
  have hn_spec : ∀ q, GoodAimedN q (n_seq q) ∧ (X_fam q).subsequence (n_seq q) % 2 = 0 := by
    intro q
    cases q with
    | zero => exact ⟨(Classical.choose_spec (hex_step 0 0)).1, (Classical.choose_spec (hex_step 0 0)).2.2⟩
    | succ q =>
      exact ⟨(Classical.choose_spec (hex_step (q + 1) ((X_fam q).subsequence (n_seq q)))).1,
        (Classical.choose_spec (hex_step (q + 1) ((X_fam q).subsequence (n_seq q)))).2.2⟩
  let σ₀ : ℕ → ℕ := fun q => (X_fam q).subsequence (n_seq q)
  have hσ₀ : StrictMono σ₀ := by
    refine strictMono_nat_of_lt_succ fun q => ?_
    exact (Classical.choose_spec (hex_step (q + 1) ((X_fam q).subsequence (n_seq q)))).2.1
  let τ : ℕ → ℕ := fun q => σ₀ q / 2
  have hσ₀_even : ∀ q, σ₀ q = 2 * τ q := fun q => by have := (hn_spec q).2; dsimp only [τ, σ₀] at this ⊢; omega
  have hτ : StrictMono τ := by
    intro a b h
    have := hσ₀ h
    rw [hσ₀_even a, hσ₀_even b] at this
    omega
  have hA₀_even : ∀ q, A₀.scale (σ₀ q) = E.scale (τ q) := fun q => by
    rw [hσ₀_even q]
    exact interleaveFlags_even E S limit (τ q)
  let P_sel : ℕ → FreePath F := fun q => (X_fam q).path (n_seq q)
  let a_sel : ℕ → ℝ := fun q => a_fn q (n_seq q)
  have hgood : ∀ q, GoodAimedN q (n_seq q) := fun q => (hn_spec q).1
  have ha_ge_max : ∀ q : ℕ, max (Real.log (aimedCoeffBound A₀ B_bg)) (2 * ((q : ℝ) + 1)) ≤ a_sel q :=
    fun q => (hgood q).1
  have ha_ge_2q : ∀ q : ℕ, 2 * ((q : ℝ) + 1) ≤ a_sel q := fun q => (le_max_right _ _).trans (ha_ge_max q)
  have ha_ge_q : ∀ q : ℕ, (q : ℝ) ≤ a_sel q := by
    intro q
    have h := ha_ge_2q q
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have hC_exp : ∀ q, aimedCoeffBound A₀ B_bg ≤ Real.exp (a_sel q) := by
    intro q
    have hCpos : 0 < aimedCoeffBound A₀ B_bg := by
      unfold aimedCoeffBound
      have : 0 ≤ ∑ i : Fin m, ∑ r : Fin m, |F.coefficient i r| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    rw [← Real.exp_log hCpos]
    exact Real.exp_le_exp.2 ((le_max_left _ _).trans (ha_ge_max q))
  have A'_div : ∀ i : Fin m, Tendsto (fun q => Real.exp ((P_sel q).referenceLog i (a_sel q))) atTop atTop := by
    intro i
    refine tendsto_atTop_mono (fun q => ?_) tendsto_natCast_atTop_atTop
    have hexp_u := ((hgood q).2.2.1 i (a_sel q) (hstart_lt_a q (n_seq q))).1
    have hq_le := ha_ge_q q
    have hu_exp : a_sel q ≤ Real.exp (a_sel q) := by linarith [Real.add_one_le_exp (a_sel q)]
    have hr_exp : (P_sel q).referenceLog i (a_sel q) ≤ Real.exp ((P_sel q).referenceLog i (a_sel q)) := by
      linarith [Real.add_one_le_exp ((P_sel q).referenceLog i (a_sel q))]
    linarith
  have A'_hier : ∀ i j : Fin m, i < j → Tendsto (fun q => Real.exp ((P_sel q).referenceLog j (a_sel q)) /
      Real.exp ((P_sel q).referenceLog i (a_sel q))) atTop (𝓝 0) := by
    intro i j hij
    have hlim : Tendsto (fun q : ℕ => Real.exp (-(q : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun q => div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (fun q => ?_) hlim
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.2
    have hgap := (hgood q).2.2.2.2.1 i j hij
    linarith
  let A' : FlagSequence F :=
    { scale := fun q i => Real.exp ((P_sel q).referenceLog i (a_sel q))
      positive := fun _ _ => Real.exp_pos _
      diverges := A'_div
      hierarchy := A'_hier
      background := fun q => A₀.background (σ₀ q)
      backgroundLimit := A₀.backgroundLimit
      background_converges := A₀.background_converges.comp hσ₀.tendsto_atTop
      exact_dependency := by
        intro q i hi
        rw [Real.log_exp, (P_sel q).dependent_agreement i (a_sel q) (hp_start_a q (n_seq q)) hi,
          (X_fam q).background_constant (n_seq q) (a_sel q)] }
  have hscale_le_A₀ : ∀ q i, A'.scale q i ≤ A₀.scale (σ₀ q) i := by
    intro q i
    have hmono : MonotoneOn ((P_sel q).referenceLog i) (Ici (a_sel q)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact ((P_sel q).referenceLog_smooth i).continuous.continuousOn
      · exact (((P_sel q).referenceLog_smooth i).differentiable (by simp)).differentiableOn
      · intro x hx
        rw [interior_Ici] at hx
        exact (((hgood q).2.2.1 i x (lt_trans (hstart_lt_a q (n_seq q)) hx)).2).le
    have hle := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (ha_le_anc q (n_seq q))) (ha_le_anc q (n_seq q))
    rw [(X_fam q).through_anchor (n_seq q) i] at hle
    calc A'.scale q i = Real.exp ((P_sel q).referenceLog i (a_sel q)) := rfl
      _ ≤ Real.exp (Real.log (A₀.scale (σ₀ q) i)) := Real.exp_le_exp.2 hle
      _ = A₀.scale (σ₀ q) i := Real.exp_log (A₀.positive (σ₀ q) i)
  have hA₀_le_tower : ∀ q j, A₀.scale (σ₀ q) j ≤ (Real.exp^[towerBoundSteps m j]) (A'.scale q j) := by
    intro q j
    refine scale_le_towerBound A₀ hB_bg (hbg_all (σ₀ q)) (hp_start_a q (n_seq q)) (ha_le_anc q (n_seq q))
      ((X_fam q).through_anchor (n_seq q)) (globF q (n_seq q)) (fun l => ?_) (hC_exp q) ?_
      (fun i => ((hgood q).2.2.1 i (a_sel q) (hstart_lt_a q (n_seq q))).1) ((hgood q).2.2.2.1) j
    · have h1 : (X_fam q).tuning (n_seq q) l ≤ tuningMass (X_fam q) (n_seq q) :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun l' => |(X_fam q).tuning (n_seq q) l'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
      have h2 := (hgood q).2.1.1
      have h3 : 1 / ((q : ℝ) + 1) ≤ 1 := div_le_self zero_le_one (by
        have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q; linarith)
      linarith
    · have hdiff : (P_sel q).anchor - a_sel q = (q : ℝ) := by
        change (P_sel q).anchor - ((P_sel q).anchor - (q : ℝ)) = _
        ring
      rw [hdiff]
      exact Real.exp_le_exp.2 (ha_ge_q q)
  have hscale_ord : ∀ q (i j : Fin m), i ≤ j → A'.scale q j ≤ A'.scale q i :=
    fun q i j hij => Real.exp_le_exp.2 ((hgood q).2.2.2.1 i j hij)
  have hsep_lt : ∀ (i j : Fin m), i < j → ¬ SameHeight E i j →
      ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A'.scale q j) < A'.scale q i := by
    intro i j hij hns N
    refine eventually_atTop.2 ⟨N, fun q hq => ?_⟩
    have hstep_q : (Real.exp^[towerBoundSteps m i + q]) (A₀.scale (σ₀ q) j) < A₀.scale (σ₀ q) i := by
      rw [hA₀_even q]
      exact (hgood q).2.2.2.2.2 i j hij hns
    have hchain : (Real.exp^[towerBoundSteps m i]) ((Real.exp^[q]) (A'.scale q j)) <
        (Real.exp^[towerBoundSteps m i]) (A'.scale q i) := by
      rw [← Function.iterate_add_apply]
      calc (Real.exp^[towerBoundSteps m i + q]) (A'.scale q j)
          ≤ (Real.exp^[towerBoundSteps m i + q]) (A₀.scale (σ₀ q) j) :=
            (Real.exp_monotone.iterate _) (hscale_le_A₀ q j)
        _ < A₀.scale (σ₀ q) i := hstep_q
        _ ≤ (Real.exp^[towerBoundSteps m i]) (A'.scale q i) := hA₀_le_tower q i
    have hq_lt : (Real.exp^[q]) (A'.scale q j) < A'.scale q i :=
      (exp_iter_strictMono (towerBoundSteps m i)).lt_iff_lt.1 hchain
    exact (exp_iter_mono hq (A'.scale q j)).trans_lt hq_lt
  have hSame_lt : ∀ (i j : Fin m), i < j → (SameHeight A' i j ↔ SameHeight E i j) := by
    intro i j hij
    constructor
    · intro hS'
      by_contra hns
      obtain ⟨N, hN⟩ := hS'.1
      obtain ⟨q, hq1, hq2⟩ := (hN.and (hsep_lt i j hij hns N)).exists
      linarith
    · intro hS₀
      obtain ⟨N₀, hN₀⟩ := hS₀.1
      refine ⟨⟨N₀ + towerBoundSteps m j, ?_⟩, ⟨0, Eventually.of_forall fun q => hscale_ord q i j hij.le⟩⟩
      filter_upwards [hτ.tendsto_atTop.eventually hN₀] with q hq
      rw [Function.iterate_add_apply]
      calc A'.scale q i ≤ A₀.scale (σ₀ q) i := hscale_le_A₀ q i
        _ = E.scale (τ q) i := by rw [hA₀_even q]
        _ ≤ (Real.exp^[N₀]) (E.scale (τ q) j) := hq
        _ = (Real.exp^[N₀]) (A₀.scale (σ₀ q) j) := by rw [hA₀_even q]
        _ ≤ (Real.exp^[N₀]) ((Real.exp^[towerBoundSteps m j]) (A'.scale q j)) :=
          (Real.exp_monotone.iterate N₀) (hA₀_le_tower q j)
  have hSame : ∀ x y : Fin m, SameHeight A' x y ↔ SameHeight E x y := by
    intro x y
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hSame_lt x y hlt
    · exact ⟨fun _ => sameHeight_refl E x, fun _ => sameHeight_refl A' x⟩
    · exact ⟨fun h => sameHeight_symm E ((hSame_lt y x hgt).1 (sameHeight_symm A' h)),
        fun h => sameHeight_symm A' ((hSame_lt y x hgt).2 (sameHeight_symm E h))⟩
  have limit' : A'.backgroundLimit = S.backgroundLimit := rfl
  let A'' := interleaveFlags A' S limit'
  have hCap : ∀ i d child, CapOwner A'' i d child ↔ CapOwner A₀ i d child :=
    capOwner_interleaveFlags_iff limit' limit hSame
  have late : ∀ q, (P_sel q).start < a_sel q := fun q => hp_start_a q (n_seq q)
  have hA''_even : ∀ q, A''.scale (2 * q) = A'.scale q := fun q => interleaveFlags_even A' S limit' q
  have tuning_le : ∀ q l, (X_fam q).tuning (n_seq q) l ≤ 1 / ((q : ℝ) + 1) := by
    intro q l
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun l' => |(X_fam q).tuning (n_seq q) l'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans (hgood q).2.1.1)
  -- the interleaving is regular
  have regular'' : RegularBlocks A'' := by
    refine ⟨fun i j hi hj h => (sat.2 i j hi hj ((sameHeight_interleaveFlags A' S limit' i j).1 h).2).1,
      fun i hi hlt hn => ?_, fun i hi hlt d c owner => ?_⟩
    · obtain ⟨l, rfl⟩ := hi
      refine eventually_interleave (f := A'.scale) (g := S.scale)
        (P := fun x : Space m => 0 < towerX (x (F.freeNode l)) (x (descendant (F := F)
          (succNode (F.freeNode l) hlt) (chainLength (F := F) (succNode (F.freeNode l) hlt))))
          (chainLength (F := F) (succNode (F.freeNode l) hlt))) (Eventually.of_forall fun q => ?_)
        (sat.regularBlocks.tower _ ⟨l, rfl⟩ hlt hn)
      rcases globF q (n_seq q) l with ⟨last, -⟩ | ⟨next, hnext, -⟩ |
        ⟨length, chain, terminal, -, h0, hlast, hlink, hx, -, formula⟩
      · omega
      · exact absurd ⟨next, Fin.ext hnext⟩ hn
      · have start : chain 0 = succNode (F.freeNode l) hlt := Fin.ext h0
        obtain ⟨lengthEq, endEq⟩ := chainLength_eq_of_chain hlink ⟨terminal, hlast.symm⟩
        rw [start] at lengthEq endEq
        change 0 < towerX (A'.scale q (F.freeNode l)) (A'.scale q (descendant (F := F)
          (succNode (F.freeNode l) hlt) (chainLength (F := F) (succNode (F.freeNode l) hlt))))
          (chainLength (F := F) (succNode (F.freeNode l) hlt))
        rw [lengthEq, endEq, hlast]
        exact towerX_pos_at hx formula (late q)
    · have owner₀ : CapOwner A₀ i d c := (hCap i d c).1 owner
      have ownerS : CapOwner S i d c := capOwner_odd sat limit' hi owner
      have nextFree := hA₀.succ_free_of_capOwner hi hlt owner₀
      let G : Space m → ℝ := fun x => 2 * (Real.log (x i) - Real.log (x (succNode i hlt))) / x (F.freeNode c)
      have odd : Tendsto (fun q => G (S.scale q)) atTop (𝓝 0) := sat.regularBlocks.cap i hi hlt d c ownerS
      have capped : ∀ q, 0 ≤ G (A'.scale q) ∧ G (A'.scale q) ≤ 2 * (1 / ((q : ℝ) + 1)) := by
        intro q
        obtain ⟨l, rfl⟩ := hi
        rcases globF q (n_seq q) l with ⟨last, -⟩ | ⟨next, hnext, ⟨uncapped, -⟩ |
            ⟨d', c', owner', hτc, -, -, -, -, hx, formula⟩⟩ | ⟨length, chain, terminal, hlen, h0, -, hlink, -⟩
        · omega
        · exact absurd ⟨d, c, owner₀⟩ uncapped
        · have hc : c' = c := (capOwner_unique owner' owner₀).2
          subst hc
          have nextEq : succNode (F.freeNode l) hlt = F.freeNode next := Fin.ext hnext.symm
          obtain ⟨g0, g1⟩ := cappedGap_at hτc hx formula (late q)
          have hpos : 0 < A'.scale q (F.freeNode c') := Real.exp_pos _
          change 0 ≤ 2 * (Real.log (Real.exp ((P_sel q).referenceLog (F.freeNode l) (a_sel q))) -
              Real.log (Real.exp ((P_sel q).referenceLog (succNode (F.freeNode l) hlt) (a_sel q)))) /
              Real.exp ((P_sel q).referenceLog (F.freeNode c') (a_sel q)) ∧
            2 * (Real.log (Real.exp ((P_sel q).referenceLog (F.freeNode l) (a_sel q))) -
              Real.log (Real.exp ((P_sel q).referenceLog (succNode (F.freeNode l) hlt) (a_sel q)))) /
              Real.exp ((P_sel q).referenceLog (F.freeNode c') (a_sel q)) ≤ 2 * (1 / ((q : ℝ) + 1))
          rw [Real.log_exp, Real.log_exp, nextEq]
          have hτ1 := tuning_le q l
          have hZ := Real.exp_pos ((P_sel q).referenceLog (F.freeNode c') (a_sel q))
          refine ⟨div_nonneg (by linarith) hZ.le, ?_⟩
          rw [div_le_iff₀ hZ]
          have hm := mul_le_mul_of_nonneg_right hτ1 hZ.le
          linarith
        · have dep := (hlink ⟨0, hlen⟩).1
          simp only [Fin.castSucc_mk, Fin.mk_zero] at dep
          have start : chain 0 = succNode (F.freeNode l) hlt := Fin.ext h0
          rw [start] at dep
          exact absurd nextFree dep
      have bound : Tendsto (fun q : ℕ => 2 * (1 / ((q : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      have even : Tendsto (fun q => G (A'.scale q)) atTop (𝓝 0) :=
        squeeze_zero (fun q => (capped q).1) (fun q => (capped q).2) bound
      refine (tendsto_interleave even odd).congr fun q => ?_
      change (if q % 2 = 0 then G (A'.scale (q / 2)) else G (S.scale (q / 2))) =
        G (if q % 2 = 0 then A'.scale (q / 2) else S.scale (q / 2))
      split <;> rfl
  -- the paths about the earlier columns
  let s : Fin m := ⟨m - 1, by omega⟩
  have hs : s.val + 1 = m := by dsimp only [s]; omega
  have shift : ∀ q, B_q q + (a_sel q - (P_sel q).anchor) = B := by
    intro q
    change (q : ℝ) + B + ((P_sel q).anchor - (q : ℝ) - (P_sel q).anchor) = B
    ring
  let X : ExplicitFlagPaths A'' B := {
    subsequence := fun q => 2 * q
    strictMono := fun a b h => by dsimp only; omega
    smallest := s
    smallest_last := hs
    path := fun q => earlierPath (P_sel q) (late q)
    backstep := fun q => hp_start_back q (n_seq q)
    anchor_parameter := fun q => by
      change a_sel q = Real.log (Real.log (A''.scale (2 * q) s))
      rw [hA''_even]
      change a_sel q = Real.log (Real.log (Real.exp ((P_sel q).referenceLog s (a_sel q))))
      rw [Real.log_exp, last_referenceLog (globF q (n_seq q)) hs (late q), Real.log_exp]
    anchors_diverge := tendsto_atTop_mono (fun q => ha_ge_q q) tendsto_natCast_atTop_atTop
    through_anchor := fun q i => by
      change (P_sel q).referenceLog i (a_sel q) = Real.log (A''.scale (2 * q) i)
      rw [hA''_even]
      exact (Real.log_exp _).symm
    background_constant := fun q u => by
      change (P_sel q).referenceBackground u = A''.background (2 * q)
      rw [interleaveFlags_background_even]
      exact (X_fam q).background_constant (n_seq q) u
    dependent_uncapped := fun q i hi => by
      change ((P_sel q).uncappedAnchor i).map _ = none
      rw [(X_fam q).dependent_uncapped (n_seq q) i hi]
      rfl
    tuning := fun q => (X_fam q).tuning (n_seq q)
    tuning_zero := fun l => by
      refine squeeze_zero_norm (fun q => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun l' => |(X_fam q).tuning (n_seq q) l'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans (hgood q).2.1.1
    rules := fun q l => by
      have h := globalFreeNodeRule_earlier (globF q (n_seq q) l) (late q) A'' (2 * q)
        (fun r => by rw [hA''_even]; rfl) (fun i d child => hCap i d child)
      rw [shift q] at h
      exact freeNodeRule_of_global h }
  refine ⟨τ, A', limit', X, hτ, regular'', fun _ => rfl, fun q => (tunedF q (n_seq q)).earlier (late q),
    fun q l => ?_, fun q l => ?_, fun q => ?_⟩
  · have h := globalFreeNodeRule_earlier (globF q (n_seq q) l) (late q) A'' (2 * q)
      (fun r => by rw [hA''_even]; rfl) (fun i d child => hCap i d child)
    rw [shift q] at h
    exact h
  · change F.SmallTuning ((X_fam q).tuning (n_seq q) l)
    exact (hgood q).2.1.2 l
  funext l
  have past : (P_sel q).start < a_sel q + q := by linarith [late q, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  change pathFreePoint (earlierPath (P_sel q) (late q)) (a_sel q + q) l = _
  rw [pathFreePoint_eq (earlierPath (P_sel q) (late q)) past]
  change Real.exp ((P_sel q).referenceLog (F.freeNode l) (a_sel q + q)) = _
  have anchorEq : a_sel q + q = (P_sel q).anchor := by
    change (P_sel q).anchor - (q : ℝ) + q = _
    ring
  rw [anchorEq, (X_fam q).through_anchor (n_seq q), Real.exp_log (A₀.positive _ _)]
  change A₀.scale (σ₀ q) _ = _
  rw [hA₀_even q]

#print axioms chainLength_eq_of_chain
#print axioms capOwner_odd
#print axioms Hilbert16.FlagPaths.RegularBlocks.succ_free_of_capOwner
#print axioms last_referenceLog
#print axioms towerX_pos_at
#print axioms cappedGap_at
#print axioms exists_recedingPaths

end Hilbert16.CleanRoom
