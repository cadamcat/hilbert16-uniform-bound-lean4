import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InterleavedFlags
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.LeadingDifference
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-! # Regular sequences through far points

The far region consists of the free scales where the last scale is large, consecutive free scales have
large quotients, a free scale before a dependent node exceeds the block-boundary tower, and the free scales
above a leading child are bounded by a small multiple of its exponential. Any sequence of points of the far
regions with growing levels, together with one selected saturated sequence, extends to a regular sequence.
Source: `02-flags.tex:33–71,288–350,467–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The far region of the free scales at the level `T`.
Source: `02-flags.tex:51–71,305–322,467–493`. -/
def farFree (F : FlagSignature m k) (T : ℝ) : Set (Space k) :=
  {p | (∀ l, 0 < p l) ∧ (∀ l, T < Real.log (p l)) ∧
    (∀ l r, (F.freeNode r).val = (F.freeNode l).val + 1 → T < Real.log (p l) - Real.log (p r)) ∧
    (∀ (l t : Fin k) (h : (F.freeNode l).val + 1 < m), succNode (F.freeNode l) h ∉ range F.freeNode →
      descendant (F := F) (succNode (F.freeNode l) h) (chainLength (F := F) (succNode (F.freeNode l) h)) =
        F.freeNode t → 0 < towerX (p l) (p t) (chainLength (F := F) (succNode (F.freeNode l) h))) ∧
    ∀ (d : Fin m) (l c : Fin k), (F.freeNode l).val = d.val + 1 → LeadingChild F d (F.freeNode c) →
      F.freeNode l < F.freeNode c → T * (Real.log (p l) - Real.log (p c)) < p c}

/-! ### The real triangular system -/

open Classical in
/-- The real logarithms of a flag with given constant terms and free logarithms.
Source: `02-flags.tex:33–49`. -/
def flagRealLog (F : FlagSignature m k) (β : Space m) (y : Space k) (i : Fin m) : ℝ :=
  if h : i ∈ range F.freeNode then y h.choose
  else (∑ j : Fin m, if _ : i < j then F.coefficient i j * Real.exp (flagRealLog F β y j) else 0) + β i
termination_by m - i.val
decreasing_by simp only [Fin.lt_def] at *; omega

theorem flagRealLog_free (β : Space m) (y : Space k) (l : Fin k) : flagRealLog F β y (F.freeNode l) = y l := by
  rw [flagRealLog, dif_pos (mem_range_self l)]
  exact congrArg y (F.freeNode.injective (mem_range_self (f := F.freeNode) l).choose_spec)

theorem flagRealLog_dependent (β : Space m) (y : Space k) {i : Fin m} (hi : i ∉ range F.freeNode) :
    flagRealLog F β y i = ∑ j, F.coefficient i j * Real.exp (flagRealLog F β y j) + β i := by
  rw [flagRealLog, dif_neg hi]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [dif_pos h]
  · rw [dif_neg h, F.triangular i j (not_lt.mp h), zero_mul]

/-! ### Divergence of the hierarchy -/

section Divergence

variable {L : ℕ → Fin m → ℝ}

/-- The hierarchy above a node. -/
private def Upper (L : ℕ → Fin m → ℝ) (i : Fin m) : Prop :=
  Tendsto (fun q => L q i) atTop atTop ∧ ∀ j, i < j → Tendsto (fun q => L q i - L q j) atTop atTop

/-- An affine row is asymptotic to its leading term. -/
private theorem row_ratio {c : Fin m → ℝ} {j₀ : Fin m} (before : ∀ j, j < j₀ → c j = 0) (upper : Upper L j₀) :
    Tendsto (fun q => (∑ j, c j * Real.exp (L q j)) / Real.exp (L q j₀)) atTop (𝓝 (c j₀)) := by
  have term (j : Fin m) : Tendsto (fun q => c j * Real.exp (L q j) / Real.exp (L q j₀)) atTop
      (𝓝 (if j = j₀ then c j₀ else 0)) := by
    rcases lt_trichotomy j j₀ with h | h | h
    · simp only [before j h, zero_mul, zero_div, if_neg h.ne]
      exact tendsto_const_nhds
    · subst h
      simp only [if_true, mul_div_assoc, div_self (Real.exp_ne_zero _), mul_one]
      exact tendsto_const_nhds
    · rw [if_neg h.ne']
      have gap := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (upper.2 j h))
      have := gap.const_mul (c j)
      rw [mul_zero] at this
      refine this.congr fun q => ?_
      simp only [Function.comp_apply]
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
  have sum := tendsto_finset_sum Finset.univ fun j _ => term j
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at sum
  refine sum.congr fun q => ?_
  rw [Finset.sum_div]

private theorem row_lower {c : Fin m → ℝ} {j₀ : Fin m} (before : ∀ j, j < j₀ → c j = 0) (positive : 0 < c j₀)
    (upper : Upper L j₀) : ∀ᶠ q in atTop, c j₀ / 2 * Real.exp (L q j₀) ≤ ∑ j, c j * Real.exp (L q j) := by
  filter_upwards [(row_ratio before upper).eventually (lt_mem_nhds (half_lt_self positive))] with q hq
  exact ((lt_div_iff₀ (Real.exp_pos _)).mp hq).le

private theorem row_upper {c : Fin m → ℝ} {j₀ : Fin m} (before : ∀ j, j < j₀ → c j = 0)
    (upper : Upper L j₀) : ∀ᶠ q in atTop, ∑ j, c j * Real.exp (L q j) ≤ (|c j₀| + 1) * Real.exp (L q j₀) := by
  have room : c j₀ < |c j₀| + 1 := (le_abs_self _).trans_lt (by linarith)
  filter_upwards [(row_ratio before upper).eventually (gt_mem_nhds room)] with q hq
  exact ((div_lt_iff₀ (Real.exp_pos _)).mp hq).le

/-- A linear function wins against a logarithm. -/
private theorem linear_wins {f : ℕ → ℝ} (h : Tendsto f atTop atTop) {a : ℝ} (positive : 0 < a) (K : ℝ) :
    Tendsto (fun q => a * Real.exp (f q) - f q - K) atTop atTop := by
  have base : Tendsto (fun x : ℝ => a * Real.exp x - x - K) atTop atTop := by
    have h₁ : Tendsto (fun x : ℝ => x * (a * (Real.exp x / x ^ 1) - 1)) atTop atTop := by
      refine tendsto_id.atTop_mul_atTop₀ ?_
      exact tendsto_atTop_add_const_right _ (-1) ((Real.tendsto_exp_div_pow_atTop 1).const_mul_atTop positive)
    refine (tendsto_atTop_add_const_right _ (-K) h₁).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
    ring
  exact base.comp h

end Divergence

/-- The logarithms along a chain of leading children stay below the tower of the squared terminal scale. -/
private theorem chain_below {L : ℕ → Fin m → ℝ} {β : Space m}
    (dependent : ∀ q i, i ∉ range F.freeNode → L q i = ∑ j, F.coefficient i j * Real.exp (L q j) + β i)
    {n : Fin m} (upper : ∀ j, n < j → Upper L j) {t : Fin m}
    (terminal : descendant (F := F) n (chainLength (F := F) n) = t) :
    ∀ r s, s + r + 1 = chainLength (F := F) n → ∀ M : ℝ, ∀ᶠ q in atTop,
      L q (descendant (F := F) n s) + M ≤ (Real.exp^[r]) (Real.exp (L q t) ^ 2) := by
  have step (s : ℕ) (hs : s < chainLength (F := F) n) :
      LeadingChild F (descendant (F := F) n s) (descendant (F := F) n (s + 1)) := by
    have dep := chainLength_min (F := F) n hs
    have : descendant (F := F) n (s + 1) = leadingOf (descendant (F := F) n s) dep := by
      change (if h : descendant (F := F) n s ∈ range F.freeNode then _ else _) = _
      rw [dif_neg dep]
    rw [this]
    exact leadingChild_leadingOf dep
  have after (s : ℕ) (hs : s < chainLength (F := F) n) : n < descendant (F := F) n (s + 1) :=
    lt_of_le_of_lt (descendant_ge (F := F) n s) (step s hs).2.1
  have bound (s : ℕ) (hs : s < chainLength (F := F) n) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop,
      L q (descendant (F := F) n s) ≤ K * Real.exp (L q (descendant (F := F) n (s + 1))) := by
    have link := step s hs
    have up := upper _ (after s hs)
    refine ⟨|F.coefficient (descendant (F := F) n s) (descendant (F := F) n (s + 1))| + 1 +
      |β (descendant (F := F) n s)|, by positivity, ?_⟩
    filter_upwards [row_upper link.2.2.2 up, up.1.eventually_ge_atTop 0] with q hq one
    rw [dependent q _ link.1, add_mul _ |β _|]
    refine add_le_add hq ?_
    calc β _ ≤ |β (descendant (F := F) n s)| * 1 := by rw [mul_one]; exact le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp one) (abs_nonneg _)
  intro r
  induction r with
  | zero =>
    intro s hs M
    obtain ⟨K, _, hK⟩ := bound s (by omega)
    have up := upper _ (after s (by omega))
    have last : descendant (F := F) n (s + 1) = t := by rw [← terminal, ← hs]
    rw [last] at hK up
    have big := (Real.tendsto_exp_atTop.comp up.1).eventually_ge_atTop (|K| + |M| + 1)
    filter_upwards [hK, big] with q hq hb
    simp only [Function.comp_apply] at hb
    change _ ≤ Real.exp (L q t) ^ 2
    have h₁ := le_abs_self K
    have h₂ := le_abs_self M
    have h₃ := abs_nonneg K
    have h₄ := abs_nonneg M
    nlinarith
  | succ r ih =>
    intro s hs M
    obtain ⟨K, positive, hK⟩ := bound s (by omega)
    have up := upper _ (after s (by omega))
    have low := ih (s + 1) (by omega) (Real.log K + 1)
    have big := (Real.tendsto_exp_atTop.comp up.1).eventually_ge_atTop (|M| / K)
    filter_upwards [hK, low, big] with q hq hl hb
    simp only [Function.comp_apply] at hb
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ (Real.exp_le_exp.mpr hl)
    rw [show L q (descendant (F := F) n (s + 1)) + (Real.log K + 1) =
      L q (descendant (F := F) n (s + 1)) + Real.log K + 1 by ring, Real.exp_add, Real.exp_add, Real.exp_log positive]
    have paid : |M| ≤ Real.exp (L q (descendant (F := F) n (s + 1))) * K := (div_le_iff₀ positive).mp hb
    have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have pos : 0 ≤ Real.exp (L q (descendant (F := F) n (s + 1))) * K := by positivity
    have := le_abs_self M
    nlinarith

/-- The logarithms over far points form a hierarchy. Source: `02-flags.tex:33–71`. -/
private theorem far_upper {S : FlagSequence F} (sat : Saturated S) (β : Space m) {p : ℕ → Space k} {T : ℕ → ℝ}
    (large : Tendsto T atTop atTop) (far : ∀ q, p q ∈ farFree F (T q)) :
    ∀ i, Upper (fun q => flagRealLog F β fun l => Real.log (p q l)) i := by
  set L : ℕ → Fin m → ℝ := fun q => flagRealLog F β fun l => Real.log (p q l) with hL
  have free (q : ℕ) (l : Fin k) : L q (F.freeNode l) = Real.log (p q l) := flagRealLog_free _ _ l
  have dependent (q : ℕ) (i : Fin m) (hi : i ∉ range F.freeNode) :
      L q i = ∑ j, F.coefficient i j * Real.exp (L q j) + β i := flagRealLog_dependent _ _ hi
  refine down_induction fun i upper => ?_
  by_cases last : i.val + 1 = m
  · obtain ⟨l, rfl⟩ := last_mem_range (F := F) last
    refine ⟨tendsto_atTop_mono (fun q => ?_) large, fun j hj => ?_⟩
    · change T q ≤ L q (F.freeNode l)
      rw [free]
      exact ((far q).2.1 l).le
    · have := j.isLt
      rw [Fin.lt_def] at hj
      omega
  have hlt : i.val + 1 < m := by have := i.isLt; omega
  let s := succNode i hlt
  have next : i < s := succNode_lt i hlt
  have up : Upper L s := upper s next
  -- it suffices to compare with the next node
  suffices gap : Tendsto (fun q => L q i - L q s) atTop atTop by
    refine ⟨(gap.atTop_add_atTop up.1).congr fun q => by ring, fun j hj => ?_⟩
    have hsj : s ≤ j := by
      rw [Fin.lt_def] at hj
      rw [Fin.le_def]
      change i.val + 1 ≤ j.val
      omega
    rcases hsj.eq_or_lt with h | h
    · rw [← h]; exact gap
    · exact (gap.atTop_add_atTop (up.2 j h)).congr fun q => by ring
  by_cases hi : i ∈ range F.freeNode
  · by_cases hs : s ∈ range F.freeNode
    · obtain ⟨l, hl⟩ := hi
      obtain ⟨r, hr⟩ := hs
      refine tendsto_atTop_mono (fun q => ?_) large
      rw [← hl, ← hr, free, free]
      exact ((far q).2.2.1 l r (by rw [hl, hr]; rfl)).le
    · obtain ⟨l, rfl⟩ := hi
      obtain ⟨t, ht⟩ := chainLength_spec (F := F) s
      have len : 0 < chainLength (F := F) s := chainLength_pos hs
      have low := chain_below dependent (fun j hj => upper j (next.trans hj)) ht.symm
        (chainLength (F := F) s - 1) 0 (by omega) 0
      have upT : Upper L (F.freeNode t) := by
        refine upper _ ?_
        rw [ht]
        exact next.trans_le (descendant_ge (F := F) s _)
      have grows : Tendsto (fun q => Real.exp (L q (F.freeNode t))) atTop atTop :=
        Real.tendsto_exp_atTop.comp upT.1
      refine tendsto_atTop_mono' _ ?_ grows
      filter_upwards [low, grows.eventually_ge_atTop 2] with q hq two
      have tower := (far q).2.2.2.1 l t hlt hs ht.symm
      unfold towerX at tower
      rw [← free q l] at tower
      have scale : p q t = Real.exp (L q (F.freeNode t)) := by rw [free, Real.exp_log ((far q).1 t)]
      rw [scale] at tower
      set x := (Real.exp^[chainLength (F := F) s - 1]) (Real.exp (L q (F.freeNode t)) ^ 2) with hx
      change 0 < L q (F.freeNode l) - x ^ 2 at tower
      have base : L q s + 0 ≤ x := hq
      have above : Real.exp (L q (F.freeNode t)) ^ 2 ≤ x := le_exp_iterate _ _
      have small : Real.exp (L q (F.freeNode t)) ≤ x := by nlinarith only [two, above]
      have double : 2 * x ≤ x ^ 2 := by nlinarith only [two, small]
      linarith only [tower, base, small, double]
  · by_cases hs : s ∈ range F.freeNode
    · obtain ⟨c, hc⟩ := exists_leadingChild hi
      have sc : s ≤ c := by
        have := hc.2.1
        rw [Fin.lt_def] at this
        rw [Fin.le_def]
        change i.val + 1 ≤ c.val
        omega
      have upC := upper c hc.2.1
      have row := row_lower hc.2.2.2 hc.2.2.1 upC
      set a := F.coefficient i c with ha
      have positive : 0 < a := hc.2.2.1
      have grows := linear_wins upC.1 (show 0 < a / 4 by positivity) |β i|
      refine tendsto_atTop_mono' _ ?_ grows
      have small : ∀ᶠ q in atTop, L q s - L q c ≤ a / 4 * Real.exp (L q c) := by
        rcases sc.eq_or_lt with h | h
        · refine Eventually.of_forall fun q => ?_
          rw [h, sub_self]
          positivity
        · obtain ⟨c', hc'⟩ := free_of_between_leading sat hi (d₁ := s) rfl hs hc hc.2.1 le_rfl
          obtain ⟨l, hl⟩ := hs
          filter_upwards [large.eventually_ge_atTop (4 / a)] with q hq
          have cap := (far q).2.2.2.2 i l c' (by rw [hl]; rfl) (by rw [hc']; exact hc) (by rw [hl, hc']; exact h)
          rw [← free q l, ← free q c', hl, hc'] at cap
          have scale : p q c' = Real.exp (L q c) := by rw [← hc', free, Real.exp_log ((far q).1 c')]
          rw [scale] at cap
          have tPositive : 0 < T q := lt_of_lt_of_le (by positivity) hq
          rcases le_or_gt (L q s - L q c) 0 with neg | pos
          · exact neg.trans (by positivity)
          · have : 4 / a * (L q s - L q c) ≤ T q * (L q s - L q c) := mul_le_mul_of_nonneg_right hq pos.le
            have h' : 4 / a * (L q s - L q c) ≤ Real.exp (L q c) := this.trans cap.le
            have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ a / 4 by positivity)
            have e : a / 4 * (4 / a * (L q s - L q c)) = L q s - L q c := by field_simp
            rwa [e] at h''
      filter_upwards [row, small] with q hq hsmall
      change a / 4 * Real.exp (L q c) - L q c - |β i| ≤ L q i - L q s
      rw [dependent q i hi]
      have := neg_abs_le (β i)
      linarith
    · obtain ⟨j₀, before, positive⟩ := exists_leading_difference S hi hs next
      have after : i < j₀ := by
        by_contra h
        have h' : j₀ ≤ i := not_lt.mp h
        rw [F.triangular i j₀ h', F.triangular s j₀ (h'.trans next.le), sub_self] at positive
        exact lt_irrefl _ positive
      have upJ := upper j₀ after
      have row := row_lower (c := fun j => F.coefficient i j - F.coefficient s j) before positive upJ
      have grows : Tendsto (fun q => (F.coefficient i j₀ - F.coefficient s j₀) / 2 * Real.exp (L q j₀) +
          (β i - β s)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ ((Real.tendsto_exp_atTop.comp upJ.1).const_mul_atTop (half_pos positive))
      refine tendsto_atTop_mono' _ ?_ grows
      filter_upwards [row] with q hq
      rw [dependent q i hi, dependent q s hs]
      simp only [sub_mul, Finset.sum_sub_distrib] at hq
      linarith

/-- The selected sequence of far points: its free scales are the points, and its dependent scales follow the exact
dependencies with the limit of the backgrounds of a saturated sequence. Source: `02-flags.tex:33–71,288–350`. -/
def farFlags {S : FlagSequence F} (sat : Saturated S) {p : ℕ → Space k} {T : ℕ → ℝ}
    (large : Tendsto T atTop atTop) (far : ∀ q, p q ∈ farFree F (T q)) : FlagSequence F where
  scale q i := Real.exp (flagRealLog F S.backgroundLimit (fun l => Real.log (p q l)) i)
  positive _ _ := Real.exp_pos _
  diverges i := Real.tendsto_exp_atTop.comp (far_upper sat S.backgroundLimit large far i).1
  hierarchy i j h := by
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((far_upper sat S.backgroundLimit large far i).2 j h))).congr fun q => ?_
    change Real.exp (-(_ - _)) = Real.exp _ / Real.exp _
    rw [← Real.exp_sub]
    congr 1
    ring
  background _ := S.backgroundLimit
  backgroundLimit := S.backgroundLimit
  background_converges := tendsto_const_nhds
  exact_dependency q i hi := by
    change Real.log (Real.exp _) = _
    rw [Real.log_exp]
    exact flagRealLog_dependent _ _ hi

theorem farFlags_free {S : FlagSequence F} (sat : Saturated S) {p : ℕ → Space k} {T : ℕ → ℝ}
    (large : Tendsto T atTop atTop) (far : ∀ q, p q ∈ farFree F (T q)) (q : ℕ) (l : Fin k) :
    (farFlags sat large far).scale q (F.freeNode l) = p q l := by
  change Real.exp (flagRealLog F _ _ (F.freeNode l)) = _
  rw [flagRealLog_free, Real.exp_log ((far q).1 l)]

theorem farFlags_backgroundLimit {S : FlagSequence F} (sat : Saturated S) {p : ℕ → Space k} {T : ℕ → ℝ}
    (large : Tendsto T atTop atTop) (far : ∀ q, p q ∈ farFree F (T q)) :
    (farFlags sat large far).backgroundLimit = S.backgroundLimit := rfl

/-- The far points in the even places and a saturated sequence in the odd ones form a regular sequence.
Source: `02-flags.tex:33–71,288–350,467–493`. -/
theorem regularBlocks_farFlags {S : FlagSequence F} (sat : Saturated S) {p : ℕ → Space k} {T : ℕ → ℝ}
    (large : Tendsto T atTop atTop) (far : ∀ q, p q ∈ farFree F (T q)) :
    RegularBlocks (interleaveFlags (farFlags sat large far) S (farFlags_backgroundLimit sat large far)) := by
  have upper := far_upper sat S.backgroundLimit large far
  set L : ℕ → Fin m → ℝ := fun q => flagRealLog F S.backgroundLimit fun l => Real.log (p q l) with hL
  let E : ℕ → Space m := fun q i => Real.exp (L q i)
  have free (q : ℕ) (l : Fin k) : E q (F.freeNode l) = p q l := farFlags_free sat large far q l
  let A := interleaveFlags (farFlags sat large far) S (farFlags_backgroundLimit sat large far)
  change RegularBlocks A
  have same {i j : Fin m} (h : SameHeight A i j) : SameHeight S i j :=
    ((sameHeight_interleaveFlags _ _ _ i j).1 h).2
  refine ⟨fun i j hi hj h => (sat.2 i j hi hj (same h)).1, fun i hi hlt hn => ?_,
    fun i hi hlt d c owner => ?_⟩
  · obtain ⟨l, rfl⟩ := hi
    obtain ⟨t, ht⟩ := chainLength_spec (F := F) (succNode (F.freeNode l) hlt)
    rw [← ht]
    refine eventually_interleave (f := E) (g := S.scale) (P := fun x : Space m => 0 < towerX (x (F.freeNode l)) (x (F.freeNode t))
      (chainLength (F := F) (succNode (F.freeNode l) hlt))) (Eventually.of_forall fun q => ?_) ?_
    · rw [free, free]
      exact (far q).2.2.2.1 l t hlt hn ht.symm
    · have h := eventually_towerX_pos sat (mem_range_self l) hlt hn
      rwa [← ht] at h
  · -- the owner is the owner on the selected sequence as well
    have before : d < i := (sat.2 d i owner.2.1.1 hi (same owner.1)).1
    have ownerS : CapOwner S i d c := by
      refine ⟨same owner.1, owner.2.1, owner.2.2.1, fun e he dep => ?_⟩
      by_contra later
      have de : d < e := not_le.mp later
      have ei : e < i := (sat.2 e i dep hi (sameHeight_trans S (sameHeight_symm S he) (same owner.1))).1
      exact later (owner.2.2.2 e (sameHeight_of_between A de.le ei.le owner.1).1 dep)
    have next : d.val + 1 < m := by have := i.isLt; rw [Fin.lt_def] at before; omega
    have nextLe : succNode d next ≤ i := by
      rw [Fin.lt_def] at before
      rw [Fin.le_def]
      change d.val + 1 ≤ i.val
      omega
    have nextFree : succNode d next ∈ range F.freeNode := by
      by_contra dep
      have h := owner.2.2.2 _ (sameHeight_of_between A (succNode_lt d next).le nextLe owner.1).1 dep
      exact absurd (succNode_lt d next) (not_lt.mpr h)
    obtain ⟨l, hl⟩ := nextFree
    have childAfter : succNode i hlt ≤ F.freeNode c := by
      have := owner.2.2.1
      rw [Fin.lt_def] at this
      rw [Fin.le_def]
      change i.val + 1 ≤ _
      omega
    have ordered {a b : Fin m} (h : a ≤ b) : ∀ᶠ q in atTop, L q b ≤ L q a := by
      rcases h.eq_or_lt with h | h
      · rw [h]; exact Eventually.of_forall fun _ => le_rfl
      · filter_upwards [((upper a).2 b h).eventually_ge_atTop 0] with q hq
        linarith
    let G : Space m → ℝ := fun x => 2 * (Real.log (x i) - Real.log (x (succNode i hlt))) / x (F.freeNode c)
    have even : Tendsto (fun q => G (E q)) atTop (𝓝 0) := by
      have bound : Tendsto (fun q => 2 / T q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop large
      refine squeeze_zero' ?_ ?_ bound
      · filter_upwards [ordered (succNode_lt i hlt).le] with q hq
        refine div_nonneg (mul_nonneg two_pos.le ?_) (Real.exp_pos _).le
        change 0 ≤ Real.log (Real.exp (L q i)) - Real.log (Real.exp (L q _))
        rw [Real.log_exp, Real.log_exp]
        linarith
      · filter_upwards [ordered nextLe, ordered childAfter, large.eventually_gt_atTop 0] with q h₁ h₂ positive
        have cap := (far q).2.2.2.2 d l c (by rw [hl]; rfl) owner.2.1
          (by rw [hl]; exact nextLe.trans_lt owner.2.2.1)
        rw [← free q c, ← free q l] at cap
        change T q * (Real.log (Real.exp (L q _)) - Real.log (Real.exp (L q _))) < _ at cap
        rw [Real.log_exp, Real.log_exp, hl] at cap
        change 2 * (Real.log (Real.exp (L q i)) - Real.log (Real.exp (L q _))) / E q (F.freeNode c) ≤ _
        rw [Real.log_exp, Real.log_exp, div_le_div_iff₀ (Real.exp_pos _) positive]
        have grow := mul_le_mul_of_nonneg_left (show L q i - L q (succNode i hlt) ≤
          L q (succNode d next) - L q (F.freeNode c) by linarith) positive.le
        linarith
    have odd : Tendsto (fun q => G (S.scale q)) atTop (𝓝 0) := sat.regularBlocks.cap i hi hlt d c ownerS
    refine (tendsto_interleave even odd).congr fun q => ?_
    change (if q % 2 = 0 then G (E (q / 2)) else G (S.scale (q / 2))) =
      G (if q % 2 = 0 then E (q / 2) else S.scale (q / 2))
    split <;> rfl

/-- Any far points with growing levels lie, in the even places, on one regular sequence.
Source: `02-flags.tex:33–71,288–350,467–493`. -/
theorem exists_farSequence {S : FlagSequence F} (sat : Saturated S) {p : ℕ → Space k} {T : ℕ → ℝ}
    (large : Tendsto T atTop atTop) (far : ∀ q, p q ∈ farFree F (T q)) :
    ∃ A : FlagSequence F, RegularBlocks A ∧ ∀ q l, A.scale (2 * q) (F.freeNode l) = p q l :=
  ⟨_, regularBlocks_farFlags sat large far, fun q l => by
    rw [interleaveFlags_even, farFlags_free]⟩

/-- The free scales of far points are ordered, with gaps as large as wanted.
Source: `02-flags.tex:33–71`. -/
theorem farFree_ordered {S : FlagSequence F} (sat : Saturated S) (gap : ℝ) :
    ∀ᶠ T in atTop, ∀ p ∈ farFree F T, ∀ l r : Fin k, l < r → Real.log (p r) + gap < Real.log (p l) := by
  have pair (l r : Fin k) (h : l < r) :
      ∀ᶠ T in atTop, ∀ p ∈ farFree F T, Real.log (p r) + gap < Real.log (p l) := by
    by_contra absent
    rw [eventually_atTop] at absent
    push Not at absent
    choose T large p far bad using fun q : ℕ => absent (q : ℝ)
    have diverge : Tendsto T atTop atTop := tendsto_atTop_mono large tendsto_natCast_atTop_atTop
    have upper := (far_upper sat (0 : Space m) diverge far (F.freeNode l)).2 (F.freeNode r) (F.freeNode.lt_iff_lt.mpr h)
    obtain ⟨q, hq⟩ := (upper.eventually_gt_atTop gap).exists
    simp only [flagRealLog_free] at hq
    linarith [bad q]
  have all : ∀ᶠ T in atTop, ∀ l r : Fin k, l < r → ∀ p ∈ farFree F T, Real.log (p r) + gap < Real.log (p l) :=
    eventually_all.mpr fun l => eventually_all.mpr fun r => by
      by_cases h : l < r
      · exact (pair l r h).mono fun _ ht _ => ht
      · exact Eventually.of_forall fun _ h' => absurd h' h
  exact all.mono fun T h p hp l r lr => h l r lr p hp

#print axioms farFlags
#print axioms farFlags_free
#print axioms farFlags_backgroundLimit
#print axioms regularBlocks_farFlags
#print axioms exists_farSequence
#print axioms farFree_ordered

end Hilbert16.CleanRoom
