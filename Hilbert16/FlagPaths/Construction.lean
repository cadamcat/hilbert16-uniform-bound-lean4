import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
/-!
# Properties of the explicit free paths at a good index

At an index where the anchor gaps and the block-boundary inputs are
positive, every real logarithm is analytic, the free ones are at least
`e^u` and pass through the anchor scales, and every free logarithm is a
complex continuation, analytic near the real line with nonvanishing cap
denominators.
-/

noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem down_induction {P : Fin m → Prop} (h : ∀ i, (∀ j, i < j → P j) → P i) : ∀ i, P i := by
  have key : ∀ n : ℕ, ∀ i : Fin m, m - 1 - i.val = n → P i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      exact h i fun j hij => ih (m - 1 - j.val) (by simp only [Fin.lt_def] at hij; have := j.isLt; omega) j rfl
  exact fun i => key _ i rfl

theorem chainLength_pos {n : Fin m} (hn : n ∉ Set.range F.freeNode) : 0 < chainLength (F := F) n := by
  rcases Nat.eq_zero_or_pos (chainLength (F := F) n) with h | h
  · have := chainLength_spec (F := F) n
    rw [h] at this
    exact absurd this hn
  · exact h

variable (A : FlagSequence F) (B : ℝ) (s : Fin m)

/-- The positivity conditions at an index. -/
def GoodIndex (r : ℕ) : Prop :=
  1 < A.scale r s ∧
  (∀ i : Fin m, ∀ hlt : i.val + 1 < m, succNode i hlt ∈ Set.range F.freeNode →
    0 < gapAt A r i (succNode i hlt)) ∧
  (∀ i : Fin m, i ∈ Set.range F.freeNode → ∀ hlt : i.val + 1 < m,
    succNode i hlt ∉ Set.range F.freeNode → 0 < towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
      (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)))

variable {A B s}

theorem capTau_pos (g Zc R : ℝ) : 0 < capTau g Zc R :=
  lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)

theorem capTau_mul_ge {g Zc R : ℝ} (hZ : 0 < Zc) : 2 * g ≤ capTau g Zc R * Zc := by
  have := le_max_left (2 * g / Zc) (Real.exp (-R / 4))
  calc 2 * g = 2 * g / Zc * Zc := by field_simp
    _ ≤ capTau g Zc R * Zc := mul_le_mul_of_nonneg_right this hZ.le

theorem capX_pos {g y : ℝ} (hg : 0 < g) (hy : 2 * g ≤ y) : 0 < capX g y := by
  unfold capX
  refine mul_pos (by linarith) (Real.log_pos ?_)
  rw [one_lt_div (by linarith)]; linarith

theorem capX_cap {g y : ℝ} (hg : 0 < g) (hy : 2 * g ≤ y) :
    y * (1 - Real.exp (-(capX g y / y))) = g := by
  unfold capX
  have hy0 : y ≠ 0 := by linarith
  have hpos : 0 < y / (y - g) := div_pos (by linarith) (by linarith)
  rw [mul_div_cancel_left₀ _ hy0, Real.exp_neg, Real.exp_log hpos, inv_div]
  field_simp
  ring

/-! ### Smoothness -/

theorem contDiff_exp_iterate {g : ℝ → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) (j : ℕ) :
    ContDiff ℝ n (fun t => (Real.exp^[j]) (g t)) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    have : (fun t => (Real.exp^[j + 1]) (g t)) = fun t => Real.exp ((Real.exp^[j]) (g t)) :=
      funext fun t => Function.iterate_succ_apply' _ _ _
    rw [this]; exact ih.exp

theorem nd_smooth {r : ℕ} (hr : GoodIndex A s r) :
    ∀ i, ContDiff ℝ ⊤ (nd A B s r i).R := by
  refine down_induction fun i ih => ?_
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [nd_last hfree hl]; exact Real.contDiff_exp
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    by_cases hn : succNode i hlt ∈ Set.range F.freeNode
    · by_cases hc : ∃ d c, CapOwner A i d c
      · rw [nd_capped hfree hlt hn hc]
        dsimp only
        have hic : i < F.freeNode (capChild A hc) := (capChild_spec A hc).2.2.1
        have hg := hr.2.1 i hlt hn
        set Zc := A.scale r (F.freeNode (capChild A hc))
        have hZ : 0 < Zc := A.positive _ _
        set τ := capTau (gapAt A r i (succNode i hlt)) Zc
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))
        have hτ : 0 < τ := capTau_pos _ _ _
        have hx : 0 < capX (gapAt A r i (succNode i hlt)) (τ * Zc) :=
          capX_pos hg (capTau_mul_ge hZ)
        refine (ih _ (succNode_lt i hlt)).add ?_
        have hfc := ih _ hic
        unfold capFun
        have he : ContDiff ℝ ⊤ (expGap (capX (gapAt A r i (succNode i hlt)) (τ * Zc))
            (anchorAt A s r)) := by
          unfold expGap; exact contDiff_const.mul ((contDiff_id.sub contDiff_const).exp)
        have hy : ContDiff ℝ ⊤ (fun t => τ * Real.exp ((nd A B s r (F.freeNode (capChild A hc))).R t)) :=
          contDiff_const.mul hfc.exp
        exact hy.mul (contDiff_const.sub ((he.div hy (fun t =>
          (mul_pos hτ (Real.exp_pos _)).ne')).neg.exp))
      · rw [nd_uncapped hfree hlt hn hc]
        refine (ih _ (succNode_lt i hlt)).add ?_
        unfold expGap; exact contDiff_const.mul ((contDiff_id.sub contDiff_const).exp)
    · rw [nd_boundary hfree hlt hn]
      dsimp only
      have hit : i < descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)) :=
        lt_of_lt_of_le (succNode_lt i hlt) (descendant_ge _ _)
      refine ContDiff.add ?_ ?_
      · unfold towerFun
        exact (contDiff_exp_iterate ((ih _ hit).exp.pow 2) _).pow 2
      · unfold expGap; exact contDiff_const.mul ((contDiff_id.sub contDiff_const).exp)
  · rw [nd_dependent hfree]
    refine ContDiff.add (ContDiff.sum fun j _ => contDiff_const.mul ?_) contDiff_const
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]; exact (ih j hij).exp
    · simp only [hij, ↓reduceIte]; exact contDiff_const

/-! ### Values on the real line -/

theorem le_exp_iterate (x : ℝ) (n : ℕ) : x ≤ (Real.exp^[n]) x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (by linarith [Real.add_one_le_exp x] : x ≤ Real.exp x).trans (ih _)

theorem le_towerFun {ℓ : ℕ} {f : ℝ → ℝ} {u : ℝ} (hf : 0 ≤ f u) : f u ≤ towerFun ℓ f u := by
  unfold towerFun
  have h1 : 1 ≤ Real.exp (f u) ^ 2 := one_le_pow₀ (Real.one_le_exp hf)
  have h2 : f u ≤ Real.exp (f u) ^ 2 := by
    have := Real.add_one_le_exp (f u)
    nlinarith
  have h3 := le_exp_iterate (Real.exp (f u) ^ 2) (ℓ - 1)
  set w := (Real.exp^[ℓ - 1]) (Real.exp (f u) ^ 2)
  nlinarith

theorem nd_exp_le {r : ℕ} (hr : GoodIndex A s r) :
    ∀ i, i ∈ Set.range F.freeNode → ∀ u, Real.exp u ≤ (nd A B s r i).R u := by
  refine down_induction fun i ih hfree u => ?_
  by_cases hl : i.val + 1 = m
  · rw [nd_last hfree hl]
  have hlt : i.val + 1 < m := by have := i.isLt; omega
  by_cases hn : succNode i hlt ∈ Set.range F.freeNode
  · by_cases hc : ∃ d c, CapOwner A i d c
    · rw [nd_capped hfree hlt hn hc]
      dsimp only
      have hg := hr.2.1 i hlt hn
      set Zc := A.scale r (F.freeNode (capChild A hc))
      have hZ : 0 < Zc := A.positive _ _
      set τ := capTau (gapAt A r i (succNode i hlt)) Zc
        ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))
      have hx : 0 < capX (gapAt A r i (succNode i hlt)) (τ * Zc) :=
        capX_pos hg (capTau_mul_ge hZ)
      have := ih _ (succNode_lt i hlt) hn u
      have := capFun_pos (a := anchorAt A s r) (f := (nd A B s r (F.freeNode (capChild A hc))).R)
        hx (capTau_pos (gapAt A r i (succNode i hlt)) Zc
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))) u
      linarith
    · rw [nd_uncapped hfree hlt hn hc]
      have := ih _ (succNode_lt i hlt) hn u
      have := expGap_pos (hr.2.1 i hlt hn) (anchorAt A s r) u
      dsimp only
      linarith
  · rw [nd_boundary hfree hlt hn]
    dsimp only
    have hit : i < descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)) :=
      lt_of_lt_of_le (succNode_lt i hlt) (descendant_ge _ _)
    have h1 := ih _ hit (chainLength_spec (F := F) _) u
    have h2 := le_towerFun (ℓ := chainLength (F := F) (succNode i hlt))
      (f := (nd A B s r (descendant (F := F) (succNode i hlt)
        (chainLength (F := F) (succNode i hlt)))).R) (u := u) ((Real.exp_pos u).le.trans h1)
    have := expGap_pos (hr.2.2 i hfree hlt hn) (anchorAt A s r) u
    linarith

/-! ### Complex continuations -/

theorem analyticAt_cexp_iter {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) (n : ℕ) :
    AnalyticAt ℂ (fun z => (Complex.exp^[n]) (h z)) z := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    have : (fun z => (Complex.exp^[n + 1]) (h z)) = fun z => Complex.exp ((Complex.exp^[n]) (h z)) :=
      funext fun z => Function.iterate_succ_apply' _ _ _
    rw [this]; exact analyticAt_cexp.comp ih

theorem analyticAt_expShift (c a : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun z => (c : ℂ) * Complex.exp (z - (a : ℂ))) z :=
  analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_id.sub analyticAt_const))

theorem nd_D_analytic {r : ℕ} {z : ℂ} (h : ∀ j, AnalyticAt ℂ (nd A B s r j).G z) (i : Fin m) :
    AnalyticAt ℂ (nd A B s r i).D z := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [nd_last hfree hl]; exact analyticAt_const
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    by_cases hn : succNode i hlt ∈ Set.range F.freeNode
    · by_cases hc : ∃ d c, CapOwner A i d c
      · rw [nd_capped hfree hlt hn hc]
        dsimp only
        exact analyticAt_const.mul (analyticAt_cexp.comp (h _))
      · rw [nd_uncapped hfree hlt hn hc]; exact analyticAt_const
    · rw [nd_boundary hfree hlt hn]; exact analyticAt_const
  · rw [nd_dependent hfree]; exact analyticAt_const

theorem nd_G_analytic {r : ℕ} {z : ℂ} (i : Fin m)
    (h : ∀ j, i < j → AnalyticAt ℂ (nd A B s r j).G z) (hD : (nd A B s r i).D z ≠ 0) :
    AnalyticAt ℂ (nd A B s r i).G z := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [nd_last hfree hl]; exact analyticAt_cexp
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    by_cases hn : succNode i hlt ∈ Set.range F.freeNode
    · by_cases hc : ∃ d c, CapOwner A i d c
      · have hic : i < F.freeNode (capChild A hc) := (capChild_spec A hc).2.2.1
        rw [nd_capped hfree hlt hn hc] at hD ⊢
        dsimp only at hD ⊢
        have hy := analyticAt_const (v := ((capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) : ℝ) : ℂ))
          |>.mul (analyticAt_cexp.comp (h _ hic))
        exact (h _ (succNode_lt i hlt)).add (hy.mul (analyticAt_const.sub
          (analyticAt_cexp.comp (((analyticAt_expShift _ _ z).div hy hD).neg))))
      · rw [nd_uncapped hfree hlt hn hc]
        exact (h _ (succNode_lt i hlt)).add (analyticAt_expShift _ _ z)
    · rw [nd_boundary hfree hlt hn]
      dsimp only
      have hit : i < descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)) :=
        lt_of_lt_of_le (succNode_lt i hlt) (descendant_ge _ _)
      exact ((analyticAt_cexp_iter ((analyticAt_cexp.comp (h _ hit)).pow 2) _).pow 2).add
        (analyticAt_expShift _ _ z)
  · rw [nd_dependent hfree]; exact analyticAt_const

theorem nd_real {r : ℕ} (hr : GoodIndex A s r) :
    ∀ i, i ∈ Set.range F.freeNode → ∀ u : ℝ, (nd A B s r i).G u = ((nd A B s r i).R u : ℂ) := by
  refine down_induction fun i ih hfree u => ?_
  by_cases hl : i.val + 1 = m
  · rw [nd_last hfree hl]; simp [Complex.ofReal_exp]
  have hlt : i.val + 1 < m := by have := i.isLt; omega
  by_cases hn : succNode i hlt ∈ Set.range F.freeNode
  · by_cases hc : ∃ d c, CapOwner A i d c
    · have hic : i < F.freeNode (capChild A hc) := (capChild_spec A hc).2.2.1
      rw [nd_capped hfree hlt hn hc]
      dsimp only
      rw [ih _ (succNode_lt i hlt) hn u, ih _ hic ⟨_, rfl⟩ u]
      unfold capFun expGap
      push_cast
      try ring_nf
    · rw [nd_uncapped hfree hlt hn hc]
      dsimp only
      rw [ih _ (succNode_lt i hlt) hn u]
      unfold expGap
      push_cast
      try ring_nf
  · rw [nd_boundary hfree hlt hn]
    dsimp only
    have hit : i < descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)) :=
      lt_of_lt_of_le (succNode_lt i hlt) (descendant_ge _ _)
    rw [ih _ hit (chainLength_spec (F := F) _) u]
    unfold towerFun expGap
    rw [← Complex.ofReal_exp, ← Complex.ofReal_pow, complex_exp_iterate_ofReal]
    push_cast
    try ring_nf

theorem nd_den_real {r : ℕ} (hr : GoodIndex A s r) (i : Fin m) (u : ℝ) :
    (nd A B s r i).D u ≠ 0 := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [nd_last hfree hl]; exact one_ne_zero
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    by_cases hn : succNode i hlt ∈ Set.range F.freeNode
    · by_cases hc : ∃ d c, CapOwner A i d c
      · have hic : i < F.freeNode (capChild A hc) := (capChild_spec A hc).2.2.1
        rw [nd_capped hfree hlt hn hc]
        dsimp only
        rw [nd_real hr _ ⟨_, rfl⟩ u]
        set Zc := A.scale r (F.freeNode (capChild A hc))
        have hZ : 0 < Zc := A.positive _ _
        set τ := capTau (gapAt A r i (succNode i hlt)) Zc
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))
        have hτ : 0 < τ := capTau_pos _ _ _
        have hx : 0 < capX (gapAt A r i (succNode i hlt)) (τ * Zc) :=
          capX_pos (hr.2.1 i hlt hn) (capTau_mul_ge hZ)
        have hpos : 0 < τ * Real.exp ((nd A B s r (F.freeNode (capChild A hc))).R u) := by positivity
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
        exact_mod_cast hpos.ne'
      · rw [nd_uncapped hfree hlt hn hc]; exact one_ne_zero
    · rw [nd_boundary hfree hlt hn]; exact one_ne_zero
  · rw [nd_dependent hfree]; exact one_ne_zero

theorem nd_analytic_real {r : ℕ} (hr : GoodIndex A s r) :
    ∀ i (u : ℝ), AnalyticAt ℂ (nd A B s r i).G u :=
  down_induction fun i ih u => nd_G_analytic i (fun j hj => ih j hj u) (nd_den_real hr i u)

/-- Every cap value is nonzero. -/
theorem nd_den_ne (r : ℕ) (i : Fin m) (z : ℂ) : (nd A B s r i).D z ≠ 0 := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [nd_last hfree hl]; exact one_ne_zero
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    by_cases hn : succNode i hlt ∈ Set.range F.freeNode
    · by_cases hc : ∃ d c, CapOwner A i d c
      · rw [nd_capped hfree hlt hn hc]
        dsimp only
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (capTau_pos _ _ _).ne') (Complex.exp_ne_zero _)
      · rw [nd_uncapped hfree hlt hn hc]; exact one_ne_zero
    · rw [nd_boundary hfree hlt hn]; exact one_ne_zero
  · rw [nd_dependent hfree]; exact one_ne_zero

/-- With entire caps every complex node datum is entire. -/
theorem nd_entire (r : ℕ) : ∀ i (z : ℂ), AnalyticAt ℂ (nd A B s r i).G z :=
  down_induction fun i ih z => nd_G_analytic i (fun j hj => ih j hj z) (nd_den_ne r i z)

/-! ### Values at the anchor -/

theorem nd_anchor {r : ℕ} (hr : GoodIndex A s r) (hs : s.val + 1 = m) :
    ∀ i, (nd A B s r i).R (anchorAt A s r) = Real.log (A.scale r i) := by
  refine down_induction fun i ih => ?_
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · have his : i = s := Fin.ext (by omega)
      subst his
      rw [nd_last hfree hl]
      dsimp only
      unfold anchorAt
      exact Real.exp_log (Real.log_pos hr.1)
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    by_cases hn : succNode i hlt ∈ Set.range F.freeNode
    · by_cases hc : ∃ d c, CapOwner A i d c
      · have hic : i < F.freeNode (capChild A hc) := (capChild_spec A hc).2.2.1
        rw [nd_capped hfree hlt hn hc]
        dsimp only
        rw [ih _ (succNode_lt i hlt)]
        set Zc := A.scale r (F.freeNode (capChild A hc))
        have hZ : 0 < Zc := A.positive _ _
        set g := gapAt A r i (succNode i hlt)
        have hg : 0 < g := hr.2.1 i hlt hn
        set τ := capTau g Zc ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))
        have hy : 2 * g ≤ τ * Zc := capTau_mul_ge hZ
        unfold capFun expGap
        rw [sub_self, Real.exp_zero, mul_one, ih _ hic, Real.exp_log hZ, capX_cap hg hy]
        simp only [g, gapAt]; ring
      · rw [nd_uncapped hfree hlt hn hc]
        dsimp only
        rw [ih _ (succNode_lt i hlt)]
        unfold expGap gapAt
        rw [sub_self, Real.exp_zero]; ring
    · rw [nd_boundary hfree hlt hn]
      dsimp only
      have hit : i < descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)) :=
        lt_of_lt_of_le (succNode_lt i hlt) (descendant_ge _ _)
      unfold towerFun expGap towerX
      rw [ih _ hit, Real.exp_log (A.positive _ _), sub_self, Real.exp_zero]
      ring
  · rw [nd_dependent hfree]
    dsimp only
    rw [A.exact_dependency r i hfree]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, ih j hij, Real.exp_log (A.positive _ _)]
    · rw [F.triangular i j (not_lt.1 hij)]; simp

end Hilbert16.FlagPaths
