import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathConstruction.Construction.Basics
import Hilbert16.PackageProofs.PathConstruction.Construction.NodeData
noncomputable section

namespace Hilbert16.PackageProofs.PathConstruction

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

end Hilbert16.PackageProofs.PathConstruction
