import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathConstruction.Construction.Basics
import Hilbert16.PackageProofs.PathConstruction.Construction.NodeData
import Hilbert16.PackageProofs.PathConstruction.Construction.RealProperties
noncomputable section

namespace Hilbert16.PackageProofs.PathConstruction

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

variable {A : FlagSequence F} {B : ℝ} {s : Fin m}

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

end Hilbert16.PackageProofs.PathConstruction
