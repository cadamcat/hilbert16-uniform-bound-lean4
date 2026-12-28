import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.FlagPaths.RealBlockEnd
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
/-! # Free rates along the constructed real rays -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cap

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

private theorem tower_rate {L : ℕ} (hL : 0 < L) {u : ℝ} {f : ℝ → ℝ}
    (smooth : Smooth f) (pos : 1 ≤ f u) (rate : 1 ≤ deriv f u)
    {x : ℝ} (hx : 0 < x) (a : ℝ) :
    1 ≤ deriv (fun v => towerFun L f v + expGap x a v) u := by
  let g := fun t => 2 * f t
  have sm : Smooth g := smooth.const_mul 2
  have dg : 1 ≤ deriv g u := by
    unfold g
    rw [deriv_const_mul _ ((smooth 1).differentiable (by norm_num) u)]
    linarith
  have hg : 1 ≤ g u := by unfold g; linarith
  have below := hg.trans (le_levelFun g L u)
  have slope := (levelFun_deriv_ge sm (by linarith) dg L).1
  have level := levelFun_smooth sm L
  have sq : deriv (fun t => levelFun L g t ^ 2) u =
      2 * levelFun L g u * deriv (levelFun L g) u := by
    have d := ((level 1).differentiable (by norm_num) u).hasDerivAt
    change deriv (levelFun L g ^ 2) u = _
    simpa using (d.pow 2).deriv
  rw [towerFun_eq hL,deriv_add_smooth (fun n => (level n).pow 2) (expGap_smooth _ _),
    sq,deriv_expGap]
  have prod := one_le_mul_of_one_le_of_one_le below slope
  linarith [expGap_pos hx a u]

private theorem cap_rate {u : ℝ} {f g : ℝ → ℝ} (sf : Smooth f) (sg : Smooth g)
    (df : 1 ≤ deriv f u) (dg : 1 ≤ deriv g u)
    {x τ : ℝ} (hx : 0 < x) (ht : 0 < τ) (a : ℝ) :
    1 ≤ deriv (fun v => f v + capFun x a τ g v) u := by
  rw [deriv_add_smooth sf (capFun_smooth hx ht sg)]
  exact df.trans (le_add_of_nonneg_right
    ((capFun_pos hx ht u).le.trans (capFun_deriv_bounds hx ht sg dg).1))

/-- The selected explicit paths have large free logarithms
and positive rates even on the finitely many initial rays.
This allows one common real threshold to include all members.
Source: `02-flags.tex:288–350,429–487`. -/
theorem node_rate {r : ℕ} {s : Fin m} (hr : GoodIndex A s r) {u : ℝ} (hu : 0 ≤ u) :
    ∀ i, i ∈ Set.range F.freeNode → 1 ≤ deriv (nd A B s r i).R u := by
  have sm (i) : Smooth (nd A B s r i).R :=
    fun n => (nd_smooth hr i).of_le (by exact_mod_cast le_top)
  refine down_induction fun i ih free => ?_
  by_cases last : i.val + 1 = m
  · rw [nd_last free last]
    exact (Real.hasDerivAt_exp u).deriv.symm ▸ Real.one_le_exp hu
  have lt : i.val + 1 < m := by omega
  by_cases hn : succNode i lt ∈ Set.range F.freeNode
  · have old := ih _ (succNode_lt i lt) hn
    by_cases cap : ∃ d c, CapOwner A i d c
    · have child := ih _ (capChild_spec A cap).2.2.1 ⟨_,rfl⟩
      rw [nd_capped free lt hn cap]
      exact cap_rate (sm _) (sm _) old child
        (capX_pos (hr.2.1 i lt hn) (capTau_mul_ge (A.positive _ _))) (capTau_pos _ _ _) _
    · rw [nd_uncapped free lt hn cap]
      dsimp only
      rw [deriv_add_smooth (sm _) (expGap_smooth _ _),deriv_expGap]
      exact old.trans (le_add_of_nonneg_right (expGap_pos (hr.2.1 i lt hn) _ _).le)
  · let j := succNode i lt
    let L := chainLength (F := F) j
    have low : 1 ≤ (nd A B s r (descendant (F := F) j L)).R u :=
      (Real.one_le_exp hu).trans (nd_exp_le hr _ (chainLength_spec _) u)
    have rate := ih _ ((succNode_lt i lt).trans_le (descendant_ge (F := F) j L)) (chainLength_spec _)
    rw [nd_boundary free lt hn]
    exact tower_rate (chainLength_pos hn) (sm _) low rate (hr.2.2 i free lt hn) _

#print axioms node_rate

end Hilbert16.CleanRoom.Cap
