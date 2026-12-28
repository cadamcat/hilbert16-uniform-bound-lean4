import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionPackage
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
/-! # Global free-node identities of the explicit node construction -/

noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint

/- Source: 02-flags.tex:288–336,429–487; 03-separation.tex:959–980.
Port ConstructionPackage.rule_at with the four unused z-in-domain binders
removed. Its proof already uses nd_last/nd_capped/nd_uncapped/nd_boundary
as global equalities; all GoodIndex/tuning/anchor calculations stay identical.
The boundary descendant chain and capped reciprocal expression are unchanged.
Do not derive a global formula from an arbitrary domain-restricted rule. -/
theorem global_rule_at {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (B : ℝ) (s : Fin m) (hB : 0 ≤ B)
    (hs : s.val + 1 = m) (r : ℕ) (hr : GoodIndex A s r) (l : Fin k) :
    GlobalFreeNodeRule A r (freePathAt (A := A) (B := B) (s := s) hB hs r hr) B
      (fun t => (nd A B s r (F.freeNode t)).τ) l := by
  set i := F.freeNode l with hi
  have hfree : i ∈ Set.range F.freeNode := ⟨l, rfl⟩
  by_cases hl : i.val + 1 = m
  · refine Or.inl ⟨hl, fun z => ⟨?_, ?_⟩⟩
    · show (nd A B s r i).G z = _
      rw [nd_last hfree hl]
    · show uAnchor A r i = none
      exact uAnchor_last hfree hl
  have hlt : i.val + 1 < m := by have := i.isLt; omega
  by_cases hn : succNode i hlt ∈ Set.range F.freeNode
  · obtain ⟨next, hnext⟩ := hn
    have hnv : (F.freeNode next).val = i.val + 1 := by rw [hnext]; rfl
    refine Or.inr (Or.inl ⟨next, hnv, ?_⟩)
    have hn : succNode i hlt ∈ Set.range F.freeNode := ⟨next, hnext⟩
    have hgap : Real.log (A.scale r i) - Real.log (A.scale r (F.freeNode next)) =
        gapAt A r i (succNode i hlt) := by rw [hnext]; rfl
    dsimp only
    rw [hgap]
    by_cases hc : ∃ d c, CapOwner A i d c
    · right
      have hown := capChild_spec A hc
      set c := capChild A hc
      set Zc := A.scale r (F.freeNode c)
      have hZ : 0 < Zc := A.positive _ _
      set g := gapAt A r i (succNode i hlt)
      have hg : 0 < g := hr.2.1 i hlt hn
      have hτ : (nd A B s r i).τ = capTau g Zc
          ((nd A B s r (F.freeNode c)).R (anchorAt A s r - B)) := by
        rw [nd_capped hfree hlt hn hc]
      set τ := capTau g Zc ((nd A B s r (F.freeNode c)).R (anchorAt A s r - B))
      have hτpos : 0 < τ := capTau_pos _ _ _
      have hy : 2 * g ≤ τ * Zc := capTau_mul_ge hZ
      refine ⟨Classical.choose hc, c, hown, ?_, ?_, ?_, ?_, ?_⟩
      · show 0 < (nd A B s r i).τ
        rw [hτ]; exact hτpos
      · show g < (nd A B s r i).τ * Zc
        rw [hτ]; linarith
      · show Real.rpow (Real.exp ((nd A B s r (F.freeNode c)).R (anchorAt A s r - B)))
          (-(1 / 4 : ℝ)) ≤ (nd A B s r i).τ
        rw [hτ, rpow_exp_quarter]; exact le_max_right _ _
      · show uAnchor A r i = none
        exact uAnchor_capped hfree hlt hn hc
      · show 0 < g ∧ 0 < capX g ((nd A B s r i).τ * Zc) ∧ _
        rw [hτ]
        refine ⟨hg, capX_pos hg hy, fun z => ?_⟩
        show (nd A B s r i).G z = (nd A B s r (F.freeNode next)).G z + _
        rw [nd_capped hfree hlt hn hc, hnext]
        rfl
    · left
      refine ⟨hc, hr.2.1 i hlt hn, ?_, fun z => ?_⟩
      · show uAnchor A r i = some _
        exact uAnchor_uncapped hfree hlt hn hc
      · show (nd A B s r i).G z = (nd A B s r (F.freeNode next)).G z + _
        rw [nd_uncapped hfree hlt hn hc, hnext]
        rfl
  · set n := succNode i hlt
    set ℓ := chainLength (F := F) n
    have hspec := chainLength_spec (F := F) n
    set terminal := Classical.choose hspec
    have hterm : F.freeNode terminal = descendant (F := F) n ℓ := Classical.choose_spec hspec
    refine Or.inr (Or.inr ⟨ℓ, fun a => descendant (F := F) n a.val, terminal, chainLength_pos hn,
      rfl, hterm.symm, fun a => ?_, ?_⟩)
    · show LeadingChild F (descendant (F := F) n a.val) (descendant (F := F) n (a.val + 1))
      have hnot := chainLength_min (F := F) n a.isLt
      simp only [descendant, hnot, ↓reduceDIte]
      exact leadingChild_leadingOf hnot
    · dsimp only
      have hx : towerX (A.scale r i) (A.scale r (descendant (F := F) n ℓ)) ℓ =
          Real.log (A.scale r (F.freeNode l)) -
            ((Real.exp^[ℓ - 1]) (A.scale r (F.freeNode terminal) ^ 2)) ^ 2 := by
        rw [hterm]; rfl
      refine ⟨by rw [← hx]; exact hr.2.2 i hfree hlt hn, ?_, fun z => ?_⟩
      · show uAnchor A r i = some _
        rw [uAnchor_boundary hfree hlt hn, hx]
      · show (nd A B s r i).G z = ((Complex.exp^[ℓ - 1])
          (Complex.exp ((nd A B s r (F.freeNode terminal)).G z) ^ 2)) ^ 2 +
          ((Real.log (A.scale r (F.freeNode l)) -
            ((Real.exp^[ℓ - 1]) (A.scale r (F.freeNode terminal) ^ 2)) ^ 2 : ℝ) : ℂ) *
            Complex.exp (z - (anchorAt A s r : ℂ))
        rw [nd_boundary hfree hlt hn, ← hx, hterm]

end Hilbert16.FlagPaths
