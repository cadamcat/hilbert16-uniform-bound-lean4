import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
/-!
# The path-construction package

The node data at the good indices of a tail give free paths through the
anchor scales satisfying the continuation rules; the cap tunings vanish.
Source: 02-flags.tex:288–350.
-/

noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) (B : ℝ) (s : Fin m)

/-- The domain of the path at index `r`: right of the start, where every node
datum is analytic and every cap value is nonzero (this is the whole half-plane,
`pathDomain_eq`). -/
def pathDomain (r : ℕ) (start : ℝ) : Set ℂ :=
  {z | start < z.re ∧ ∀ i, AnalyticAt ℂ (nd A B s r i).G z ∧ (nd A B s r i).D z ≠ 0}

theorem pathDomain_open (r : ℕ) (start : ℝ) : IsOpen (pathDomain A B s r start) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h1 : ∀ᶠ w in 𝓝 z, start < w.re :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hz.1
  have h2 : ∀ i, ∀ᶠ w in 𝓝 z, AnalyticAt ℂ (nd A B s r i).G w := fun i =>
    (hz.2 i).1.eventually_analyticAt
  have h3 : ∀ i, ∀ᶠ w in 𝓝 z, (nd A B s r i).D w ≠ 0 := fun i =>
    (nd_D_analytic (fun j => (hz.2 j).1) i).continuousAt.eventually_ne (hz.2 i).2
  filter_upwards [h1, eventually_all.2 h2, eventually_all.2 h3] with w a b c
  exact ⟨a, fun i => ⟨b i, c i⟩⟩

/-- The path domain is the half-plane right of the start. -/
theorem pathDomain_eq (r : ℕ) (start : ℝ) : pathDomain A B s r start = {z | start < z.re} :=
  Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, fun i => ⟨nd_entire r i z, nd_den_ne r i z⟩⟩⟩

open Classical in
/-- The uncapped anchors at index `r`. -/
def uAnchor (r : ℕ) (i : Fin m) : Option ℝ :=
  if hfree : i ∈ Set.range F.freeNode then
    if hl : i.val + 1 = m then none
    else
      have hlt : i.val + 1 < m := by have := i.isLt; omega
      if succNode i hlt ∈ Set.range F.freeNode then
        if ∃ d c, CapOwner A i d c then none else some (gapAt A r i (succNode i hlt))
      else some (towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
        (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)))
  else none

variable {A B s}

theorem uAnchor_dep {r : ℕ} {i : Fin m} (hfree : i ∉ Set.range F.freeNode) : uAnchor A r i = none := by
  unfold uAnchor; rw [dif_neg hfree]

theorem uAnchor_last {r : ℕ} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (hl : i.val + 1 = m) :
    uAnchor A r i = none := by
  unfold uAnchor; rw [dif_pos hfree, dif_pos hl]

theorem uAnchor_capped {r : ℕ} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c) :
    uAnchor A r i = none := by
  have hl : ¬ i.val + 1 = m := by omega
  unfold uAnchor; rw [dif_pos hfree, dif_neg hl]; dsimp only; rw [if_pos hn, if_pos hc]

theorem uAnchor_uncapped {r : ℕ} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ¬ ∃ d c, CapOwner A i d c) :
    uAnchor A r i = some (gapAt A r i (succNode i hlt)) := by
  have hl : ¬ i.val + 1 = m := by omega
  unfold uAnchor; rw [dif_pos hfree, dif_neg hl]; dsimp only; rw [if_pos hn, if_neg hc]

theorem uAnchor_boundary {r : ℕ} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∉ Set.range F.freeNode) :
    uAnchor A r i = some (towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
        (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))) := by
  have hl : ¬ i.val + 1 = m := by omega
  unfold uAnchor; rw [dif_pos hfree, dif_neg hl]; dsimp only; rw [if_neg hn]

theorem uAnchor_pos {r : ℕ} (hr : GoodIndex A s r) (i : Fin m) (x : ℝ) (h : uAnchor A r i = some x) :
    0 < x := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [uAnchor_last hfree hl] at h; cases h
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    by_cases hn : succNode i hlt ∈ Set.range F.freeNode
    · by_cases hc : ∃ d c, CapOwner A i d c
      · rw [uAnchor_capped hfree hlt hn hc] at h; cases h
      · rw [uAnchor_uncapped hfree hlt hn hc] at h; cases h; exact hr.2.1 i hlt hn
    · rw [uAnchor_boundary hfree hlt hn] at h; cases h; exact hr.2.2 i hfree hlt hn
  · rw [uAnchor_dep hfree] at h; cases h

/-- The free path at a good index. -/
def freePathAt (hB : 0 ≤ B) (hs : s.val + 1 = m) (r : ℕ) (hr : GoodIndex A s r) : FreePath F where
  domain := pathDomain A B s r (anchorAt A s r - B - 1)
  domain_open := pathDomain_open A B s r _
  start := anchorAt A s r - B - 1
  ray u hu := ⟨by simpa using hu, fun i => ⟨nd_analytic_real hr i u, nd_den_real hr i u⟩⟩
  anchor := anchorAt A s r
  anchor_after_start := by linarith
  freeLog z l := (nd A B s r (F.freeNode l)).G z
  freeLog_analytic z hz := analyticAt_pi_iff.2 fun l => (hz.2 _).1
  freeLog_real u _ l := by
    show ((nd A B s r (F.freeNode l)).G u).im = 0
    rw [nd_real hr _ ⟨l, rfl⟩ u]; simp
  referenceBackground _ := A.background r
  referenceBackground_smooth := contDiff_const
  referenceLog i := (nd A B s r i).R
  referenceLog_smooth := fun i => (nd_smooth hr i).of_le le_top
  free_agreement i u _ := by
    show (nd A B s r (F.freeNode i)).R u = ((nd A B s r (F.freeNode i)).G u).re
    rw [nd_real hr _ ⟨i, rfl⟩ u]; simp
  dependent_agreement i u _ hi := by
    rw [nd_dependent hi]
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
    · rw [F.triangular i j (not_lt.1 hij)]; simp
  smallestNode := s
  smallest_last := hs
  smallest_free := last_mem_range hs
  smallest_log u _ := by
    show (nd A B s r s).R u = _
    rw [nd_last (last_mem_range hs) hs]
  uncappedAnchor := uAnchor A r
  uncapped_positive := uAnchor_pos hr

theorem rpow_exp_quarter (x : ℝ) : Real.rpow (Real.exp x) (-(1 / 4 : ℝ)) = Real.exp (-x / 4) := by
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]; ring_nf

theorem tau_of_not_capped {r : ℕ} {i : Fin m}
    (h : ¬ (i ∈ Set.range F.freeNode ∧ ∃ hlt : i.val + 1 < m,
      succNode i hlt ∈ Set.range F.freeNode ∧ ∃ d c, CapOwner A i d c)) :
    (nd A B s r i).τ = 0 := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [nd_last hfree hl]
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    by_cases hn : succNode i hlt ∈ Set.range F.freeNode
    · have hc : ¬ ∃ d c, CapOwner A i d c := fun hc => h ⟨hfree, hlt, hn, hc⟩
      rw [nd_uncapped hfree hlt hn hc]
    · rw [nd_boundary hfree hlt hn]
  · rw [nd_dependent hfree]

theorem rule_at (hB : 0 ≤ B) (hs : s.val + 1 = m) {r : ℕ} (hr : GoodIndex A s r) (l : Fin k) :
    FreeNodeRule A r (freePathAt hB hs r hr) B (fun l => (nd A B s r (F.freeNode l)).τ) l := by
  set i := F.freeNode l with hi
  have hfree : i ∈ Set.range F.freeNode := ⟨l, rfl⟩
  by_cases hl : i.val + 1 = m
  · refine Or.inl ⟨hl, fun z _ => ⟨?_, ?_⟩⟩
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
        refine ⟨hg, capX_pos hg hy, fun z _ => ?_⟩
        show (nd A B s r i).G z = (nd A B s r (F.freeNode next)).G z + _
        rw [nd_capped hfree hlt hn hc, hnext]
        rfl
    · left
      refine ⟨hc, hr.2.1 i hlt hn, ?_, fun z _ => ?_⟩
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
      refine ⟨by rw [← hx]; exact hr.2.2 i hfree hlt hn, ?_, fun z _ => ?_⟩
      · show uAnchor A r i = some _
        rw [uAnchor_boundary hfree hlt hn, hx]
      · show (nd A B s r i).G z = ((Complex.exp^[ℓ - 1])
          (Complex.exp ((nd A B s r (F.freeNode terminal)).G z) ^ 2)) ^ 2 +
          ((Real.log (A.scale r (F.freeNode l)) -
            ((Real.exp^[ℓ - 1]) (A.scale r (F.freeNode terminal) ^ 2)) ^ 2 : ℝ) : ℂ) *
            Complex.exp (z - (anchorAt A s r : ℂ))
        rw [nd_boundary hfree hlt hn, ← hx, hterm]

end Hilbert16.FlagPaths
