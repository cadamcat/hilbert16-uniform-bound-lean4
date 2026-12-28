import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
/-!
# The explicit free paths

At each selected index the free logarithms are defined downward from the last
node: `e^z` at the last node, an exponential gap or a cap above a free
successor, and the block-boundary tower above a dependent successor. Real
logarithms of dependent nodes follow the triangular relations with the
selected backgrounds. Source: 02-flags.tex:288–350.
-/

noncomputable section

namespace Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-! ### Leading descendants -/

theorem descendant_ge (n : Fin m) : ∀ s, n ≤ descendant (F := F) n s := by
  intro s
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    simp only [descendant]
    split
    · exact ih
    · rename_i h
      exact ih.trans (leadingChild_leadingOf h).2.1.le

theorem descendant_free_or (n : Fin m) :
    ∀ s, descendant (F := F) n s ∈ Set.range F.freeNode ∨ n.val + s ≤ (descendant (F := F) n s).val := by
  intro s
  induction s with
  | zero => right; simp [descendant]
  | succ s ih =>
    simp only [descendant]
    split
    · rename_i h; exact Or.inl h
    · rename_i h
      rcases ih with h' | h'
      · exact absurd h' h
      · right
        have := (leadingChild_leadingOf h).2.1
        rw [Fin.lt_def] at this
        omega

theorem exists_free_descendant (n : Fin m) :
    ∃ s, descendant (F := F) n s ∈ Set.range F.freeNode := by
  rcases descendant_free_or (F := F) n m with h | h
  · exact ⟨m, h⟩
  · exact absurd (descendant (F := F) n m).isLt (by omega)

/-- The length of the leading chain from a node to its first free descendant. -/
def chainLength (n : Fin m) : ℕ := by
  classical
  exact Nat.find (exists_free_descendant (F := F) n)

theorem chainLength_spec (n : Fin m) :
    descendant (F := F) n (chainLength (F := F) n) ∈ Set.range F.freeNode := by
  classical
  unfold chainLength
  exact Nat.find_spec (exists_free_descendant (F := F) n)

theorem chainLength_min (n : Fin m) {s : ℕ} (hs : s < chainLength (F := F) n) :
    descendant (F := F) n s ∉ Set.range F.freeNode := by
  classical
  unfold chainLength at hs
  exact Nat.find_min (exists_free_descendant (F := F) n) hs

/-! ### Node data -/

/-- The real logarithm, the complex free logarithm, the cap value (the
denominator of the cap ratio) and the cap tuning at one node. -/
structure NodeData where
  R : ℝ → ℝ
  G : ℂ → ℂ
  D : ℂ → ℂ
  τ : ℝ

variable (A : FlagSequence F) (B : ℝ) (s : Fin m)

/-- The anchor parameter `log log Z_s` at index `r`. -/
def anchorAt (r : ℕ) : ℝ := Real.log (Real.log (A.scale r s))

/-- The cap child of a cap owner. -/
def capChild {i : Fin m} (hc : ∃ d c, CapOwner A i d c) : Fin k :=
  Classical.choose (Classical.choose_spec hc)

theorem capChild_spec {i : Fin m} (hc : ∃ d c, CapOwner A i d c) :
    CapOwner A i (Classical.choose hc) (capChild A hc) :=
  Classical.choose_spec (Classical.choose_spec hc)

/-- The cap tuning: twice the anchor gap ratio, at least the backstep floor. -/
def capTau (g Zc Rback : ℝ) : ℝ := max (2 * g / Zc) (Real.exp (-Rback / 4))

/-- The cap input from the anchor gap and the anchor cap value: the entire cap
`y (1 - e^(-x/y))` equals the gap at the anchor. -/
def capX (g y : ℝ) : ℝ := y * Real.log (y / (y - g))

/-- The anchor input of the block-boundary rule. -/
def towerX (Zi Zt : ℝ) (ℓ : ℕ) : ℝ := Real.log Zi - ((Real.exp^[ℓ - 1]) (Zt ^ 2)) ^ 2

open Classical in
/-- The data at node `i` and index `r`, defined downward from the last node. -/
def nd (r : ℕ) (i : Fin m) : NodeData :=
  if hfree : i ∈ Set.range F.freeNode then
    if hl : i.val + 1 = m then ⟨Real.exp, Complex.exp, fun _ => 1, 0⟩
    else
      have hlt : i.val + 1 < m := by have := i.isLt; omega
      have hdn : m - 1 - (succNode i hlt).val < m - 1 - i.val := by
        simp only [succNode]; omega
      if hn : succNode i hlt ∈ Set.range F.freeNode then
        if hc : ∃ d c, CapOwner A i d c then
          have hic : i < F.freeNode (capChild A hc) := (capChild_spec A hc).2.2.1
          have hdc : m - 1 - (F.freeNode (capChild A hc)).val < m - 1 - i.val := by
            have := Fin.lt_def.1 hic; have := (F.freeNode (capChild A hc)).isLt; omega
          let Dn := nd r (succNode i hlt)
          let Dc := nd r (F.freeNode (capChild A hc))
          let a := anchorAt A s r
          let Zc := A.scale r (F.freeNode (capChild A hc))
          let g := gapAt A r i (succNode i hlt)
          let τ := capTau g Zc (Dc.R (a - B))
          let x₀ := capX g (τ * Zc)
          ⟨fun u => Dn.R u + capFun x₀ a τ Dc.R u,
            fun z => Dn.G z + (τ : ℂ) * Complex.exp (Dc.G z) *
              (1 - Complex.exp (-((x₀ : ℂ) * Complex.exp (z - (a : ℂ)) /
                ((τ : ℂ) * Complex.exp (Dc.G z))))),
            fun z => (τ : ℂ) * Complex.exp (Dc.G z), τ⟩
        else
          let Dn := nd r (succNode i hlt)
          let a := anchorAt A s r
          let g := gapAt A r i (succNode i hlt)
          ⟨fun u => Dn.R u + expGap g a u,
            fun z => Dn.G z + (g : ℂ) * Complex.exp (z - (a : ℂ)), fun _ => 1, 0⟩
      else
        have hit : i < descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)) :=
          lt_of_lt_of_le (succNode_lt i hlt) (descendant_ge _ _)
        have hdt : m - 1 - (descendant (F := F) (succNode i hlt)
            (chainLength (F := F) (succNode i hlt))).val < m - 1 - i.val := by
          have := Fin.lt_def.1 hit
          have := (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt))).isLt
          omega
        let ℓ := chainLength (F := F) (succNode i hlt)
        let t := descendant (F := F) (succNode i hlt) ℓ
        let Dt := nd r t
        let a := anchorAt A s r
        let x₀ := towerX (A.scale r i) (A.scale r t) ℓ
        ⟨fun u => towerFun ℓ Dt.R u + expGap x₀ a u,
          fun z => ((Complex.exp^[ℓ - 1]) (Complex.exp (Dt.G z) ^ 2)) ^ 2 +
            (x₀ : ℂ) * Complex.exp (z - (a : ℂ)), fun _ => 1, 0⟩
  else
    ⟨fun u => ∑ j : Fin m, F.coefficient i j *
        Real.exp (if h : i < j then
          have : m - 1 - j.val < m - 1 - i.val := by
            have := Fin.lt_def.1 h; have := j.isLt; omega
          (nd r j).R u else 0) + A.background r i,
      fun _ => 0, fun _ => 1, 0⟩
termination_by m - 1 - i.val

/-! ### The defining equations -/

variable {A B s}

theorem nd_last {r : ℕ} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (hl : i.val + 1 = m) :
    nd A B s r i = ⟨Real.exp, Complex.exp, fun _ => 1, 0⟩ := by
  rw [nd]; simp only [hfree, hl, ↓reduceDIte]

theorem nd_uncapped {r : ℕ} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ¬ ∃ d c, CapOwner A i d c) :
    nd A B s r i = ⟨fun u => (nd A B s r (succNode i hlt)).R u +
        expGap (gapAt A r i (succNode i hlt)) (anchorAt A s r) u,
      fun z => (nd A B s r (succNode i hlt)).G z +
        (gapAt A r i (succNode i hlt) : ℂ) * Complex.exp (z - (anchorAt A s r : ℂ)),
      fun _ => 1, 0⟩ := by
  have hl : ¬ i.val + 1 = m := by omega
  rw [nd]; simp only [hfree, hl, hn, hc, ↓reduceDIte]

theorem nd_capped {r : ℕ} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c) :
    nd A B s r i =
      let Dn := nd A B s r (succNode i hlt)
      let Dc := nd A B s r (F.freeNode (capChild A hc))
      let a := anchorAt A s r
      let Zc := A.scale r (F.freeNode (capChild A hc))
      let g := gapAt A r i (succNode i hlt)
      let τ := capTau g Zc (Dc.R (a - B))
      let x₀ := capX g (τ * Zc)
      ⟨fun u => Dn.R u + capFun x₀ a τ Dc.R u,
        fun z => Dn.G z + (τ : ℂ) * Complex.exp (Dc.G z) *
          (1 - Complex.exp (-((x₀ : ℂ) * Complex.exp (z - (a : ℂ)) /
            ((τ : ℂ) * Complex.exp (Dc.G z))))),
        fun z => (τ : ℂ) * Complex.exp (Dc.G z), τ⟩ := by
  have hl : ¬ i.val + 1 = m := by omega
  rw [nd]; simp only [hfree, hl, hn, hc, ↓reduceDIte]

theorem nd_boundary {r : ℕ} {i : Fin m} (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∉ Set.range F.freeNode) :
    nd A B s r i =
      let ℓ := chainLength (F := F) (succNode i hlt)
      let t := descendant (F := F) (succNode i hlt) ℓ
      let Dt := nd A B s r t
      let a := anchorAt A s r
      let x₀ := towerX (A.scale r i) (A.scale r t) ℓ
      ⟨fun u => towerFun ℓ Dt.R u + expGap x₀ a u,
        fun z => ((Complex.exp^[ℓ - 1]) (Complex.exp (Dt.G z) ^ 2)) ^ 2 +
          (x₀ : ℂ) * Complex.exp (z - (a : ℂ)), fun _ => 1, 0⟩ := by
  have hl : ¬ i.val + 1 = m := by omega
  rw [nd]; simp only [hfree, hl, hn, ↓reduceDIte]

theorem nd_dependent {r : ℕ} {i : Fin m} (hfree : i ∉ Set.range F.freeNode) :
    nd A B s r i = ⟨fun u => ∑ j : Fin m, F.coefficient i j *
        Real.exp (if i < j then (nd A B s r j).R u else 0) + A.background r i,
      fun _ => 0, fun _ => 1, 0⟩ := by
  rw [nd]; simp only [hfree, ↓reduceDIte, dite_eq_ite]

end Hilbert16.FlagPaths
