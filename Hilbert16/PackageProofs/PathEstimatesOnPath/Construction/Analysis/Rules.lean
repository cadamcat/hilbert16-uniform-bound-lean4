import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
/-!
# The continuation rule at each free node

The rule applying at a free node is determined by its successor: the last
node uses `e^s`; a free successor gives an uncapped gap unless the node owns
a cap; a dependent successor gives the block-boundary tower. The leading
chain of the boundary rule is unique.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

/-- The logarithmic gap of two scales at a selected index. -/
def gapAt (A : FlagSequence F) (q : ℕ) (i j : Fin m) : ℝ :=
  Real.log (A.scale q i) - Real.log (A.scale q j)

section Rules

variable {q : ℕ} {P : FreePath F} {τ : Fin k → ℝ} {l : Fin k}

theorem exists_ray_point (P : FreePath F) : ∃ z, z ∈ P.domain :=
  ⟨((P.start + 1 : ℝ) : ℂ), P.ray _ (by linarith)⟩

theorem rule_last (h : FreeNodeRule A q P B τ l) (hl : (F.freeNode l).val + 1 = m) :
    (∀ z ∈ P.domain, P.freeLog z l = Complex.exp z) ∧
      P.uncappedAnchor (F.freeNode l) = none := by
  rcases h with ⟨-, h⟩ | ⟨next, hnext, -⟩ | ⟨length, chain, terminal, -, h0, -⟩
  · obtain ⟨z, hz⟩ := exists_ray_point P
    exact ⟨fun z hz => (h z hz).1, (h z hz).2⟩
  · have := (F.freeNode next).isLt; omega
  · have := (chain 0).isLt; omega

theorem rule_uncapped (h : FreeNodeRule A q P B τ l) {next : Fin k}
    (hnext : (F.freeNode next).val = (F.freeNode l).val + 1)
    (hcap : ¬ ∃ d c, CapOwner A (F.freeNode l) d c) :
    0 < gapAt A q (F.freeNode l) (F.freeNode next) ∧
      P.uncappedAnchor (F.freeNode l) = some (gapAt A q (F.freeNode l) (F.freeNode next)) ∧
      ∀ z ∈ P.domain, P.freeLog z l = P.freeLog z next +
        (gapAt A q (F.freeNode l) (F.freeNode next) : ℂ) * Complex.exp (z - (P.anchor : ℂ)) := by
  rcases h with ⟨h1, -⟩ | ⟨next', hnext', h⟩ | ⟨length, chain, terminal, hlen, h0, -, hlink, -⟩
  · have := (F.freeNode next).isLt; omega
  · have hn : next' = next := F.freeNode.injective (Fin.ext (by rw [hnext', hnext]))
    subst hn
    rcases h with ⟨-, hgap, hanchor, hformula⟩ | ⟨d, c, hc, -⟩
    · exact ⟨hgap, hanchor, hformula⟩
    · exact absurd ⟨d, c, hc⟩ hcap
  · exfalso
    have hc0 : chain 0 = F.freeNode next := Fin.ext (by rw [h0, hnext])
    have := (hlink ⟨0, hlen⟩).1
    simp only [Fin.castSucc_mk, Fin.mk_zero] at this
    rw [hc0] at this
    exact this ⟨next, rfl⟩

/-- The data of a capped rule. -/
structure CappedRule (A : FlagSequence F) (q : ℕ) (P : FreePath F) (B : ℝ) (τ : Fin k → ℝ)
    (l next c : Fin k) : Prop where
  tuning_pos : 0 < τ l
  gap_lt : gapAt A q (F.freeNode l) (F.freeNode next) < τ l * A.scale q (F.freeNode c)
  tuning_floor : Real.rpow (P.scale (F.freeNode c) (P.anchor - B)) (-(1 / 4 : ℝ)) ≤ τ l
  uncapped : P.uncappedAnchor (F.freeNode l) = none
  gap_pos : 0 < gapAt A q (F.freeNode l) (F.freeNode next)
  input_pos : 0 < τ l * A.scale q (F.freeNode c) * Real.log (τ l * A.scale q (F.freeNode c) /
    (τ l * A.scale q (F.freeNode c) - gapAt A q (F.freeNode l) (F.freeNode next)))
  formula : ∀ z ∈ P.domain,
    let x := ((τ l * A.scale q (F.freeNode c) * Real.log (τ l * A.scale q (F.freeNode c) /
      (τ l * A.scale q (F.freeNode c) - gapAt A q (F.freeNode l) (F.freeNode next))) : ℝ) : ℂ) *
        Complex.exp (z - (P.anchor : ℂ))
    let y := (τ l : ℂ) * Complex.exp (P.freeLog z c)
    P.freeLog z l = P.freeLog z next + y * (1 - Complex.exp (-(x / y)))

theorem rule_capped (h : FreeNodeRule A q P B τ l) {next : Fin k}
    (hnext : (F.freeNode next).val = (F.freeNode l).val + 1) {d : Fin m} {c : Fin k}
    (hcap : CapOwner A (F.freeNode l) d c) : CappedRule A q P B τ l next c := by
  rcases h with ⟨h1, -⟩ | ⟨next', hnext', h⟩ | ⟨length, chain, terminal, hlen, h0, -, hlink, -⟩
  · have := (F.freeNode next).isLt; omega
  · have hn : next' = next := F.freeNode.injective (Fin.ext (by rw [hnext', hnext]))
    subst hn
    rcases h with ⟨hno, -⟩ | ⟨d', c', hc', htpos, hgap, hfloor, hunc, hgpos, hx, hformula⟩
    · exact absurd ⟨d, c, hcap⟩ hno
    · obtain ⟨-, rfl⟩ := capOwner_unique hcap hc'
      exact ⟨htpos, hgap, hfloor, hunc, hgpos, hx, hformula⟩
  · exfalso
    have hc0 : chain 0 = F.freeNode next := Fin.ext (by rw [h0, hnext])
    have := (hlink ⟨0, hlen⟩).1
    simp only [Fin.castSucc_mk, Fin.mk_zero] at this
    rw [hc0] at this
    exact this ⟨next, rfl⟩

/-- The data of a block-boundary rule. -/
structure BoundaryRule (A : FlagSequence F) (q : ℕ) (P : FreePath F) (l : Fin k)
    (length : ℕ) (chain : Fin (length + 1) → Fin m) (terminal : Fin k) : Prop where
  length_pos : 0 < length
  chain_zero : (chain 0).val = (F.freeNode l).val + 1
  chain_last : chain (Fin.last length) = F.freeNode terminal
  links : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)
  input_pos : 0 < Real.log (A.scale q (F.freeNode l)) -
    ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
  anchor : P.uncappedAnchor (F.freeNode l) = some (Real.log (A.scale q (F.freeNode l)) -
    ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2)
  formula : ∀ z ∈ P.domain, P.freeLog z l =
    ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
      ((Real.log (A.scale q (F.freeNode l)) -
        ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (z - (P.anchor : ℂ))

theorem rule_boundary (h : FreeNodeRule A q P B τ l) {n : Fin m}
    (hn : n.val = (F.freeNode l).val + 1) (hdep : n ∉ Set.range F.freeNode) :
    ∃ length chain terminal, BoundaryRule A q P l length chain terminal := by
  rcases h with ⟨h1, -⟩ | ⟨next', hnext', -⟩ | ⟨length, chain, terminal, hlen, h0, hlast, hlink, hx⟩
  · have := n.isLt; omega
  · exact absurd ⟨next', Fin.ext (by rw [hnext', hn])⟩ hdep
  · exact ⟨length, chain, terminal, hlen, h0, hlast, hlink, hx.1, hx.2.1, hx.2.2⟩

end Rules

/-! ### Uniqueness of leading chains -/

/-- The iterated leading descendants of a node. -/
def descendant (n : Fin m) : ℕ → Fin m
  | 0 => n
  | s + 1 =>
    if h : descendant n s ∈ Set.range F.freeNode then descendant n s
    else leadingOf (descendant n s) h

theorem chain_eq_descendant {length : ℕ} {chain : Fin (length + 1) → Fin m}
    (hlink : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) :
    ∀ s (hs : s ≤ length), chain ⟨s, by omega⟩ = descendant (F := F) (chain 0) s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have hlk := hlink ⟨s, by omega⟩
    have hcs : chain (Fin.castSucc ⟨s, by omega⟩) = descendant (F := F) (chain 0) s :=
      ih (by omega)
    rw [hcs] at hlk
    simp only [descendant]
    rw [dif_neg hlk.1]
    exact leadingChild_unique hlk (leadingChild_leadingOf hlk.1)

/-- The length of a leading chain is the first index of a free descendant. -/
theorem chain_length_eq {length length' : ℕ} {chain : Fin (length + 1) → Fin m}
    {chain' : Fin (length' + 1) → Fin m}
    (hlink : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ))
    (hlink' : ∀ a : Fin length', LeadingChild F (chain' a.castSucc) (chain' a.succ))
    (hfree : chain (Fin.last length) ∈ Set.range F.freeNode)
    (hfree' : chain' (Fin.last length') ∈ Set.range F.freeNode) (h0 : chain 0 = chain' 0) :
    length = length' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := (hlink' ⟨length, hlt⟩).1
    have e1 := chain_eq_descendant hlink' length hlt.le
    have e2 := chain_eq_descendant hlink length le_rfl
    simp only [Fin.castSucc_mk] at h1
    rw [e1, ← h0, ← e2] at h1
    exact h1 hfree
  · have h1 := (hlink ⟨length', hlt⟩).1
    have e1 := chain_eq_descendant hlink length' hlt.le
    have e2 := chain_eq_descendant hlink' length' le_rfl
    simp only [Fin.castSucc_mk] at h1
    rw [e1, h0, ← e2] at h1
    exact h1 hfree'

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
