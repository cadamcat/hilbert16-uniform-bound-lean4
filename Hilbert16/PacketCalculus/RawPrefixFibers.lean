import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.SupportAlgebra
/-!
# Finite collisions of reachable raw prefixes

Reachability reads the original child sets, including branches with zero
terminal array. Product coefficients at a fixed prefix use finitely many
pairs of these actual raw branches. Finiteness is proved one coordinate at
a time, allowing negative coordinates and infinite lexicographic segments.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped Pointwise

variable {m n : ℕ} {b : Space n}

/-- Every step of this prefix belongs to its original raw child set.
There is no test on the terminal coefficient germ.
Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:245–277. -/
def reachableRawPrefix (T : PacketTree m n b) (sign : Bool) {d : ℕ}
    (hd : d ≤ m) (α : Space d) : Prop :=
  ∀ i : Fin d, α i ∈ T.children sign ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
    (fun l => α ⟨l.val, lt_trans l.isLt i.isLt⟩)

theorem reachableRawPrefix_zero (T : PacketTree m n b) (sign : Bool) (α : Space 0) :
    reachableRawPrefix T sign (Nat.zero_le m) α := fun i => Fin.elim0 i

theorem reachableRawPrefix_init (T : PacketTree m n b) (sign : Bool)
    {d : ℕ} {hd : d + 1 ≤ m} {α : Space (d + 1)}
    (hα : reachableRawPrefix T sign hd α) :
    reachableRawPrefix T sign (Nat.le_trans (Nat.le_succ d) hd) (Fin.init α) := by
  intro i
  exact hα i.castSucc

theorem reachableRawPrefix_last (T : PacketTree m n b) (sign : Bool)
    {d : ℕ} {hd : d + 1 ≤ m} {α : Space (d + 1)}
    (hα : reachableRawPrefix T sign hd α) :
    α (Fin.last d) ∈ T.children sign ⟨d, by omega⟩ (Fin.init α) :=
  hα (Fin.last d)

/-- A left-finite real child set has a lower bound, even when it is empty. -/
theorem rawChildren_bddBelow {S : Set ℝ}
    (hS : ∀ M, (S ∩ Iic M).Finite) : BddBelow S := by
  obtain ⟨a, ha⟩ := (hS 0).bddBelow
  refine ⟨min a 0, ?_⟩
  intro x hx
  by_cases h : x ≤ 0
  · exact (min_le_left a 0).trans (ha ⟨hx, h⟩)
  · exact (min_le_right a 0).trans (le_of_not_ge h)

/-- Only finitely many next-child pairs can contribute below a fixed
sum ceiling. The two child exponents may be negative. -/
theorem finite_rawChildPairs_below {A B : Set ℝ}
    (hA : ∀ M, (A ∩ Iic M).Finite) (hB : ∀ M, (B ∩ Iic M).Finite) (M : ℝ) :
    {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 ≤ M}.Finite := by
  obtain ⟨a, ha⟩ := rawChildren_bddBelow hA
  obtain ⟨b, hb⟩ := rawChildren_bddBelow hB
  refine ((hA (M - b)).prod (hB (M - a))).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hsum⟩
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
  · change x ≤ M - b
    linarith [hb hy]
  · change y ≤ M - a
    linarith [ha hx]

/-- All raw branch pairs contributing to one output prefix, independently
of the values or support of their terminal germs.
Source: 04-calculus.tex:245–268,280–313. -/
def rawPrefixProductFiber (T U : PacketTree m n b) (sign : Bool) {d : ℕ}
    (hd : d ≤ m) (μ : Space d) : Set (Space d × Space d) :=
  {p | reachableRawPrefix T sign hd p.1 ∧
    reachableRawPrefix U sign hd p.2 ∧ p.1 + p.2 = μ}

/-- Successive fixed prefixes, rather than whole lexicographic initial
segments, give the finite raw collision fiber. -/
theorem finite_rawPrefixProductFiber (T U : PacketTree m n b) (sign : Bool)
    {d : ℕ} (hd : d ≤ m) (μ : Space d) :
    (rawPrefixProductFiber T U sign hd μ).Finite := by
  induction d with
  | zero => exact Set.toFinite _
  | succ d ih =>
      have hd' : d ≤ m := by omega
      let K := rawPrefixProductFiber T U sign hd' (Fin.init μ)
      have hK : K.Finite := ih hd' (Fin.init μ)
      let Q (p : Space d × Space d) : Set (ℝ × ℝ) :=
        {q | q.1 ∈ T.children sign ⟨d, by omega⟩ p.1 ∧
          q.2 ∈ U.children sign ⟨d, by omega⟩ p.2 ∧
            q.1 + q.2 ≤ μ (Fin.last d)}
      have hQ (p : Space d × Space d) : (Q p).Finite :=
        finite_rawChildPairs_below (T.children_left_finite sign ⟨d, by omega⟩ p.1)
          (U.children_left_finite sign ⟨d, by omega⟩ p.2) _
      have hfin := hK.biUnion (fun p _ => (hQ p).image
        (fun q => ((Fin.snoc p.1 q.1 : Space (d + 1)),
          (Fin.snoc p.2 q.2 : Space (d + 1)))))
      apply hfin.subset
      rintro p ⟨hleft, hright, hsum⟩
      have hp : (Fin.init p.1, Fin.init p.2) ∈ K := by
        refine ⟨reachableRawPrefix_init T sign hleft,
          reachableRawPrefix_init U sign hright, ?_⟩
        funext i
        exact congrFun hsum i.castSucc
      refine Set.mem_biUnion hp ⟨(p.1 (Fin.last d), p.2 (Fin.last d)), ?_, ?_⟩
      · refine ⟨reachableRawPrefix_last T sign hleft,
          reachableRawPrefix_last U sign hright, ?_⟩
        exact (congrFun hsum (Fin.last d)).le
      · exact Prod.ext (Fin.snoc_init_self p.1) (Fin.snoc_init_self p.2)

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.reachableRawPrefix_init
#print axioms Hilbert16.PacketCalculus.finite_rawChildPairs_below
#print axioms Hilbert16.PacketCalculus.finite_rawPrefixProductFiber
