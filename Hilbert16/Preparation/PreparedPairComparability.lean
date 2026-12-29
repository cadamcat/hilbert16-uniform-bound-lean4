import Hilbert16.Preparation.DefinableArithmetic
/-!
# Pairwise comparability for simultaneous preparation

Two definable scalar functions over a definable base admit a finite
definable partition into pieces on each of which one of them dominates
the other. This is the pairwise form of the simultaneous-reduction
comparability clause: on each piece, one of the two ratios is bounded,
which is the input shape the domination-driven sum step consumes.
-/

namespace Hilbert16.Preparation

open Set

/-- Nonpositive sublevel sets of definable scalar functions are definable. -/
theorem GloballySubanalyticOn.sublevel_nonpos {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℝ} (hf : GloballySubanalyticOn B f) :
    GloballySubanalytic {x | x ∈ B ∧ f x ≤ 0} := by
  have hH : GloballySubanalytic {z : Space (n + 1) | z (Fin.last n) ≤ 0} := by
    have hpos := GloballySubanalytic.polynomial_lt (MvPolynomial.C (0 : ℝ))
      (MvPolynomial.X (Fin.last n))
    have hcomp := hpos.compl
    convert hcomp using 1
    ext z
    simp only [Set.mem_ofPred_eq, mem_compl_iff, MvPolynomial.eval_C,
      MvPolynomial.eval_X, not_lt]
  have hG : GloballySubanalytic
      {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} := hf
  have hP := (hG.inter hH).projection
  convert hP using 1
  ext x
  constructor
  · rintro ⟨hxB, hle⟩
    refine ⟨f x, ⟨by simpa only [Fin.init_snoc] using hxB, ?_⟩, ?_⟩
    · simp only [Fin.snoc_last, Fin.init_snoc]
    · simpa only [Set.mem_ofPred_eq, Fin.snoc_last] using hle
  · rintro ⟨t, hmemG, hmemH⟩
    have hGB : x ∈ B := by simpa only [Fin.init_snoc] using hmemG.1
    have hEq : t = f x := by
      simpa only [Fin.snoc_last, Fin.init_snoc] using hmemG.2
    have hle : t ≤ 0 := by
      simpa only [Set.mem_ofPred_eq, Fin.snoc_last] using hmemH
    exact ⟨hGB, by rw [← hEq]; exact hle⟩
