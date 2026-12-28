import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
/-!
# Exact translation of exponential monomials

Two determinations of the same free path differ only through their dependent
backgrounds. Their exact triangular equations give the rate differences and
dependent-power reductions used in the downward translation of a monomial.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The exponent in the dependent-rate comparison contains only strictly
later scales. Source: 04-calculus.tex:315–329. -/
def rateTranslationExponent (B B' : BandDetermination P) (i : Fin m) (z : ℂ) : ℂ :=
  (∑ l ∈ Finset.univ.filter (i < ·),
    (F.coefficient i l : ℂ) * (B.scale l z - B'.scale l z)) +
      B.background z i - B'.background z i

/-- A triangular coefficient row is exactly its strictly later part. -/
theorem triangular_sum (i : Fin m) (v : Fin m → ℂ) :
    (∑ l, (F.coefficient i l : ℂ) * v l) =
      ∑ l ∈ Finset.univ.filter (i < ·), (F.coefficient i l : ℂ) * v l := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l _ hl
  have hli : l ≤ i := le_of_not_gt (by simpa using hl)
  simp [F.triangular i l hli]

/-- Free logarithms and free scales do not change with the background.
Source: 04-calculus.tex:315–316. -/
theorem free_scale_unchanged (B B' : BandDetermination P) (l : Fin k) (z : ℂ)
    (hz : z ∈ B.domain) (hz' : z ∈ B'.domain) :
    B.scale (F.freeNode l) z = B'.scale (F.freeNode l) z := by
  simp only [BandDetermination.scale, B.free_identity z hz l,
    B'.free_identity z hz' l]

/-- The actual difference of dependent logarithms is the finite later-rate
exponent, including the actual background difference.
Source: 04-calculus.tex:317–324. -/
theorem dependent_logarithm_difference (B B' : BandDetermination P) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) (z : ℂ)
    (hz : z ∈ B.domain) (hz' : z ∈ B'.domain) :
    B.logarithm i z - B'.logarithm i z = rateTranslationExponent B B' i z := by
  rw [B.dependency_identity z hz i hi, B'.dependency_identity z hz' i hi]
  simp only [rateTranslationExponent, BandDetermination.scale, mul_sub,
    Finset.sum_sub_distrib]
  rw [triangular_sum i (fun l => Complex.exp (B.logarithm l z)),
    triangular_sum i (fun l => Complex.exp (B'.logarithm l z))]
  ring

/-- The exact rate-difference identity precedes every Taylor truncation.
Source: 04-calculus.tex:317–324. -/
theorem dependent_rate_difference (B B' : BandDetermination P) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) (z : ℂ)
    (hz : z ∈ B.domain) (hz' : z ∈ B'.domain) :
    B.scale i z - B'.scale i z =
      B'.scale i z * (Complex.exp (rateTranslationExponent B B' i z) - 1) := by
  rw [← dependent_logarithm_difference B B' i hi z hz hz']
  simp only [BandDetermination.scale, Complex.exp_sub]
  field_simp

/-- Integer powers of dependent scales reduce to analytic background factors
and shifts in strictly later scales. Source: 04-calculus.tex:330–336. -/
theorem dependent_scale_power (B : BandDetermination P) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) (p : ℕ) (z : ℂ) (hz : z ∈ B.domain) :
    (B.scale i z) ^ p = Complex.exp ((p : ℂ) * B.background z i) *
      ∏ l ∈ Finset.univ.filter (i < ·),
        Complex.exp (((p : ℂ) * (F.coefficient i l : ℂ)) * B.scale l z) := by
  classical
  rw [BandDetermination.scale, ← Complex.exp_nat_mul,
    B.dependency_identity z hz i hi]
  change Complex.exp ((p : ℂ) * ((∑ l, (F.coefficient i l : ℂ) * B.scale l z) +
    B.background z i)) = _
  rw [triangular_sum, mul_add, Complex.exp_add, mul_comm]
  congr 1
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro l _
  rw [mul_assoc]

/-- An exact later-rate shift leaves its current inner factor outside the
correction. Source: 04-calculus.tex:337–347. -/
theorem later_shift_factorization (γ Z Δ : ℂ) :
    Complex.exp (-γ * (Z + Δ)) =
      Complex.exp (-γ * Z) * Complex.exp (-γ * Δ) := by
  rw [mul_add, Complex.exp_add]

/-- The finite numerical Taylor polynomial used in a rate translation. -/
def exponentialTaylor (N : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ Finset.range N, z ^ p / (p.factorial : ℂ)

/-- A Taylor remainder bound with no smallness restriction on its argument.
Source: 04-calculus.tex:325–329,344–350. -/
theorem exponentialTaylor_remainder (N : ℕ) (z : ℂ) :
    ‖Complex.exp z - exponentialTaylor N z‖ ≤ ‖z‖ ^ N * Real.exp ‖z‖ :=
  Complex.norm_exp_sub_sum_le_norm_mul_exp z N

/-- The shifted exponential has the stated finite Taylor approximation with
its exact retained inner factor. Source: 04-calculus.tex:337–350. -/
theorem later_shift_taylor_remainder (γ Z Δ : ℂ) (N : ℕ) :
    ‖Complex.exp (-γ * (Z + Δ)) -
      Complex.exp (-γ * Z) * exponentialTaylor N (-γ * Δ)‖ ≤
        Real.exp (-γ * Z).re * ‖-γ * Δ‖ ^ N * Real.exp ‖-γ * Δ‖ := by
  rw [later_shift_factorization, ← mul_sub, norm_mul, Complex.norm_exp]
  exact (mul_le_mul_of_nonneg_left (exponentialTaylor_remainder N (-γ * Δ))
    (Real.exp_pos _).le).trans_eq (by ring)

/-- The source rate-difference formula feeds the finite Taylor estimate
directly, without replacing either actual band determination.
Source: 04-calculus.tex:317–350. -/
theorem dependent_later_shift_taylor (B B' : BandDetermination P) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) (z : ℂ) (hz : z ∈ B.domain)
    (hz' : z ∈ B'.domain) (γ : ℂ) (N : ℕ) :
    let Δ := B'.scale i z * (Complex.exp (rateTranslationExponent B B' i z) - 1)
    ‖Complex.exp (-γ * B.scale i z) -
      Complex.exp (-γ * B'.scale i z) * exponentialTaylor N (-γ * Δ)‖ ≤
        Real.exp (-γ * B'.scale i z).re * ‖-γ * Δ‖ ^ N * Real.exp ‖-γ * Δ‖ := by
  dsimp only
  have heq := dependent_rate_difference B B' i hi z hz hz'
  have hsum : B.scale i z = B'.scale i z +
      B'.scale i z * (Complex.exp (rateTranslationExponent B B' i z) - 1) := by
    linear_combination heq
  conv_lhs => rw [hsum]
  exact later_shift_taylor_remainder _ _ _ N

variable {Tag : Type} {b : Space n} {C : PacketCore Tag F n b}

/-- Finite formula sums evaluate as actual finite sums. -/
theorem formula_sum_eval (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simpa [PacketFormula.sum, PacketFormula.eval] using congrArg (f.eval v x + ·) ih

/-- The normalization formula has the exact current-scale exponential value.
Source: 04-calculus.tex:337–354. -/
theorem normalization_eval (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i, (ν i : ℂ) * Complex.exp (v (.logarithm sign j i) x)) := by
  simp [PacketFormula.normalization, PacketFormula.eval, formula_sum_eval,
    List.map_ofFn, List.sum_ofFn]

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.dependent_rate_difference
#print axioms Hilbert16.PacketCalculus.dependent_scale_power
#print axioms Hilbert16.PacketCalculus.dependent_later_shift_taylor
#print axioms Hilbert16.PacketCalculus.normalization_eval
