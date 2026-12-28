import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.Statements
/-!
# Definability of polynomial families

Definable coefficient functions and a uniform degree bound give definable
joint evaluation and definable zero relations in definable scalar windows.
-/

namespace Hilbert16.Preparation

open Set
open scoped BigOperators

/-- Agreement on the domain preserves definability of a scalar function. -/
theorem GloballySubanalyticOn.congr {n : ℕ} {B : Set (Space n)}
    {f g : Space n → ℝ} (hf : GloballySubanalyticOn B f) (hfg : EqOn f g B) :
    GloballySubanalyticOn B g := by
  unfold GloballySubanalyticOn at hf ⊢
  convert hf using 1
  ext z
  constructor
  · rintro ⟨hz, ht⟩
    exact ⟨hz, ht.trans (hfg hz).symm⟩
  · rintro ⟨hz, ht⟩
    exact ⟨hz, ht.trans (hfg hz)⟩

/-- Constant level sets of definable functions are definable. -/
theorem GloballySubanalyticOn.eq_const {n : ℕ} {B : Set (Space n)}
    {f : Space n → ℝ} (hf : GloballySubanalyticOn B f) (a : ℝ) :
    GloballySubanalytic {x : Space n | x ∈ B ∧ f x = a} := by
  let p : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    Fin.snoc (fun i => MvPolynomial.X i) (MvPolynomial.C a)
  have hp (x : Space n) : (fun j => MvPolynomial.eval x (p j)) = Fin.snoc x a := by
    change (MvPolynomial.eval x) ∘
      Fin.snoc (fun i => MvPolynomial.X i) (MvPolynomial.C a) = _
    rw [Fin.comp_snoc]
    simp only [Function.comp_def, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have h := GloballySubanalytic.polynomialPreimage hf p
  convert h using 1
  ext x
  change (x ∈ B ∧ f x = a) ↔
    (fun j => MvPolynomial.eval x (p j)) ∈
      {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}
  rw [hp]
  change (x ∈ B ∧ f x = a) ↔
    (Fin.init (Fin.snoc x a : Space (n + 1)) ∈ B ∧
      (Fin.snoc x a : Space (n + 1)) (Fin.last n) =
        f (Fin.init (Fin.snoc x a : Space (n + 1))))
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact and_congr_right fun _ => eq_comm

/-- A uniformly bounded-degree polynomial family with definable coefficients evaluates definably. -/
theorem globallySubanalyticOn_polynomialFamily_eval {n d : ℕ}
    {B : Set (Space n)} {P : Space n → Polynomial ℝ}
    (hB : GloballySubanalytic B)
    (hcoeff : ∀ k : Fin (d + 1),
      GloballySubanalyticOn B (fun x => (P x).coeff k.val))
    (hdeg : ∀ x ∈ B, (P x).natDegree ≤ d) :
    GloballySubanalyticOn {z : Space (n + 1) | Fin.init z ∈ B}
      (fun z => (P (Fin.init z)).eval (z (Fin.last n))) := by
  classical
  let D : Set (Space (n + 1)) := {z | Fin.init z ∈ B}
  have hD : GloballySubanalytic D := hB.coordinatePreimage Fin.castSucc
  let a : Fin (d + 1) → Space (n + 1) → ℝ :=
    fun k z => (P (Fin.init z)).coeff k.val
  have ha (k : Fin (d + 1)) : GloballySubanalyticOn D (a k) :=
    (hcoeff k).coordinatePreimage Fin.castSucc
  let f : Fin (d + 1 + 1) → Space (n + 1) → ℝ :=
    Fin.snoc a (fun z => z (Fin.last n))
  have hf (i : Fin (d + 1 + 1)) : GloballySubanalyticOn D (f i) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [f, Fin.snoc_last] using
        GloballySubanalyticOn.coordinate hD (Fin.last n)
    · simpa only [f, Fin.snoc_castSucc] using ha k
  let p : MvPolynomial (Fin (d + 1 + 1)) ℝ :=
    ∑ k : Fin (d + 1), MvPolynomial.X k.castSucc *
      (MvPolynomial.X (Fin.last (d + 1))) ^ k.val
  have hp : GloballySubanalyticOn D
      (fun z => MvPolynomial.eval (fun i => f i z) p) :=
    GloballySubanalyticOn.polynomialCombination hD f hf p
  apply hp.congr
  intro z hz
  have hdegree : (P (Fin.init z)).natDegree < d + 1 :=
    Nat.lt_succ_of_le (hdeg _ hz)
  simp only [p, map_sum, map_mul, map_pow, MvPolynomial.eval_X,
    f, Fin.snoc_castSucc, Fin.snoc_last, a]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (P (Fin.init z)).coeff k * z (Fin.last n) ^ k) (d + 1)]
  exact (Polynomial.eval_eq_sum_range' hdegree (z (Fin.last n))).symm

/-- The roots of a bounded-degree definable polynomial family in a definable scalar window
form a definable relation. -/
theorem globallySubanalytic_polynomialFamily_rootRelation {n d : ℕ}
    {B : Set (Space n)} {P : Space n → Polynomial ℝ} {K : Set ℝ}
    (hB : GloballySubanalytic B)
    (hcoeff : ∀ k : Fin (d + 1),
      GloballySubanalyticOn B (fun x => (P x).coeff k.val))
    (hdeg : ∀ x ∈ B, (P x).natDegree ≤ d)
    (hK : GloballySubanalytic {u : Space 1 | u 0 ∈ K}) :
    GloballySubanalytic {z : Space (n + 1) |
      Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧
        (P (Fin.init z)).eval (z (Fin.last n)) = 0} := by
  have hzero := (globallySubanalyticOn_polynomialFamily_eval hB hcoeff hdeg).eq_const 0
  have hwindow : GloballySubanalytic {z : Space (n + 1) | z (Fin.last n) ∈ K} :=
    hK.coordinatePreimage (fun _ : Fin 1 => Fin.last n)
  convert hzero.inter hwindow using 1
  ext z
  change (Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧ _) ↔
    (Fin.init z ∈ B ∧ (P (Fin.init z)).eval (z (Fin.last n)) = 0) ∧
      z (Fin.last n) ∈ K
  constructor
  · rintro ⟨hz, hK, hroot⟩
    exact ⟨⟨hz, hroot⟩, hK⟩
  · rintro ⟨⟨hz, hroot⟩, hK⟩
    exact ⟨hz, hK, hroot⟩

end Hilbert16.Preparation
