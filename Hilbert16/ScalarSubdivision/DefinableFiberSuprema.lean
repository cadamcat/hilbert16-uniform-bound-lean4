import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableLimits
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Definable least upper bounds of scalar fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def fiberUpperBounds {n : ℕ} (U : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) : Set (Space (n + 1)) :=
  {q | ∀ t : ℝ, Fin.snoc (Fin.init q) t ∈ U →
    f (Fin.snoc (Fin.init q) t) ≤ q (Fin.last n)}

theorem fiberUpperBounds_definable {n : ℕ} {U : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn U f) :
    GloballySubanalytic (fiberUpperBounds U f) := by
  let ψ : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1)) ℝ :=
    Fin.snoc (fun i => MvPolynomial.X i.castSucc.castSucc)
      (MvPolynomial.X (Fin.last (n + 1)))
  have heval (q : Space (n + 1 + 1)) : (fun i => MvPolynomial.eval q (ψ i)) =
      Fin.snoc (Fin.init (Fin.init q)) (q (Fin.last (n + 1))) := by
    funext i
    exact Fin.lastCases (by simp [ψ]) (fun j => by simp [ψ, Fin.init]) i
  have hcomp := globallySubanalyticOn_polynomial_preimage hf ψ
  simp only [heval] at hcomp
  have hbound := globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain hcomp)
    (MvPolynomial.X (Fin.last n).castSucc)
  have hbad := globallySubanalytic_lt hbound hcomp
  simp only [MvPolynomial.eval_X] at hbad
  convert hbad.projection.compl using 1
  ext q
  simp only [fiberUpperBounds, mem_setOf_eq, mem_compl_iff, Fin.init_snoc,
    Fin.snoc_last, Fin.snoc_castSucc, not_exists, not_and, not_lt]

def fiberSupremum {n : ℕ} (U : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) (p : Space n) : ℝ :=
  sSup ((fun t => f (Fin.snoc p t)) '' {t | Fin.snoc p t ∈ U})

/-- A bounded scalar fiber has a definable supremum even when its base is
lower dimensional or the supremum is not attained. -/
theorem fiberSupremum_definable {n : ℕ} {U : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn U f)
    (hbounded : ∀ p : Space n, (∃ t : ℝ, Fin.snoc p t ∈ U) →
      BddAbove ((fun t => f (Fin.snoc p t)) '' {t | Fin.snoc p t ∈ U})) :
    GloballySubanalyticOn {p : Space n | ∃ t : ℝ, Fin.snoc p t ∈ U}
      (fiberSupremum U f) := by
  have hupper := fiberUpperBounds_definable hf
  let ψ : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1)) ℝ :=
    Fin.snoc (fun i => MvPolynomial.X i.castSucc.castSucc)
      (MvPolynomial.X (Fin.last (n + 1)))
  have heval (q : Space (n + 1 + 1)) : (fun i => MvPolynomial.eval q (ψ i)) =
      Fin.snoc (Fin.init (Fin.init q)) (q (Fin.last (n + 1))) := by
    funext i
    exact Fin.lastCases (by simp [ψ]) (fun j => by simp [ψ, Fin.init]) i
  have htest := hupper.polynomialPreimage ψ
  simp only [heval] at htest
  have hle := (GloballySubanalytic.polynomial
    (MvPolynomial.X (Fin.last n).castSucc - MvPolynomial.X (Fin.last (n + 1)) :
      MvPolynomial (Fin (n + 1 + 1)) ℝ)).compl
  simp only [mem_compl_iff, map_sub, MvPolynomial.eval_X, sub_pos, not_lt] at hle
  have hleast := globallySubanalytic_forall_last (globallySubanalytic_imp htest hle)
  have hbase := (globallySubanalyticOn_domain hf).projection.polynomialPreimage
    (fun i => MvPolynomial.X i.castSucc)
  simp only [MvPolynomial.eval_X] at hbase
  unfold GloballySubanalyticOn
  convert hbase.inter (hupper.inter hleast) using 1
  ext q
  simp only [mem_setOf_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
    Fin.snoc_castSucc, mem_compl_iff, not_lt]
  apply and_congr_right
  intro hq
  let V : Set ℝ := (fun t => f (Fin.snoc (Fin.init q) t)) ''
    {t | Fin.snoc (Fin.init q) t ∈ U}
  have hne : V.Nonempty := by
    obtain ⟨t, ht⟩ := hq
    exact ⟨_, ⟨t, ht, rfl⟩⟩
  have hsup : IsLUB V (fiberSupremum U f (Fin.init q)) :=
    isLUB_csSup hne (hbounded (Fin.init q) hq)
  have hupper_iff (v : ℝ) : Fin.snoc (Fin.init q) v ∈ fiberUpperBounds U f ↔
      v ∈ upperBounds V := by
    simp only [fiberUpperBounds, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last]
    change (∀ t : ℝ, Fin.snoc (Fin.init q) t ∈ U →
      f (Fin.snoc (Fin.init q) t) ≤ v) ↔ ∀ w ∈ V, w ≤ v
    constructor
    · intro h w hw
      obtain ⟨t, ht, rfl⟩ := hw
      exact h t ht
    · intro h t ht
      exact h _ ⟨t, ht, rfl⟩
  change q (Fin.last n) = fiberSupremum U f (Fin.init q) ↔
    q ∈ fiberUpperBounds U f ∧
      ∀ t : ℝ, Fin.snoc (Fin.init q) t ∈ fiberUpperBounds U f → q (Fin.last n) ≤ t
  have hq_upper : q ∈ fiberUpperBounds U f ↔ q (Fin.last n) ∈ upperBounds V := by
    simpa only [Fin.snoc_init_self] using hupper_iff (q (Fin.last n))
  simp_rw [hq_upper, hupper_iff]
  constructor
  · intro heq
    rw [heq]
    exact hsup
  · intro h
    exact (show IsLUB V (q (Fin.last n)) from h).unique hsup

#print axioms fiberUpperBounds_definable
#print axioms fiberSupremum_definable

end Hilbert16.ScalarSubdivision
