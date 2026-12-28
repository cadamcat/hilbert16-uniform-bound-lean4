import Mathlib.Analysis.Calculus.Deriv.Slope
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableLimits
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Definability of the actual clock derivative of moving centers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Preparation
open scoped Topology

def clockDerivative {n : ℕ} (f : Space (n + 1) → ℝ) (x : Space (n + 1)) : ℝ :=
  deriv (fun t => f (Fin.snoc (Fin.init x) t)) (x (Fin.last n))

theorem globallySubanalytic_hasClockDeriv_graph {n : ℕ} {f : Space (n + 1) → ℝ}
    (hf : GloballySubanalyticOn univ f) :
    GloballySubanalytic {q : Space (n + 1 + 1) |
      HasDerivAt (fun t => f (Fin.snoc (Fin.init (Fin.init q)) t))
        (q (Fin.last (n + 1))) ((Fin.init q) (Fin.last n))} := by
  let ψ : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1)) ℝ :=
    Fin.snoc (fun i => MvPolynomial.X i.castSucc.castSucc)
      (MvPolynomial.X (Fin.last n).castSucc + MvPolynomial.X (Fin.last (n + 1)))
  have heval (q : Space (n + 1 + 1)) :
      (fun i => MvPolynomial.eval q (ψ i)) =
        Fin.snoc (Fin.init (Fin.init q)) ((Fin.init q) (Fin.last n) + q (Fin.last (n + 1))) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ψ, Fin.init]
  have hshift := globallySubanalyticOn_polynomial_preimage hf ψ
  simp only [heval, mem_univ, setOf_true] at hshift
  have hbase := globallySubanalyticOn_polynomial_preimage hf
    (fun i => MvPolynomial.X i.castSucc)
  simp only [MvPolynomial.eval_X, mem_univ, setOf_true] at hbase
  have htime := globallySubanalytic_polynomialGraphOn
    (globallySubanalytic_univ (n + 1 + 1)) (MvPolynomial.X (Fin.last (n + 1)))
  have hdiff := globallySubanalyticOn_signed_sub hshift hbase 1
  simp only [one_mul] at hdiff
  have hslope := globallySubanalyticOn_div hdiff htime
  simp only [MvPolynomial.eval_X] at hslope
  have h := globallySubanalytic_limit_graph hslope
  convert h using 1
  ext q
  simp only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm, Fin.snoc_init_self]

/-- Clock derivatives are definable on every base with open clock fibers,
including bases of smaller parameter dimension. -/
theorem globallySubanalyticOn_clockDerivative {n : ℕ} {B : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn B f)
    (hopen : ∀ p : Space n, IsOpen {t : ℝ | Fin.snoc p t ∈ B})
    (hdiff : ∀ x ∈ B, DifferentiableAt ℝ
      (fun t => f (Fin.snoc (Fin.init x) t)) (x (Fin.last n))) :
    GloballySubanalyticOn B (clockDerivative f) := by
  classical
  have hgraph := globallySubanalytic_hasClockDeriv_graph (globallySubanalyticOn_indicator hf)
  have hB := (globallySubanalyticOn_domain hf).polynomialPreimage
    (fun i => MvPolynomial.X i.castSucc)
  simp only [MvPolynomial.eval_X] at hB
  unfold GloballySubanalyticOn
  convert hB.inter hgraph using 1
  ext q
  simp only [mem_setOf_eq, mem_inter_iff]
  change (Fin.init q ∈ B ∧ q (Fin.last (n + 1)) = clockDerivative f (Fin.init q)) ↔
    Fin.init q ∈ B ∧ HasDerivAt
      (fun t => B.indicator f (Fin.snoc (Fin.init (Fin.init q)) t))
      (q (Fin.last (n + 1))) ((Fin.init q) (Fin.last n))
  apply and_congr_right
  intro hq
  have heq : (fun t => B.indicator f (Fin.snoc (Fin.init (Fin.init q)) t)) =ᶠ[
      𝓝 ((Fin.init q) (Fin.last n))]
      (fun t => f (Fin.snoc (Fin.init (Fin.init q)) t)) := by
    have hmem : Fin.snoc (Fin.init (Fin.init q)) ((Fin.init q) (Fin.last n)) ∈ B := by
      simpa only [Fin.snoc_init_self] using hq
    filter_upwards [(hopen (Fin.init (Fin.init q))).mem_nhds hmem] with t ht
    exact Set.indicator_of_mem ht f
  rw [heq.hasDerivAt_iff]
  constructor
  · intro hy
    rw [hy]
    exact (hdiff (Fin.init q) hq).hasDerivAt
  · intro hy
    exact hy.deriv.symm

theorem ClockBandCenter.derivative_definable {a : ℕ} (C : ClockBandCenter a) :
    GloballySubanalyticOn C.base (fun x => deriv (C.value (Fin.init x)) (x (Fin.last a))) := by
  apply globallySubanalyticOn_clockDerivative C.center_definable C.fiber_open
  intro x hx
  exact (C.value_analytic (Fin.init x) (x (Fin.last a))
    (by simpa only [mem_setOf_eq, Fin.snoc_init_self] using hx)).differentiableAt

#print axioms globallySubanalyticOn_clockDerivative
#print axioms ClockBandCenter.derivative_definable

end Hilbert16.ScalarSubdivision
