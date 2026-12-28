import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Preparation.Statements
/-!
# Definability of analytic functions on a common local cube

A finite family of real analytic functions is definable on a sufficiently
small closed cube inside any prescribed neighborhood of its analytic
base point. Affine rescaling reduces each graph to a restricted analytic
graph on the argument cube.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Finite analytic families are definable on a common closed cube inside any neighborhood. -/
theorem exists_common_globallySubanalyticOn_cube {n N : ℕ}
    (a : Space n) (f : Fin N → Space n → ℝ)
    (hf : ∀ i, AnalyticAt ℝ (f i) a)
    (V : Set (Space n)) (hV : V ∈ 𝓝 a) :
    ∃ c : ℝ, 0 < c ∧
      {x : Space n | ∀ j, |x j - a j| ≤ c} ⊆ V ∧
      GloballySubanalytic {x : Space n | ∀ j, |x j - a j| ≤ c} ∧
      ∀ i, GloballySubanalyticOn {x : Space n | ∀ j, |x j - a j| ≤ c} (f i) := by
  let F : Space n → Space N := fun x i => f i x
  have hF : AnalyticAt ℝ F a := analyticAt_pi_iff.mpr hf
  obtain ⟨R, hR, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hF.eventually_analyticAt.and hV)
  let c : ℝ := R / 2
  have hc : 0 < c := half_pos hR
  let B : Set (Space n) := {x | ∀ j, |x j - a j| ≤ c}
  let T : Space n → Space n := fun x => a + c • x
  let Q : Space n → Space n := fun x => c⁻¹ • (x - a)
  have hTQ (x : Space n) : T (Q x) = x := by
    simp [T, Q, smul_smul, hc.ne']
  have hTa (x : Space n) : AnalyticAt ℝ T x :=
    (analyticAt_const (v := a)).add
      ((analyticAt_const (v := c)).smul analyticAt_id)
  have hcubeNorm (x : Space n) (hx : x ∈ argumentCube n) : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)).mpr
    intro j
    simpa only [Real.norm_eq_abs] using hx j
  have hTcube (x : Space n) (hx : x ∈ argumentCube n) : T x ∈ Metric.ball a R := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [T]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      c * ‖x‖ ≤ c * 1 := mul_le_mul_of_nonneg_left (hcubeNorm x hx) hc.le
      _ = c := mul_one c
      _ < R := half_lt_self hR
  have hQcube (x : Space n) : Q x ∈ argumentCube n ↔ x ∈ B := by
    change (∀ j, |c⁻¹ * (x j - a j)| ≤ 1) ↔ ∀ j, |x j - a j| ≤ c
    simp only [inv_mul_eq_div, abs_div, abs_of_pos hc, div_le_one hc]
  have hBball (x : Space n) (hx : x ∈ B) : x ∈ Metric.ball a R := by
    rw [← hTQ x]
    exact hTcube (Q x) ((hQcube x).mpr hx)
  have hgraph (g : Space n → ℝ) (hg : AnalyticOnNhd ℝ g (Metric.ball a R)) :
      GloballySubanalyticOn B g := by
    have hgT : AnalyticOnNhd ℝ (fun x => g (T x)) (argumentCube n) := by
      intro x hx
      exact (hg (T x) (hTcube x hx)).comp (hTa x)
    let p : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
      Fin.snoc
        (fun i => MvPolynomial.C c⁻¹ *
          (MvPolynomial.X i.castSucc - MvPolynomial.C (a i)))
        (MvPolynomial.X (Fin.last n))
    have hp (z : Space (n + 1)) :
        (fun j => MvPolynomial.eval z (p j)) =
          Fin.snoc (Q (Fin.init z)) (z (Fin.last n)) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [p, Fin.snoc_last, MvPolynomial.eval_X]
      · simp [p, Q, Fin.init]
    change GloballySubanalytic {z : Space (n + 1) |
      Fin.init z ∈ B ∧ z (Fin.last n) = g (Fin.init z)}
    convert (GloballySubanalytic.restrictedGraph (fun x => g (T x)) hgT).polynomialPreimage p
      using 1
    ext z
    simp only [hp, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, hTQ, hQcube]
  have hBdef : GloballySubanalytic B := by
    have hzero := hgraph (fun _ => 0) (fun _ _ => analyticAt_const)
    convert GloballySubanalytic.projection hzero using 1
    ext x
    simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    simp
  refine ⟨c, hc, (fun x hx => (hball (hBball x hx)).2), hBdef, ?_⟩
  intro i
  apply hgraph (f i)
  intro x hx
  exact analyticAt_pi_iff.mp (hball hx).1 i

end Hilbert16.Preparation
