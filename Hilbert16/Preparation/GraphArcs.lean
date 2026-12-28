import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Preparation.Cells
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
/-!
# Regular analytic graph arcs

The graph of a definable analytic function over an open scalar analytic
cell has a definable regular analytic parametrization by its first coordinate.
-/

namespace Hilbert16.Preparation

open Set

/-- An analytic graph over an open scalar analytic cell is a regular analytic arc. -/
theorem IsAnalyticCell.isRegularAnalyticArc_graph
    {B : Set (Space 1)} (hB : IsAnalyticCell B) (hBo : IsOpen B)
    (f : Space 1 → ℝ) (hf : GloballySubanalyticOn B f)
    (ha : AnalyticOn ℝ f B) :
    IsRegularAnalyticArc {t : ℝ | (fun _ : Fin 1 => t) ∈ B}
      (fun t : ℝ => (Fin.snoc (fun _ : Fin 1 => t)
        (f (fun _ : Fin 1 => t)) : Space 2)) := by
  let u : ℝ → Space 1 := fun t _ => t
  let I : Set ℝ := u ⁻¹' B
  let γ : ℝ → Space 2 := fun t => Fin.snoc (u t) (f (u t))
  have hu : Continuous u := continuous_pi (fun _ => continuous_id)
  have hua (t : ℝ) : AnalyticAt ℝ u t :=
    analyticAt_pi_iff.mpr (fun _ => analyticAt_id)
  have hu_eval (x : Space 1) : u (x 0) = x := by
    ext i
    rw [Fin.eq_zero i]
  have hI : I = (fun x : Space 1 => x 0) '' B := by
    ext t
    constructor
    · intro ht
      exact ⟨u t, ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      change u (x 0) ∈ B
      rw [hu_eval]
      exact hx
  have hγ0 (t : ℝ) : γ t 0 = t := by simp [γ, u]
  have hγ1 (t : ℝ) : γ t 1 = f (u t) := by
    exact Fin.snoc_last _ _
  have hfa : AnalyticOnNhd ℝ f B := hBo.analyticOn_iff_analyticOnNhd.mp ha
  have hγa : AnalyticOnNhd ℝ γ I := by
    intro t ht
    apply analyticAt_pi_iff.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [γ, Fin.snoc_last, Function.comp_def] using
        (hfa (u t) ht).comp (hua t)
    · simp only [γ, Fin.snoc_castSucc, u]
      exact analyticAt_id
  have hgraph : GloballySubanalytic {z : Space 3 |
      u (z 0) ∈ B ∧ z 2 = f (u (z 0))} := by
    simpa only [GloballySubanalyticOn, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last,
      Function.comp_def, u] using
      (GloballySubanalytic.snocCoordinatePreimage hf
        (fun _ : Fin 1 => (0 : Fin 3)) (2 : Fin 3))
  have heq : GloballySubanalytic {z : Space 3 | z 1 = z 0} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_eq
        (MvPolynomial.X (1 : Fin 3)) (MvPolynomial.X (0 : Fin 3))
  change IsRegularAnalyticArc I γ
  refine ⟨hBo.preimage hu, ?_, ?_, hγa, ?_, ?_, ?_⟩
  · rw [hI]
    exact hB.isPreconnected.image _ (continuous_apply 0).continuousOn
  · rw [hI]
    exact hB.nonempty.image _
  · intro s _hs t _ht hst
    simpa only [hγ0] using congrFun hst 0
  · intro t ht hzero
    have hd : HasDerivAt (fun s => s) (deriv γ t 0) t := by
      simpa only [hγ0] using
        (hasDerivAt_pi.mp (hγa t ht).differentiableAt.hasDerivAt 0)
    have hone := hd.unique (hasDerivAt_id t)
    rw [hzero] at hone
    exact zero_ne_one hone
  · convert hgraph.inter heq using 1
    ext z
    change (z 0 ∈ I ∧ z 1 = γ (z 0) 0 ∧ z 2 = γ (z 0) 1) ↔
      ((u (z 0) ∈ B ∧ z 2 = f (u (z 0))) ∧ z 1 = z 0)
    simp only [hγ0, hγ1, I, mem_preimage]
    tauto

end Hilbert16.Preparation
