import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AffinePolynomials
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
/-! # Analytic dependence of independent connector coefficient ties -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coefficientPolynomial_analytic {d : ℕ}
    (c : Fin (d + 1) → Fin (d + 1) → E → ℝ) (x y : E → ℝ) (b : E)
    (hc : ∀ i j, AnalyticAt ℝ (c i j) b) (hx : AnalyticAt ℝ x b)
    (hy : AnalyticAt ℝ y b) :
    AnalyticAt ℝ (fun e => coefficientPolynomial d (fun i j => c i j e) (x e) (y e)) b := by
  unfold coefficientPolynomial
  apply Finset.analyticAt_fun_sum
  intro i hi
  apply Finset.analyticAt_fun_sum
  intro j hj
  exact ((hc i j).mul (hx.pow (i : ℕ))).mul (hy.pow (j : ℕ))

theorem affineCoefficient_analytic {d : ℕ}
    (c : Fin (d + 1) → Fin (d + 1) → E → ℝ) (x y h k : E → ℝ) (b : E)
    (hc : ∀ i j, AnalyticAt ℝ (c i j) b) (hx : AnalyticAt ℝ x b)
    (hy : AnalyticAt ℝ y b) (hh : AnalyticAt ℝ h b) (hk : AnalyticAt ℝ k b)
    (i j : Fin (d + 1)) :
    AnalyticAt ℝ (fun e => affineCoefficient d (fun m n => c m n e)
      (x e) (y e) (h e) (k e) i j) b := by
  unfold affineCoefficient affinePowerCoefficient
  apply Finset.analyticAt_fun_sum
  intro m hm
  apply Finset.analyticAt_fun_sum
  intro n hn
  exact ((hc m n).mul ((analyticAt_const.mul (hx.pow ((m : ℕ) - i))).mul (hh.pow i))).mul
    ((analyticAt_const.mul (hy.pow ((n : ℕ) - j))).mul (hk.pow j))

/-- All coefficient ties are analytic before tying them to a solution. The
only divisor is the actual nonzero physical clock velocity at the input. -/
theorem normalizedConnector_analytic {d : ℕ}
    (clock state : Fin (d + 1) → Fin (d + 1) → E → ℝ)
    (x y sign radius : E → ℝ) (b : E)
    (hclock : ∀ i j, AnalyticAt ℝ (clock i j) b)
    (hstate : ∀ i j, AnalyticAt ℝ (state i j) b)
    (hx : AnalyticAt ℝ x b) (hy : AnalyticAt ℝ y b)
    (hsign : AnalyticAt ℝ sign b) (hradius : AnalyticAt ℝ radius b)
    (hv : coefficientPolynomial d (fun i j => clock i j b) (x b) (y b) ≠ 0) :
    AnalyticAt ℝ (fun e => normalizedConnectorCoefficients d
      (fun i j => clock i j e) (fun i j => state i j e)
      (x e) (y e) (sign e) (radius e)) b := by
  classical
  have hv_an := coefficientPolynomial_analytic clock x y b hclock hx hy
  have hdelta : AnalyticAt ℝ (fun e => sign e * radius e ^ 2) b :=
    hsign.mul (hradius.pow 2)
  apply AnalyticAt.pi
  intro q
  dsimp [normalizedConnectorCoefficients]
  by_cases hside : ((Fintype.equivFin (ConnectorIndex d)).symm q).1 = 0
  · simp only [if_pos hside]
    exact ((hv_an.inv hv).mul
      (affineCoefficient_analytic clock x y _ radius b hclock hx hy hdelta hradius _ _)).sub
        analyticAt_const
  · simp only [if_neg hside]
    exact (((hsign.mul hradius).div hv_an hv).mul
      (affineCoefficient_analytic state x y _ radius b hstate hx hy hdelta hradius _ _))

#print axioms normalizedConnector_analytic

end Hilbert16.TerminalModels
