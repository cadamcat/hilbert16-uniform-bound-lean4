import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.Pending.IteratedDerivSndAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092,1130–1135`.

Put E=Complex x ComplexSpace and reorder the original arguments to G((h,eta),v)=F(h,v,eta) on W=(ball0(rho) x U) x ball0(R). The reordering is continuous complex linear. Apply the already proved analyticOnNhd_iteratedDeriv_snd to G. Since R>0, its parameter slice at v=0 is exactly ball0(rho) x U. Divide by the constant factorial and unfold stateJointTaylorCoefficient. No Cauchy estimate or uniform bound is required for this analytic parameter assertion.
Constants: joint(h,eta) analyticity on the FULL coefficient parameter box; no hidden shrink in h or eta. -/
theorem stateJointTaylorCoefficient_analytic (S : MixedSpec)
    (rho R : ℝ) (U : Set (ComplexSpace S.ordinaryDimension)) (hU : IsOpen U) (hR : 0 < R)
    (F : StateHomologicalPoint S → ℂ) (hF : AnalyticOnNhd ℂ F (stateHomologicalRoom S rho R U)) :
    ∀ m : ℕ, AnalyticOnNhd ℂ (stateJointTaylorCoefficient S F m)
      (Metric.ball (0 : ℂ) rho ×ˢ U) := by
  intro m
  let P : Set (ℂ × ComplexSpace S.ordinaryDimension) :=
    Metric.ball (0 : ℂ) rho ×ˢ U
  let Ω : Set ℂ := Metric.ball (0 : ℂ) R
  let W : Set ((ℂ × ComplexSpace S.ordinaryDimension) × ℂ) := P ×ˢ Ω
  let e : ((ℂ × ComplexSpace S.ordinaryDimension) × ℂ) ≃L[ℂ] StateHomologicalPoint S :=
    (ContinuousLinearEquiv.prodAssoc ℂ ℂ (ComplexSpace S.ordinaryDimension) ℂ).trans
      ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr
        (ContinuousLinearEquiv.prodComm ℂ (ComplexSpace S.ordinaryDimension) ℂ))
  have ereorder (h : ℂ) (eta : ComplexSpace S.ordinaryDimension) (v : ℂ) :
      e ((h, eta), v) = (h, v, eta) := by
    simp [e]
  have hpre : e ⁻¹' stateHomologicalRoom S rho R U = W := by
    ext y
    rcases y with ⟨p, v⟩
    rcases p with ⟨h, eta⟩
    simp only [Set.mem_preimage, Set.mem_prod, stateHomologicalRoom, W, P, Ω]
    rw [ereorder]
    simp [and_left_comm, and_comm]
  have hW : IsOpen W := by
    dsimp [W, P]
    exact (Metric.isOpen_ball.prod hU).prod Metric.isOpen_ball
  have hG : AnalyticOnNhd ℂ (fun z : (ℂ × ComplexSpace S.ordinaryDimension) × ℂ =>
      F (e z)) W := by
    rw [← hpre]
    change AnalyticOnNhd ℂ (F ∘ e) (e ⁻¹' stateHomologicalRoom S rho R U)
    exact hF.compContinuousLinearMap (u := e.toContinuousLinearMap)
  have hTaylor := analyticOnNhd_iteratedDeriv_snd hW hG m
  have hTaylorP : AnalyticOnNhd ℂ
      (fun y : ℂ × ComplexSpace S.ordinaryDimension =>
        iteratedDeriv m (fun v => F (y.1, v, y.2)) 0) P := by
    have hsubset : P ⊆ {y | (y, (0 : ℂ)) ∈ W} := by
      intro y hy
      exact ⟨hy, Metric.mem_ball_self hR⟩
    simpa [Function.comp_apply, ereorder] using hTaylor.mono hsubset
  have hcoeff := hTaylorP.div_const (c := (m.factorial : ℂ))
  have hinst : (NormedAlgebra.toNormedSpace ℂ : NormedSpace ℂ ℂ) =
      RCLike.innerProductSpace.toNormedSpace := by
    ext a b
    rfl
  rw [hinst] at hcoeff
  convert hcoeff using 1
  rfl

end Hilbert16.MixedLayers
