import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ChartDerivative
import Hilbert16.BoxKernels.GermChartDerivative
import Hilbert16.Challenge
/-!
# Logarithmic clock change along an endpoint germ

On a germ interval that remains in the scalar region, the chart-clock
logarithm is strictly monotone, so its values at the two ends differ.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:146–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The chart-clock logarithm changes between the ends of a germ interval. -/
theorem germ_clock_log_ne (P : ScalarIdentityPiece A) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region) :
    Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1 ≠
      Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1 := by
  let T := G.time x
  have hT : 0 < T := G.time_positive x hx
  let point : ℝ → Space (a + 2) :=
    fun s => Fin.append p (planeCoordinates (G.flow x s))
  let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
  let vel : ℝ → ℝ := fun s => P.clockVelocity (point s)
  have hcurve (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      HasDerivAt (G.flow x) ((A.field p).toFun (G.flow x s)) s := by
    have hto : (A.field p).toFun (G.flow x s) = V.toFun (G.flow x s) :=
      congrArg (fun W => W.toFun (G.flow x s)) hp
    have hsol := G.solution x hx s hs
    rwa [← hto] at hsol
  have hlog (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      HasDerivAt (fun u => Real.log (τ u)) (vel s / τ s) s := by
    simpa [point, τ, vel, T] using germ_clock_log_hasDerivAt P p G hp hx hs (hroom s hs)
  have hcont : ContinuousOn (fun u => Real.log (τ u)) (Icc (0 : ℝ) T) :=
    fun s hs => (hlog s hs).continuousAt.continuousWithinAt
  have hvelcont : ContinuousOn vel (Icc (0 : ℝ) T) := by
    simpa [vel, point] using
      (chartClockVelocity_continuousOn P p).comp'
        (fun s hs => (hcurve s hs).continuousAt.continuousWithinAt)
        (fun s hs => by simpa [point] using hroom s hs)
  have hnevel : ∀ s ∈ Icc (0 : ℝ) T, vel s ≠ 0 := fun s hs =>
    P.clock_nonzero (point s) (hroom s hs)
  obtain ⟨σ, hσ, hsign⟩ := exists_sign_on_Icc hT.le hvelcont hnevel
  have hunit : σ = 1 ∨ σ = -1 := by
    have hfac : (σ - 1) * (σ + 1) = 0 := by
      have : (σ - 1) * (σ + 1) = σ ^ 2 - 1 := by ring
      linarith [this, hσ]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hstart : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hfinish : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  rcases hunit with rfl | rfl
  · have hpos : ∀ s ∈ interior (Icc (0 : ℝ) T),
        0 < deriv (fun u => Real.log (τ u)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
      rw [(hlog s hs').deriv]
      have habs : 0 < |vel s| := abs_pos.mpr (hnevel s hs')
      have hτs : 0 < τ s := P.positive_clock (point s) (hroom s hs')
      have hvel : vel s = |vel s| := by simpa using hsign s hs'
      rw [hvel]
      exact div_pos habs hτs
    have hstrict := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) T) hcont hpos
    simpa [τ, point, T] using (hstrict hstart hfinish hT).ne.symm
  · have hneg : ∀ s ∈ interior (Icc (0 : ℝ) T),
        deriv (fun u => Real.log (τ u)) s < 0 := by
      intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
      rw [(hlog s hs').deriv]
      have habs : 0 < |vel s| := abs_pos.mpr (hnevel s hs')
      have hτs : 0 < τ s := P.positive_clock (point s) (hroom s hs')
      have hvel : vel s < 0 := by
        have hmul : -vel s = |vel s| := by simpa [neg_one_mul] using hsign s hs'
        linarith [habs]
      exact div_neg_of_neg_of_pos hvel hτs
    have hstrict := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) T) hcont hneg
    simpa [τ, point, T] using (hstrict hstart hfinish hT).ne

#print axioms germ_clock_log_ne

end Hilbert16.BoxKernels
