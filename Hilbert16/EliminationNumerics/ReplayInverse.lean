import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.InverseDerivatives
import Hilbert16.EliminationNumerics.LocalInverse
import Hilbert16.EliminationNumerics.ReplayMap
/-!
# The inverse of the graph map

On a sup-norm ball about `(x₀, R x₀)` inside the tube, the graph map is
inverted on an explicit image ball. The inverse is analytic and its
derivatives satisfy the bounds of the inverse derivative estimate.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric ContinuousLinearMap
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n p K : ℕ}

/-- The inverse of the graph map on an image ball. -/
structure GraphInverse (I : ReplayInput n p K) (CΨ ρ : ℝ) where
  h : Space (n + p) → Space (n + p)
  smooth : ContDiffOn ℝ K h (ball (I.G I.z₀) (ρ / (4 * I.lG)))
  maps : ∀ y ∈ ball (I.G I.z₀) (ρ / (4 * I.lG)), h y ∈ ball I.z₀ ρ
  right : ∀ y ∈ ball (I.G I.z₀) (ρ / (4 * I.lG)), I.G (h y) = y
  left : ∀ z ∈ ball I.z₀ ρ, I.G z ∈ ball (I.G I.z₀) (ρ / (4 * I.lG)) → h (I.G z) = z
  inj : InjOn I.G (ball I.z₀ ρ)
  analytic : ∀ y ∈ ball (I.G I.z₀) (ρ / (4 * I.lG)), AnalyticAt ℝ h y
  deriv_bound : ∀ j, 1 ≤ j → j ≤ K → ∀ y ∈ ball (I.G I.z₀) (ρ / (4 * I.lG)),
    ‖iteratedFDeriv ℝ j h y‖ ≤ (inverseKappa CΨ j * (I.lG * I.ΛG) ^ j) ^ j

theorem exists_graphInverse (I : ReplayInput n p K) {CΨ : ℝ} (hCΨ : 1 ≤ CΨ)
    (hΨ : ∀ i, i ≤ K → ∀ M ∈ closedBall (1 : Space (n + p) →L[ℝ] Space (n + p)) (1 / 2),
      ‖iteratedFDerivWithin ℝ i inverse (ball (1 : Space (n + p) →L[ℝ] Space (n + p)) 1) M‖ ≤ CΨ)
    (hK : 2 ≤ K) {ρ : ℝ} (hρ : 0 < ρ) (hρx : ρ ≤ I.Sx) (hρu : ρ * (1 + I.ΛR) ≤ I.Su)
    (hε : I.lJ * I.ε ≤ 1 / 2) (hsmall : ρ * I.lG * I.ΛG ≤ 1 / 2) :
    Nonempty (GraphInverse I CΨ ρ) := by
  have hsub := I.ball_sub_tube (by omega) hρx hρu
  obtain ⟨L, hL, hLs⟩ := I.exists_linearization (by omega) hε
  have hsmooth : ContDiffOn ℝ K I.G (ball I.z₀ ρ) :=
    (I.G_contDiffOn K).mono fun z hz => I.tubeΨ (hsub hz)
  have hfb : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ ball I.z₀ ρ, ‖iteratedFDeriv ℝ j I.G x‖ ≤ I.ΛG :=
    fun j h1 h2 x hx => I.G_bound h1 h2 (hsub hx)
  obtain ⟨g, hgs, hgmaps, hright, hleft, hinj, -, hdg, han⟩ :=
    local_inverse_of_bounds hK hρ I.one_le_lG hLs le_rfl hsmooth hL hfb hsmall
  have hnear := (near_identity_of_bounds hK (by linarith [I.one_le_lG]) hLs hsmooth hL hfb
    hsmall).2
  have hder := inverse_iteratedFDeriv_bound (by omega : 1 ≤ K) hCΨ hΨ isOpen_ball isOpen_ball
    hsmooth hgs (fun y hy => hgmaps y hy) L I.one_le_lG I.one_le_ΛG hLs hfb hnear hdg
  exact ⟨{
    h := g
    smooth := hgs
    maps := hgmaps
    right := hright
    left := hleft
    inj := hinj
    analytic := fun y hy => han y hy (I.G_analyticAt (I.tubeΨ (hsub (hgmaps y hy))))
    deriv_bound := fun j h1 h2 y hy => hder j h2 j h1 le_rfl y hy }⟩

end Hilbert16.EliminationNumerics
