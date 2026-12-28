import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ClockReparam
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# Actual subarcs of logarithmic annuli in logarithmic clock time

Along an actual subarc the logarithmic chart clock `θ = log τ` is strictly
monotone on a slightly larger open time interval inside the piece, and the
logarithmic state `v = log u`, as a function of `θ`, solves
`v' = A₀ F(X(θ, v))` with `X_j = χ_j exp(a_j θ + β_j v)`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A compact time interval inside an open set has a uniform open margin. -/
theorem exists_Ioo_superset_of_Icc {U : Set ℝ} (hU : IsOpen U) {s₀ s₁ : ℝ}
    (hsub : Icc s₀ s₁ ⊆ U) (h01 : s₀ ≤ s₁) :
    ∃ δ > 0, Ioo (s₀ - δ) (s₁ + δ) ⊆ U := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.isOpen_iff.mp hU s₀ (hsub (left_mem_Icc.mpr h01))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.isOpen_iff.mp hU s₁ (hsub (right_mem_Icc.mpr h01))
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hy => ?_⟩
  by_cases hy0 : y < s₀
  · apply h₀
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, min_le_left δ₀ δ₁]
  by_cases hy1 : s₁ < y
  · apply h₁
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.2, min_le_right δ₀ δ₁]
  exact hsub ⟨not_lt.mp hy0, not_lt.mp hy1⟩

/-- Logarithmic clock and state along a curve. -/
def logClockAlong (P : ScalarIdentityPiece A) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (s : ℝ) : ℝ := Real.log (chartAlong P V curve s).1

def logStateAlong (P : ScalarIdentityPiece A) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (s : ℝ) : ℝ := Real.log (chartAlong P V curve s).2

/-- The logarithmic state of an actual subarc as a function of the
logarithmic clock. -/
theorem subarc_log_clock (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusForm P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (start finish : ℝ) (h : ScalarSubarc P V curve start finish) :
    ∃ W : ℝ → ℝ,
      (StrictMonoOn (logClockAlong P V curve) (Icc start finish) ∨
        StrictAntiOn (logClockAlong P V curve) (Icc start finish)) ∧
      ContinuousOn (logClockAlong P V curve) (Icc start finish) ∧
      (∀ s ∈ Icc start finish, W (logClockAlong P V curve s) = logStateAlong P V curve s) ∧
      ∀ s ∈ Icc start finish, HasDerivAt W
        (N.amplitude (A.parameter V) * N.factor.field.realValue (Fin.append (Fin.append
          (N.factor.ordinary (A.parameter V))
          (logTrajProfiles N.profiles.clockPower N.profiles.statePower
            (fun j => N.profiles.coefficient j (A.parameter V))
            (logClockAlong P V curve s) (W (logClockAlong P V curve s))))
          (fun _ : Fin 1 => (0 : ℝ)))) (logClockAlong P V curve s) := by
  set p := A.parameter V with hp
  set U : Set ℝ := {s | Fin.append p (planeCoordinates (curve s)) ∈ P.region} with hU
  have hcurve : Continuous curve :=
    continuous_iff_continuousAt.mpr fun t => (h.solution t).continuousAt
  have hUopen : IsOpen U := by
    have h1 := P.region_fiber_open p
    exact h1.preimage hcurve
  have hsub : Icc start finish ⊆ U := fun s hs => h.admissible s hs
  obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_superset_of_Icc hUopen hsub h.ordered.le
  set θ := logClockAlong P V curve with hθ
  set v := logStateAlong P V curve with hv
  set θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append p (planeCoordinates (curve s))) / (chartAlong P V curve s).1
    with hθ'
  set G : ℝ → ℝ := fun s => N.amplitude p * N.factor.value p
    (N.profiles.value p (chartAlong P V curve s).1 (chartAlong P V curve s).2) 0 with hG
  have hdyn : ∀ s ∈ Ioo (start - δ) (finish + δ),
      HasDerivAt θ (θ' s) s ∧ θ' s ≠ 0 ∧ HasDerivAt v (G s * θ' s) s := fun s hs =>
    annulus_log_dynamics P N hm hc V h.degree curve s (h.solution s) (hIoo hs)
  have hαβ : start - δ < finish + δ := by linarith [h.ordered]
  obtain ⟨ψ, hmono, hleft, hder⟩ := clock_reparam hαβ (fun s hs => (hdyn s hs).1)
    (fun s hs => (hdyn s hs).2.1) (fun s hs => (hdyn s hs).2.2)
  have hIcc : Icc start finish ⊆ Ioo (start - δ) (finish + δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun ϑ => v (ψ ϑ), hmono.imp (fun hm => hm.mono hIcc) (fun hm => hm.mono hIcc),
    fun s hs => ((hdyn s (hIcc hs)).1).continuousAt.continuousWithinAt,
    fun s hs => by simp only [hleft s (hIcc hs)], fun s hs => ?_⟩
  have hd := hder s (hIcc hs)
  have hτ : 0 < (chartAlong P V curve s).1 := P.positive_clock _ (hsub hs)
  have hu : 0 < (chartAlong P V curve s).2 := N.positive_state _ (hsub hs)
  have hX : logTrajProfiles N.profiles.clockPower N.profiles.statePower
      (fun j => N.profiles.coefficient j p) (θ s) (v (ψ (θ s))) =
      N.profiles.value p (chartAlong P V curve s).1 (chartAlong P V curve s).2 := by
    funext j
    rw [hleft s (hIcc hs)]
    simp only [logTrajProfiles]
    rw [profiles_value_eq_exp N.profiles p _ _ hτ hu j]
    rfl
  convert hd using 1
  rw [hX]
  rfl

#print axioms subarc_log_clock

end Hilbert16.TerminalAnnuli
