import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Exponentially small gaps along points ready at growing levels

Readiness at a large enough level puts every band logarithm above any fixed value, so the real part of every band
scale in the room of a test with a bounded buffer power is above any fixed value. An exponentially small gap
`M exp (-p Re Z_j)` is then below any `η > 0` at points ready at a large enough level, uniformly over tests.
Source: `02-flags.tex:602–630`; `04-calculus.tex:561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At a large enough level, the real part of every band scale in a room of a test with buffer power at most `N` is at
least `X`, uniformly over tests. -/
theorem exists_level_scale_ge (N : ℕ) (X : ℝ) :
    ∃ q₀ : ℝ, ∀ q, q₀ ≤ q → ∀ {R : PacketRequest m n k b} (T : PacketTest F n b R),
      T.geometry.bufferPower ≤ N → ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
        (rateGapLevelThreshold m q).Ready T.path z.re → X ≤ ((T.geometry.determination sign j).scale j z).re := by
  obtain ⟨q₀, hq₀⟩ := exists_level_ready (F := F) (H := logScaleThreshold m N X) (fun e he => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact Or.inl ⟨j, rfl⟩)
  exact ⟨q₀, fun q hq R T hbuf sign j z hz ready =>
    scale_ge_of_logScaleThreshold T hbuf X sign j hz (hq₀ q hq T.path z.re ready)⟩

/-- At a large enough level, an exponentially small gap `M exp (-p Re Z_j)` is at most `η`, uniformly over tests with
buffer power at most `N`. -/
theorem exists_level_gap_le (N : ℕ) {M p η : ℝ} (hp : 0 < p) (hη : 0 < η) :
    ∃ q₀ : ℝ, ∀ q, q₀ ≤ q → ∀ {R : PacketRequest m n k b} (T : PacketTest F n b R),
      T.geometry.bufferPower ≤ N → ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
        (rateGapLevelThreshold m q).Ready T.path z.re →
          M * Real.exp (-p * ((T.geometry.determination sign j).scale j z).re) ≤ η := by
  obtain ⟨q₀, hq₀⟩ := exists_level_scale_ge (m := m) (n := n) (k := k) (F := F) (b := b) N
    (max 0 (Real.log (max M η / η) / p))
  refine ⟨q₀, fun q hq R T hbuf sign j z hz ready => ?_⟩
  have hX := hq₀ q hq T hbuf sign j z hz ready
  set X := ((T.geometry.determination sign j).scale j z).re
  have hlog : Real.log (max M η / η) / p ≤ X := (le_max_right _ _).trans hX
  have hMη : 0 < max M η := lt_of_lt_of_le hη (le_max_right _ _)
  have h1 : Real.log (max M η / η) ≤ p * X := by
    rw [div_le_iff₀ hp] at hlog
    linarith
  have h2 : max M η / η ≤ Real.exp (p * X) := by
    rw [← Real.exp_log (div_pos hMη hη)]
    exact Real.exp_le_exp.mpr h1
  have h3 : max M η ≤ η * Real.exp (p * X) := by
    rw [div_le_iff₀ hη] at h2
    linarith
  have h4 : M * Real.exp (-p * X) ≤ max M η * Real.exp (-p * X) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have h5 : Real.exp (p * X) * Real.exp (-p * X) = 1 := by
    rw [← Real.exp_add]
    simp
  calc M * Real.exp (-p * X) ≤ max M η * Real.exp (-p * X) := h4
    _ ≤ η * Real.exp (p * X) * Real.exp (-p * X) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = η := by rw [mul_assoc, h5, mul_one]

#print axioms exists_level_scale_ge
#print axioms exists_level_gap_le

end Hilbert16.CleanRoom
