import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
/-! # Exponentially small gaps along points ready at growing levels

Readiness at a large enough level puts every band logarithm above any fixed value, so the real part of every band
scale in the room of a test with a bounded buffer power is above any fixed value. An exponentially small gap
`M exp (-p Re Z_j)` is then below any `η > 0` at points ready at a large enough level, uniformly over tests.
Source: `02-flags.tex:602–630`; `04-calculus.tex:561–575`. -/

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

end Hilbert16.CleanRoom
