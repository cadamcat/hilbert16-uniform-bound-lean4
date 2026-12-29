import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
/-! # Compatible band determinations on actual angular ranges -/

namespace Hilbert16.Blueprint

/-- Agreement of adjacent determinations gives the phase compatibility
with the actual positive adjacent rate gap. -/
theorem PathEstimates.bandCompatible_of_agreement
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start)
    (hD : ∀ sign j (h : j.val + 1 < m), D sign ⟨j.val + 1, h⟩ = D sign j) :
    H.BandCompatible start := by
  intro sign j h u hu t ht _
  rw [hD sign j h]
  have hrate := H.rate_order j ⟨j.val + 1, h⟩ u (by exact j.lt_succ) hu
  have hgap : 0 ≤ t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4 := by
    positivity
  exact le_add_of_nonneg_right hgap

end Hilbert16.Blueprint
