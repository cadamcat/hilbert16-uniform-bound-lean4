import Hilbert16.Blueprint.FlagCalculus.Backgrounds
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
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

/-- The compatibility input has a literal holomorphic path witness with
nonempty angular range, at every requested finite estimate order. -/
theorem single_band_compatibility_nonvacuity (N : ℕ) :
    ∃ q : ℕ, ∃ H : PathEstimates (singleFreePath q)
      (fun _ _ => singleBandDetermination q) N 4 ((q : ℝ) + 2),
      H.BandCompatible ((q : ℝ) + 2) ∧
        (angularRange (singleFreePath q) 0 4 ((q : ℝ) + 2)).Nonempty := by
  obtain ⟨q, H, _, hroom⟩ := singlePathEstimates_nonvacuity N
  exact ⟨q, H, H.bandCompatible_of_agreement (fun _ _ _ => rfl), hroom⟩

#print axioms PathEstimates.bandCompatible_of_agreement
#print axioms single_band_compatibility_nonvacuity

end Hilbert16.Blueprint
