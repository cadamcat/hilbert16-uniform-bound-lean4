import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `rcases he` into the four kinds and `subst`. Logarithm: `H.diverges j`.
Speed: `H.rate_diverges j`. Logarithm gap: `(H.gap_diverges i j hij).congr` with
`simp only [RateExpression.eval]; ring`. Rate gap: as in the last case of
`exists_pathThreshold` (Pending/PathThreshold.lean): `tendsto_atTop_mono'` with
`(H.gap_diverges i j hij).atTop_div_const two_pos` and `(H.gaps i j u hij hu).1` for
`start < u`. -/
/-- Seed comparisons diverge on every path with path estimates. -/
theorem standardKind_diverges {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) {e : RateExpression m} (he : StandardKind e) :
    Tendsto (e.eval P) atTop atTop := by
  rcases he with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact H.diverges j
  · exact H.rate_diverges j
  · refine Tendsto.congr (fun u => ?_) (H.gap_diverges i j hij)
    simp only [RateExpression.eval]
    ring
  · refine tendsto_atTop_mono' atTop ?_ ((H.gap_diverges i j hij).atTop_div_const two_pos)
    filter_upwards [eventually_gt_atTop start] with u hu
    simp only [RateExpression.eval]
    linarith [(H.gaps i j u hij hu).1]

end Hilbert16.OneRateLayers.PathSupply
