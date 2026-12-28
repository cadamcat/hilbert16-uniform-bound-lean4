import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. Unfold `PathEstimates.BandCompatible`: both sides use the same determination `D₀`,
so it remains `0 ≤ t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4`; `0 ≤ t` is given and
`P.rate ⟨j.val + 1, h⟩ u < P.rate j u` is `H.rate_order j ⟨j.val + 1, h⟩ u (by simp [Fin.lt_def]) hu`
(with `start < u`); conclude by `positivity`/`nlinarith`. -/
/-- Band determinations that do not depend on the band are compatible from the
start of the estimates. -/
theorem bandCompatible_of_const {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D₀ : BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P (fun _ _ => D₀) N width start) : H.BandCompatible start := by
  intro sign j h u hu t ht0 ht
  have hj : j < ⟨j.val + 1, h⟩ := by simp [Fin.lt_def]
  have hgap : 0 ≤ P.rate j u - P.rate ⟨j.val + 1, h⟩ u :=
    (sub_pos.mpr (H.rate_order j ⟨j.val + 1, h⟩ u hj hu)).le
  change lateralSign sign * (D₀.logarithm ⟨j.val + 1, h⟩
      (atHeight sign u t)).im ≤
    lateralSign sign * (D₀.logarithm ⟨j.val + 1, h⟩
      (atHeight sign u t)).im +
        t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4
  have hnonneg : 0 ≤ t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4 := by
    positivity
  linarith

end Hilbert16.OneRateLayers.PathSupply
