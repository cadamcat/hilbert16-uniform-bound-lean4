import Hilbert16.Blueprint.FlagGeometry
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `B' := { B with lower := fun u => max (B.lower u) (lo u), sideWidth := w,
upper := fun u => min (B.upper u) (B.side u + 2 * w u), … }`: continuity by `Continuous.max`/`.min`/
`.add`/`.mul`; `collar_positive`, `collar_small` unchanged; `side_positive := hwpos`; `ordered u hu`:
from `B.ordered u hu` and `hlolt u hu` (`max_lt`), `hwle u hu` (`good + collar < side - sideWidth ≤
side - w`), and `side + w < min upper (side + 2w)` (`lt_min`: `side + w ≤ side + sideWidth < upper`,
`w > 0`). The equalities are `rfl`. -/
/-- A band room with its lower boundary raised to `lo`, its side width reduced to
`w`, and its top cut at twice `w` above the side. -/
theorem BandRoom.exists_cut {sign : Bool} (B : BandRoom sign) (w lo : ℝ → ℝ)
    (hw : Continuous w) (hlo : Continuous lo) (hwpos : ∀ u, B.start < u → 0 < w u)
    (hwle : ∀ u, B.start < u → w u ≤ B.sideWidth u)
    (hlolt : ∀ u, B.start < u → lo u < B.good u - B.collarWidth u) :
    ∃ B' : BandRoom sign, B'.start = B.start ∧ B'.lower = (fun u => max (B.lower u) (lo u)) ∧
      B'.good = B.good ∧ B'.side = B.side ∧
      B'.upper = (fun u => min (B.upper u) (B.side u + 2 * w u)) ∧
      B'.collarWidth = B.collarWidth ∧ B'.sideWidth = w := by
  let B' : BandRoom sign := {
    B with
    lower := fun u => max (B.lower u) (lo u)
    upper := fun u => min (B.upper u) (B.side u + 2 * w u)
    sideWidth := w
    continuous_lower := B.continuous_lower.max hlo
    continuous_upper := B.continuous_upper.min
      (B.continuous_side.add (continuous_const.mul hw))
    side_positive := hwpos
    ordered := by
      intro u hu
      have hB := B.ordered u hu
      have hwle' := hwle u hu
      have hlolt' := hlolt u hu
      constructor
      · exact max_lt hB.1 hlolt'
      constructor
      · have hside : B.side u - B.sideWidth u ≤ B.side u - w u := by
          linarith
        exact hB.2.1.trans_le hside
      · apply lt_min
        · have hside : B.side u + w u ≤ B.side u + B.sideWidth u := by
            linarith
          exact lt_of_le_of_lt hside hB.2.2
        · have hwpos' := hwpos u hu
          linarith
  }
  exact ⟨B', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Hilbert16.OneRateLayers.PathSupply
