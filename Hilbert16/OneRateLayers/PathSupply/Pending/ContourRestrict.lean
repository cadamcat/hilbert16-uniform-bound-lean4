import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Mathlib.Data.NNReal.Basic
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `obtain ⟨Q, hQs, hQd, -, hQw, hQp, hQe, hQc, -, hQj, -, -, hQr, hQdom, -, -⟩ :=
angular_start_restriction_proof m k F P W.geometry s hs`. Take `W' := { geometry := Q, … }`:
`determination` from `hQd` and `W.determination`; `starts`: `start ≤ (W.geometry.room sign j).start =
W.geometry.commonStart ≤ s = (Q.room sign j).start` (`W.starts`, `common_start`, `(hQr sign j).1`);
`broad_range`: `hQdom` then `W.broad_range` on the left factor; `epsilon_bound`/`epsilon_eq` by `hQe`;
`side_weight` by `hQw`; `side_power` by `hQp`; `order` by `hQj`; `good_lower`/`good_later`: for
`s < u` the old room start is `< u` too, rewrite `good` (`hQr`), `epsilon`, `constant` (`hQc`) and
`determination`; `derivative_absorption`: the old eventual statement, with `hQdom` (domain shrinks).
The four conclusions are `hQs`, `hQe`, `(hQr sign j).2.2.1`, `(hQr sign j).1`. -/
/-- A contour construction restricted to a later common start keeps its
margins and good contours. -/
theorem ContourConstruction.exists_restrict {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} {H : PathEstimates P D N width start}
    {A K : ℝ} {epsilonCeiling : Fin m → ℝ} (W : ContourConstruction H A K epsilonCeiling)
    (s : ℝ) (hs : W.geometry.commonStart ≤ s) :
    ∃ W' : ContourConstruction H A K epsilonCeiling, W'.geometry.commonStart = s ∧
      W'.geometry.epsilon = W.geometry.epsilon ∧
      ∀ sign j, (W'.geometry.room sign j).good = (W.geometry.room sign j).good ∧
        (W'.geometry.room sign j).start = s := by
  obtain ⟨Q, hQs, hQd, _, hQw, hQp, hQe, hQc, _, hQj, _, _, hQr, hQdom, _, _⟩ :=
    angular_start_restriction_proof m k F P W.geometry s hs
  let W' : ContourConstruction H A K epsilonCeiling := {
    geometry := Q
    determination := by
      intro sign j
      rw [hQd]
      exact W.determination sign j
    starts := by
      intro sign j
      rw [(hQr sign j).1]
      calc
        start ≤ (W.geometry.room sign j).start := W.starts sign j
        _ = W.geometry.commonStart := W.geometry.common_start sign j
        _ ≤ s := hs
    broad_range := by
      intro sign j z hz
      apply W.broad_range sign j
      rw [hQdom sign j] at hz
      exact hz.1
    epsilon_bound := by
      intro j
      rw [hQe]
      exact W.epsilon_bound j
    epsilon_eq := by
      intro j hj
      rw [hQe]
      exact W.epsilon_eq j hj
    side_weight := by
      rw [hQw]
      exact W.side_weight
    side_power := by
      rw [hQp]
      exact W.side_power
    order := by
      rw [hQj]
      exact W.order
    good_lower := by
      intro sign j u hu
      rw [(hQr sign j).1] at hu
      have hold : (W.geometry.room sign j).start < u := by
        calc
          (W.geometry.room sign j).start = W.geometry.commonStart :=
            W.geometry.common_start sign j
          _ ≤ s := hs
          _ < u := hu
      simpa only [hQe, hQc, hQd, (hQr sign j).2.2.1] using
        W.good_lower sign j u hold
    good_later := by
      intro sign j i u hji hu
      rw [(hQr sign j).1] at hu
      have hold : (W.geometry.room sign j).start < u := by
        calc
          (W.geometry.room sign j).start = W.geometry.commonStart :=
            W.geometry.common_start sign j
          _ ≤ s := hs
          _ < u := hu
      simpa only [hQe, hQc, hQd, (hQr sign j).2.2.1] using
        W.good_later sign j i u hji hold
    derivative_absorption := by
      intro loss decay hdecay sign j i hji
      filter_upwards [W.derivative_absorption loss decay hdecay sign j i hji] with u hu
      intro z hz hzu
      rw [hQdom sign j] at hz
      exact hu z hz.1 hzu
  }
  refine ⟨W', hQs, hQe, ?_⟩
  intro sign j
  exact ⟨(hQr sign j).2.2.1, (hQr sign j).1⟩

end Hilbert16.OneRateLayers.PathSupply
