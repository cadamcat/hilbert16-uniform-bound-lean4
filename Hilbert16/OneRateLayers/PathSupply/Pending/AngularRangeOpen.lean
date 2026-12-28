import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.PhaseRoot
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Proof sketch. `isOpen_iff_mem_nhds`: at `z` in the range, `0 ≤ |z.im| < width / Λ` forces
`Λ := P.rate j z.re > 0` (if `Λ ≤ 0` then `width / Λ ≤ 0`). `P.rate j` is continuous
(`Hilbert16.FlagContours.rate_continuous P j`), so `u ↦ width / P.rate j u` is continuous at `z.re`
(`ContinuousAt.div`, `Λ ≠ 0`); then `{w | start < w.re}` and `{w | |w.im| < width / P.rate j w.re}`
are neighbourhoods of `z` (`ContinuousAt.eventually_lt` with `Complex.continuous_re`, `continuous_im`). -/
/-- Broad angular ranges are open. -/
theorem isOpen_angularRange {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (j : Fin m)
    (width start : ℝ) (hw : 0 ≤ width) : IsOpen (angularRange P j width start) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hrate : 0 < P.rate j z.re := by
    by_contra hnot
    have hnonpos : P.rate j z.re ≤ 0 := le_of_not_gt hnot
    have hquot : width / P.rate j z.re ≤ 0 := div_nonpos_of_nonneg_of_nonpos hw hnonpos
    have hpos : 0 < width / P.rate j z.re :=
      lt_of_le_of_lt (abs_nonneg z.im) hz.2
    exact (not_le_of_gt hpos) hquot
  have hstart : ∀ᶠ w : ℂ in 𝓝 z, start < w.re :=
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hz.1
  have hratio : ContinuousAt (fun w : ℂ => width / P.rate j w.re) z := by
    exact continuousAt_const.div
      ((Hilbert16.FlagContours.rate_continuous P j).continuousAt.comp
        Complex.continuous_re.continuousAt) hrate.ne'
  have him : ContinuousAt (fun w : ℂ => |w.im|) z :=
    Complex.continuous_im.continuousAt.abs
  have hwidth : ∀ᶠ w : ℂ in 𝓝 z, |w.im| < width / P.rate j w.re :=
    him.eventually_lt hratio hz.2
  filter_upwards [hstart, hwidth] with w hw₁ hw₂
  exact ⟨hw₁, hw₂⟩

end Hilbert16.OneRateLayers.PathSupply
