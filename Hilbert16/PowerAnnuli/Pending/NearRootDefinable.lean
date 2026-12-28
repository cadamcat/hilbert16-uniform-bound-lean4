import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.LevelCut
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The near-root band is definable

With a definable amplitude the ratio `kT/U` is definable on the region, so
the band `e^{-ρ₀} < kT/U < e^{ρ₀}` with positive amplitude is definable.
Source: 10-terminal.tex:9-19, 404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. On the region `swapRatio N x > 0` (`swapRatio_pos`), so
`|log r| < ρ₀ ↔ exp (-ρ₀) < r ∧ r < exp ρ₀` (`Real.log_lt_iff_lt_exp`,
`Real.lt_log_iff_exp_lt`, `abs_lt`). The middle range of
`twoLevel_definable (ratio_definable hA) (exp (-ρ₀)) (exp ρ₀) 1` (LevelCut.lean)
is the ratio band; the set `P.region ∩ {0 < amplitude}` is definable as in
`twoLevel_definable` (the `hgt` step) applied to `hA` with level `0`;
intersect (`Preparation.GloballySubanalytic.inter`) and rewrite the set with
`Set.ext`. -/
theorem nearRoot_definable {N : AnnulusData P ε} (hA : AmplitudeDefinable N) (ρ₀ : ℝ) :
    Preparation.GloballySubanalytic (P.region ∩ nearRootSet N ρ₀) := by
  have hamp : Preparation.GloballySubanalytic
      (P.region ∩ {x | 0 < N.amplitude (fun j => x (Fin.castAdd 2 j))}) := by
    simpa [twoLevelRanges] using
      (twoLevel_definable (P := P)
        (g := fun x => N.amplitude (fun j => x (Fin.castAdd 2 j))) hA (-1) 0 2)
  have hratio : Preparation.GloballySubanalytic
      (P.region ∩ {x | Real.exp (-ρ₀) < swapRatio N x ∧ swapRatio N x < Real.exp ρ₀}) := by
    simpa [twoLevelRanges] using
      (twoLevel_definable (P := P) (g := swapRatio N) (ratio_definable hA)
        (Real.exp (-ρ₀)) (Real.exp ρ₀) 1)
  have hset : P.region ∩ nearRootSet N ρ₀ =
      (P.region ∩ {x | 0 < N.amplitude (fun j => x (Fin.castAdd 2 j))}) ∩
        (P.region ∩
          {x | Real.exp (-ρ₀) < swapRatio N x ∧ swapRatio N x < Real.exp ρ₀}) := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, nearRootSet]
    constructor
    · rintro ⟨hx, ha, hlog⟩
      have hr := swapRatio_pos N x hx
      rw [abs_lt] at hlog
      have hlo : Real.exp (-ρ₀) < swapRatio N x :=
        (Real.lt_log_iff_exp_lt hr).mp hlog.1
      have hhi : swapRatio N x < Real.exp ρ₀ :=
        (Real.log_lt_iff_lt_exp hr).mp hlog.2
      exact ⟨⟨hx, ha⟩, ⟨hx, hlo, hhi⟩⟩
    · rintro ⟨⟨hx, ha⟩, ⟨_, hlo, hhi⟩⟩
      have hr := swapRatio_pos N x hx
      have hlog : |Real.log (swapRatio N x)| < ρ₀ := by
        rw [abs_lt]
        exact ⟨(Real.lt_log_iff_exp_lt hr).mpr hlo,
          (Real.log_lt_iff_lt_exp hr).mpr hhi⟩
      exact ⟨hx, ha, hlog⟩
  rw [hset]
  exact hamp.inter hratio

end Hilbert16.PowerAnnuli
