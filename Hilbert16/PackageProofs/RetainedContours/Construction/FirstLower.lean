import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-!
The first working room reaches below the real ray only to a quarter of its own
good height, which is below the good height of the other side.
Source: 03-separation.tex:276–277; 02-flags.tex:581–634.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

-- Proof sketch. For S < u, `frz_of_le` turns both sides into T.lowerF σ j u and T.good (!σ) j u. With
-- j.val = 0, `lowerF` is -(T.good σ j u / 4) (unfold lowerF). `good_bounds` gives
-- T.good σ j u < 2 / Λ_j(u) and 1 / Λ_j(u) ≤ T.good (!σ) j u, so T.good σ j u / 4 < 1 / (2 Λ_j u) ≤
-- T.good (!σ) j u (rates positive, `rate_pos'`).
theorem frz_first_lower (T : Setup H) (j : Fin m) (hj : j.val = 0) (σ : Bool) {S : ℝ}
    (hS : T.S0 < S) {u : ℝ} (hu : S < u) :
    -(frz (T.lowerF σ j) S u) ≤ frz (T.good (!σ) j) S u := by
  rw [frz_of_le hu.le, frz_of_le hu.le]
  have hu0 : T.S0 < u := hS.trans hu
  have hσ := (T.good_bounds σ j hu0).2
  have hother := (T.good_bounds (!σ) j hu0).1
  have hscaled : 2 / P.rate j u ≤ 2 * T.good (!σ) j u := by
    calc
      2 / P.rate j u = 2 * (1 / P.rate j u) := by ring
      _ ≤ 2 * T.good (!σ) j u := mul_le_mul_of_nonneg_left hother (by norm_num)
  have hmain : T.good σ j u < 2 * T.good (!σ) j u := hσ.trans_le hscaled
  rw [lowerF, dif_pos hj]
  simp only [neg_neg]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  have hgood : 0 < T.good (!σ) j u := by
    have hrate := (T.reg hu0).rate_pos' j
    exact lt_of_lt_of_le (by positivity) hother
  nlinarith

end Setup

end Hilbert16.PackageProofs.RetainedContours
