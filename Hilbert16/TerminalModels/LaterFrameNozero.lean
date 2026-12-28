import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.BoxDataChoice
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockFloorFrames
import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.MixedSignFrames
/-! # Later frames for nozero terminal boxes

A nozero box keeps its lower bound. Its parameter-only data are first chosen
globally subanalytic, from the definable actual scalar. Then the finite
exponent list and the larger analytic room are fixed. For a later tolerance,
the clock range of each parameter fiber is cut into finitely many relative
contact bins, measured from the fiber's own clock extremes, and into chart
neighborhoods of the baseline tuples; the state range is cut into short
slabs. On a contact bin the old profiles become bounded ordinary constants
times powers of one relative clock, of exponent one.
Source: 09-subdivision.tex:50–67,115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A nozero terminal box has one frame before every later tolerance.
Source: 09-subdivision.tex:115–145 (contact bins, baseline constants chosen
before the narrowing), 365–401 (nozero alternative of the terminal box). -/
theorem nozero_box_later_frame {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (N : TerminalBoxForm P ε) (hatlas : P.HasLiteralChartAtlas) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    HasLaterFrame P ε := by
  obtain ⟨N', c', hc', hbound', hO, hC⟩ := exists_definable_nozero_box N hc hbound
  by_cases h0 : N'.profiles.count = 0
  · obtain ⟨G, hG⟩ := exists_profile_free_nozero_bin_frame N' h0 c' hc' hbound'
    refine ⟨G, fun η hη hηε => ?_⟩
    obtain ⟨D, hD⟩ := hG η hη hηε
    refine ⟨D, fun k => ?_⟩
    obtain ⟨hatlas_k, _center, _hclose, N'', hfit⟩ := hD k
    exact Or.inr (Or.inl ⟨N'', hfit, hatlas_k hatlas⟩)
  · obtain ⟨G, hG⟩ := exists_mixed_sign_nozero_piece_frame hε N' c' hc' hbound'
      (Nat.pos_of_ne_zero h0)
      (fun k => globallySubanalyticOn_mono (hO k) (chartClockGoodBase_definable P)
        (subset_univ _))
      (fun j => globallySubanalyticOn_mono (hC j) (chartClockGoodBase_definable P)
        (subset_univ _))
      (fun k => globallySubanalyticOn_mono (hO k)
        (chartClockPositiveFloorBase_definable P) (subset_univ _))
      (fun j => globallySubanalyticOn_mono (hC j)
        (chartClockPositiveFloorBase_definable P) (subset_univ _))
    refine ⟨G, fun η hη hηε => ?_⟩
    obtain ⟨D, hD⟩ := hG η hη hηε
    refine ⟨D, fun k => ?_⟩
    obtain ⟨hatlas_k, _center, _hclose, N'', hfit⟩ := hD k
    exact Or.inr (Or.inl ⟨N'', hfit, hatlas_k hatlas⟩)

end Hilbert16.TerminalModels
