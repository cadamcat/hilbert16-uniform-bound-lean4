import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMixedChartDomain
import Hilbert16.ChartRoomContinuation.InitialNormalizedContourRoot
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The selected chart contains the closed phase bracket at the cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates Hilbert16.PackageProofs.RetainedContours

/-- The selected chart contains the closed height bracket at the cut.
The forward real floors persist at the cut by continuity.
Source: `02-flags.tex:288–295,338–364,581–634`. -/
theorem initialSelectedChart_cut_domain
    {m n k N : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (P : FreePath F) (ordinary : OrdinaryTest n b N)
    (entire : P.domain = Set.univ) (strip : ordinary.domain = interpolationStrip 1)
    (range : MapsTo ordinary.value ordinary.domain E.domain) {cut : ℝ}
    (rate : ∀ j u, cut < u → 8 ≤ P.rate j u)
    (logarithm : ∀ j u, cut < u → 1 ≤ P.referenceLog j u) :
    let D := chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
    ∀ sign j, 0 < P.rate j cut ∧ 0 < P.referenceLog j cut ∧
      ∀ t ∈ Icc (0 : ℝ) (2 / P.rate j cut), atHeight sign cut t ∈ D.domain := by
  intro D sign j
  have large := initialContinuousAt_le_at_right_endpoint continuousAt_const
    ((rate_continuous P j).continuousAt (x := cut)) (rate j)
  have one := initialContinuousAt_le_at_right_endpoint continuousAt_const
    ((refLog_continuous P j).continuousAt (x := cut)) (logarithm j)
  have positive : 0 < P.rate j cut := by linarith only [large]
  refine ⟨positive, zero_lt_one.trans_le one, fun t ht => ?_⟩
  let z := atHeight sign cut t
  have zHeight : |z.im| < 1 := by
    rw [abs_atHeight_im, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((div_lt_iff₀ positive).mpr (by linarith only [large]))
  have inside : z ∈ ordinary.domain := strip.symm ▸ (zHeight : z ∈ interpolationStrip 1)
  exact ⟨entire.symm ▸ Set.mem_univ _, inside, range inside⟩

#print axioms initialSelectedChart_cut_domain

end Hilbert16.FramePolynomial.ChartRoomAssembly
