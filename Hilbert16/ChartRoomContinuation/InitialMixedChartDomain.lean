import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialVerticalBackgrounds
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # The width-four angular range lies in the selected half strip -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates

/-- A lower rate floor puts the broad angular range of the selected path in
the domain of its actual chart determination and inside the half strip.
Source: `02-flags.tex:338–364,389–407`, `04-calculus.tex:751–786`. -/
theorem initialSelectedChart_angularRange_inside
    {m n k N : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (P : FreePath F) (ordinary : OrdinaryTest n b N)
    (entire : P.domain = Set.univ) (strip : ordinary.domain = interpolationStrip 1)
    (range : MapsTo ordinary.value ordinary.domain E.domain) {start : ℝ}
    (rate : ∀ j u, start < u → 8 ≤ P.rate j u) :
    ∀ j z, z ∈ angularRange P j 4 start →
      z ∈ (chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic).domain ∧
        |z.im| < 1 / 2 := by
  intro j z hz
  have large := rate j z.re hz.1
  have positive : 0 < P.rate j z.re := by linarith only [large]
  have height : |z.im| < 1 / 2 :=
    hz.2.trans_le ((div_le_iff₀ positive).mpr (by linarith only [large]))
  have inside : z ∈ ordinary.domain := strip.symm ▸ (height.trans (by norm_num) : z ∈ interpolationStrip 1)
  exact ⟨⟨entire.symm ▸ Set.mem_univ _, inside, range inside⟩, height⟩

#print axioms initialSelectedChart_angularRange_inside

end Hilbert16.FramePolynomial.ChartRoomAssembly
