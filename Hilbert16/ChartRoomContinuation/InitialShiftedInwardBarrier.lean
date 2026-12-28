import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialRootWedge
import Hilbert16.ChartRoomContinuation.InitialShiftedSideComparison
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart3
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The inward sign of the corrected side barrier -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The corrected barrier is strictly positive inward of its corrected
side. The unit wedge allows the root room to extend across the real ray.
Source `02-flags.tex:581–630,659–697`, `03-separation.tex:115–120` and
`04-calculus.tex:795–812`. -/
theorem initialSetup_shifted_inward_positive
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u t side shift : ℝ} (late : T.S0 < u)
    (inside : T.InRoom sign j u t ∨ |t| ≤ 1 / P.rate j u)
    (shiftNonnegative : 0 ≤ shift)
    (bracket : side ∈ Icc (T.lroot sign j 1 u) (T.lroot sign j 2 u))
    (root : ((D sign j).barrier j T.w T.K (atHeight sign u side)).re + shift = 0)
    (inward : t < side) :
    0 < ((D sign j).barrier j T.w T.K (atHeight sign u t)).re + shift := by
  by_cases oldInward : t < T.side sign j u
  · have positive : 0 < ((D sign j).barrier j T.w T.K (atHeight sign u t)).re := by
      rcases inside with room | wedge
      · exact T.inward_pos sign j late room oldInward
      · exact (initialBand_unit_height_buffer T sign j late wedge).2.1
    exact add_pos_of_pos_of_nonneg positive shiftNonnegative
  · have oldLower := (T.side_spec sign j late).1
    have inLower := oldLower.le.trans (le_of_not_gt oldInward)
    have window := T.window_props sign j late bracket
    have anti := initialSetup_barrier_strictAntiOn_above_level_one T sign j late window.1 window.2.2.1
    have compare := anti ⟨inLower, inward.le⟩ ⟨bracket.1, le_rfl⟩ inward
    linarith only [compare, root]

#print axioms initialSetup_shifted_inward_positive

end Hilbert16.FramePolynomial.ChartRoomAssembly
