import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # The ordinary chart range of an interpolated band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

/-- The selected band's determination is defined at its actual ordinary
input throughout the band.
Source: `04-calculus.tex:46–77,751–817`. -/
theorem InterpolatedMember.room_subset_chartFramePreimage
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (I : InterpolatedMember E T) (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain ⊆ chartFramePreimage T E.domain := by
  intro z hz
  have determination := T.geometry.domain_inside sign j hz
  rw [I.determination sign j] at determination
  refine ⟨(T.room_ordinary_range hz).1, ?_⟩
  rw [I.value]
  exact determination.2.2

#print axioms InterpolatedMember.room_subset_chartFramePreimage

end Hilbert16.FramePolynomial.ChartRoomAssembly
