import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
/-! # Exact dependent logarithms at a test input -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b}

private theorem complexOrdinaryPart_input (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

/-- The dependent triangular row at the chart input equals the actual band
logarithm when the backgrounds agree at the same room point.
Source: `02-flags.tex:288–364`; `04-calculus.tex:141–158`.
Use the band's exact dependency identity, replace every exponential by
`flagScales_input_eq_scale`, and replace its background by `hbg`.
The ordinary part of `T.input z` is `T.ordinary.value z` by `Fin.append`.
No choice of a logarithm branch or connected neighborhood is needed. -/
theorem dependentRow_input_eq_logarithm (E : FlagChartExtension C)
    (T : PacketTest F n b R) {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l =
      E.background (T.ordinary.value z) l)
    (hdep : r ∉ Set.range F.freeNode) :
    (∑ l : Fin m, (F.coefficient r l : ℂ) * flagScales E (T.input z) l) +
      E.background (complexOrdinaryPart (T.input z)) r =
        (T.geometry.determination sign j).logarithm r z := by
  have hz' : z ∈ (T.geometry.determination sign j).domain :=
    T.geometry.domain_inside sign j hz
  rw [(T.geometry.determination sign j).dependency_identity z hz' r hdep]
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · refine Finset.sum_congr rfl ?_
    intro l _
    rw [flagScales_input_eq_scale E T hz hbg l, BandDetermination.scale]
  · rw [complexOrdinaryPart_input T z]
    exact (hbg r).symm

end Hilbert16.OneRateLayers
