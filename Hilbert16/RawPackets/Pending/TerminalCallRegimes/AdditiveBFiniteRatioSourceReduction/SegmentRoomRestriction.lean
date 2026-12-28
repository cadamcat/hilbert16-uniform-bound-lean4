import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Restriction of the same independent segment room

Further compact selections retain the kernel, its library and its full
independent ordinary ball and affine clock chamber.
Source: 10-terminal.tex:973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {S : AdditiveBSpec} {reference : ℝ} {χ : Space S.slow.count}
  {η : Space S.ordinaryDimension} {δ M : ℝ}
  {R : SegmentFieldRoom S reference χ η δ M}

def SegmentKernel.restrict_room (Q : SegmentKernel R) {z : ℕ → Space (segmentCount S)}
    (room : LargeTerminalCallRoom Q.call z) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    LargeTerminalCallRoom Q.call (fun n => z (σ n)) where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.comp hσ.tendsto_atTop
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := by
    intro i
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    exact ⟨ε, hε, hσ.tendsto_atTop.eventually hmargin⟩
  regime := by
    have h := room.regime
    change Tendsto (fun n => (layerEquiv _ _ _ (z n)).1) atTop atTop at h
    change Tendsto (fun n => (layerEquiv _ _ _ (z (σ n))).1) atTop atTop
    exact h.comp hσ.tendsto_atTop

end Hilbert16.RawPackets.AdditiveBActionNormalization
