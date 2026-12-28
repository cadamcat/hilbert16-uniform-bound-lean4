import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/-
Destructure h and copy the non-cap refinement and control components.
Both cap functions become the constant ε, so their inequality is le_rfl
and their equality is rfl. No ordinary room or finite demand is changed.
Source: 04-calculus.tex:34–54,288–310.
-/
theorem withUniformCaps_growthExtension {m n k : ℕ} {b : Space n}
    {L W : PacketRequest m n k b} (h : L.GrowthExtension W)
    (ε : ℝ) (hε : 0 < ε) :
    (withUniformCaps L ε hε).GrowthExtension (withUniformCaps W ε hε) := by
  refine {
    refines := ?_
    retainedJoins := h.retainedJoins
    derivatives := h.derivatives
    maximumJoinEpsilon := rfl
    normalizations := h.normalizations
    jetOrder := h.jetOrder
    taylorOrder := h.taylorOrder
    backstep := h.backstep
    angularBufferPowers := h.angularBufferPowers
    safeIntervalLength := h.safeIntervalLength
    collarWindowConstant := h.collarWindowConstant }
  rcases h.refines with
    ⟨hlab, hjoin, hder, huse, hside, _, htrans, hnorm, hjet, htay, hback, hsmaller, hlarger, hdom⟩
  exact ⟨hlab, hjoin, hder, huse, hside, fun _ => le_rfl, htrans, hnorm, hjet, htay, hback,
    hsmaller, hlarger, hdom⟩

end Hilbert16.PacketCalculus.SourceDemand
