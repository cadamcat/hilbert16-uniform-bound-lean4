import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/-
Destructure h. Apply the same restriction to its refinement components,
using min monotonicity at the cap inequality. For the exact cap field,
rewrite h.maximumJoinEpsilon under min. All other controls are unchanged.
Source: 04-calculus.tex:34–54,288–310.
-/
private theorem restrictCaps_refines {m n k : ℕ} {b : Space n}
    {L W : PacketRequest m n k b} (h : L.Refines W)
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    (restrictCaps L ε hε).Refines (restrictCaps W ε hε) := by
  unfold PacketRequest.Refines at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun j => min_le_min le_rfl (h6 j), h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem restrictCaps_growthExtension {m n k : ℕ} {b : Space n}
    {L W : PacketRequest m n k b} (h : L.GrowthExtension W)
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    (restrictCaps L ε hε).GrowthExtension (restrictCaps W ε hε) where
  refines := restrictCaps_refines h.refines ε hε
  retainedJoins := h.retainedJoins
  derivatives := h.derivatives
  maximumJoinEpsilon := by
    funext j
    dsimp [restrictCaps]
    rw [congr_fun h.maximumJoinEpsilon j]
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

end Hilbert16.PacketCalculus.SourceDemand
