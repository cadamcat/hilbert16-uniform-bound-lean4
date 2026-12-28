import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Request facts of the coordinate preparation -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The two rooms of a ball cut shrink when the original rooms shrink. -/
private theorem ballRoom_subset {n : ℕ} {b : Space n} {O O' : OrdinaryRoom n b} {ρ : ℝ}
    {hρ : 0 < ρ} (hsmall : O'.smaller ⊆ O.smaller) (hlarge : O'.larger ⊆ O.larger) :
    (ballRoom O' ρ hρ).smaller ⊆ (ballRoom O ρ hρ).smaller ∧
      (ballRoom O' ρ hρ).larger ⊆ (ballRoom O ρ hρ).larger := by
  refine ⟨fun _ hz => ⟨hsmall hz.1, hz.2⟩, fun _ hz => ⟨hlarge hz.1, hz.2⟩⟩

private theorem refines_ordinary {m n k : ℕ} {b : Space n} {L R : PacketRequest m n k b}
    (h : L.Refines R) :
    R.ordinary.smaller ⊆ L.ordinary.smaller ∧ R.ordinary.larger ⊆ L.ordinary.larger := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hsmall, hlarge, _⟩
  exact ⟨hsmall, hlarge⟩

/-- The coordinate preparation is monotone for request refinement. -/
private theorem coordinatePrepare_mono {m n k : ℕ} {b : Space n}
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    (coordinatePrepare L).Refines (coordinatePrepare R) := by
  have hrooms := ballRoom_subset (ρ := 1) (hρ := one_pos) (refines_ordinary h).1
    (refines_ordinary h).2
  exact refines_requestWithRoom (coordinateSource_mono h) (ballRoom L.ordinary 1 one_pos)
    (ballRoom R.ordinary 1 one_pos) hrooms.1 hrooms.2

/-- The coordinate preparation refines every request, keeps its controls, is
monotone in growth extensions, commutes with raising the side weight, contains
the transition uses of the coordinate tree, and keeps the larger ordinary room
within distance two of the germ.
Source: 04-calculus.tex:46–77,101–109. -/
theorem coordinateRequestFacts (m n k : ℕ) (b : Space n) : CoordinateRequestFacts m n k b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R
    exact refines_requestWithRoom (coordinateSource_refines R) R.ordinary
      (ballRoom R.ordinary 1 one_pos) Set.inter_subset_left Set.inter_subset_left
  · intro R
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro L R hL
    exact ⟨coordinatePrepare_mono hL.refines, hL.retainedJoins, hL.derivatives,
      hL.maximumJoinEpsilon, hL.normalizations, hL.jetOrder, hL.taylorOrder, hL.backstep,
      hL.angularBufferPowers, hL.safeIntervalLength, hL.collarWindowConstant⟩
  · intro _ _
    rfl
  · intro R t ht
    exact coordinateSource_transition ht
  · intro R z hz
    have hball : z ∈ Metric.ball (fun i => (b i : ℂ)) (2 * 1) := hz.2
    rw [Metric.mem_ball] at hball
    rw [mul_one] at hball
    exact hball

end Hilbert16.OrdinaryPacketPackages
