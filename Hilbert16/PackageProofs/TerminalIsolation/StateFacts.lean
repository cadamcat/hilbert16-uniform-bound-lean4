import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.Request
import Hilbert16.RootTargets.RootRequest
/-!
# Retained data on the actual later terminal state

The continuation preserves the original labels, earlier joins, normalization
sums and requested derivatives. Its finite Taylor order and side weight meet
the requirements of the terminal recoupling on that same path.
Source: 03-separation.tex:91–112,1118–1150.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Every datum used by recoupling is supplied by the actual forward state
of the constructed terminal request. -/
theorem terminalState_facts {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (room : OrdinaryRoom n b) (hsmaller : room.smaller ⊆ G.request.ordinary.smaller)
    (hlarger : room.larger ⊆ G.request.ordinary.larger) :
    let S := V.state (V.next G.history (terminalRequest G a room)
      (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))
    (∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ S.request.labels) ∧
    (∀ j, j < p → j ∈ S.request.retainedJoins) ∧
    (∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ S.request.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0) ∧
    [] ∈ S.request.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ S.request.derivatives) ∧
    2 ≤ S.request.taylorOrder ∧
    (0 < p.val → 2 ≤ S.request.collarWindowConstant) ∧
    RootTargets.leadingSideWeight F ≤ S.request.minimumSideWeight ∧
    2 + (∑ j, |ell j|) ≤ (S.family.test ()).geometry.sideWeight ∧
    (∀ j ∈ S.request.retainedJoins, j < p) := by
  intro S
  have hext := terminalRequest_extension G a room hsmaller hlarger
  have hrefines := V.requested G.history (terminalRequest G a room) hext (terminalRequest_heldDemandsKept G a room)
  have hjoins_eq : S.request.retainedJoins = G.request.retainedJoins :=
    V.extension_joins G.history (terminalRequest G a room) hext (terminalRequest_heldDemandsKept G a room)
  have hcompat := V.compatible G.history (terminalRequest G a room) hext (terminalRequest_heldDemandsKept G a room)
  rcases hrefines with ⟨hlabels_sub, -, hderivs_sub, -, hweight_le, -, -, hnorms_sub, -, htaylor_le, -⟩
  rcases hcompat with ⟨-, -, -, -, hwindow_le, -⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j hj
    exact hlabels_sub (G.control.raw_labels sign j hj)
  · intro j hj
    rw [hjoins_eq]
    exact G.control.retained_joins j hj
  · intro j hj
    obtain ⟨rs, hrs, hsum⟩ := G.control.normalizations j hj
    exact ⟨rs, fun r hr => ⟨hnorms_sub (hrs r hr).1, (hrs r hr).2⟩, hsum⟩
  · exact hderivs_sub G.control.zeroth
  · intro slot
    exact hderivs_sub (G.control.first slot)
  · exact le_trans (le_max_right G.request.taylorOrder 2) htaylor_le
  · intro hp
    exact le_trans (G.control.collar_window hp) hwindow_le
  · exact le_trans (le_trans (le_max_left (RootTargets.leadingSideWeight F) _)
      (le_max_right G.request.minimumSideWeight _)) hweight_le
  · have hside1 : 2 + (∑ j, |ell j|) ≤ (terminalRequest G a room).minimumSideWeight :=
      le_trans (le_max_right (RootTargets.leadingSideWeight F) _)
        (le_max_right G.request.minimumSideWeight _)
    exact le_trans (le_trans hside1 hweight_le) (S.family.test ()).side_weight_guard
  · intro j hj
    rw [hjoins_eq] at hj
    exact G.no_later_joins j hj

end Hilbert16.PackageProofs.TerminalIsolation
