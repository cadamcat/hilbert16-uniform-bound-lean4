import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-!
# Request facts of the terminal successor family

On a successor family at a request refining the common terminal request of a uniform prefix family
at the last band, the reached request has the labels, joins, normalizations, derivative words,
Taylor order and collar window of the coupling at the last band, and every member has the
normalization dominance of its side weight.
Source: 03-separation.tex:270–294,1118–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The request facts of the terminal successor family.
Source: 03-separation.tex:270–294,1118–1147,1226–1238. -/
theorem uniform_terminal_request_facts {D : PacketData C} {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (a : ℝ)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    (hrefines : (terminalRequestAt C P.request (packetLastBand C) ell a P.request.ordinary).Refines
      R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = P.request.retainedJoins) :
    (∀ sign (j : Fin m), j ≤ packetLastBand C →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R''.labels) ∧
    (∀ j, j < packetLastBand C → j ∈ R''.retainedJoins) ∧
    (∀ j : Fin m, j ≤ packetLastBand C → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R''.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum =
          if j ≤ l ∧ l < packetLastBand C then ell l else 0) ∧
    [] ∈ R''.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R''.derivatives) ∧
    2 ≤ R''.taylorOrder ∧ 2 ≤ R''.collarWindowConstant ∧
    RootTargets.leadingSideWeight F ≤ R''.minimumSideWeight ∧
    (∀ q, 2 + (∑ j, |ell j|) ≤ (S.family.test q).geometry.sideWeight) ∧
    (∀ j ∈ R''.retainedJoins, j < packetLastBand C) := by
  rcases hrefines with ⟨h_labels, _, h_derivs, _, h_weight, _, _, h_norm, _, h_taylor, _, _, _⟩
  rcases hext with ⟨_, _, _, _, h_collar, _⟩
  have h_P_req : (D.pathSupply.state (P.member 0).history).request = P.request := by
    rw [P.coupling.history 0, P.source.request 0]
  have h_no_later : ∀ j ∈ P.request.retainedJoins, j < packetLastBand C := by
    intro j hj
    have hj' : j ∈ (D.pathSupply.state (P.member 0).history).request.retainedJoins := by
      rw [h_P_req]
      exact hj
    exact (P.member 0).no_later_joins j hj'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j hj
    exact h_labels (P.coupling.control.raw_labels sign j hj)
  · intro j hj
    rw [hjoins]
    exact P.coupling.control.retained_joins j hj
  · intro j hj
    rcases P.coupling.control.normalizations j hj with ⟨rs, hrs_in, hrs_sum⟩
    exact ⟨rs, fun r hr => ⟨h_norm (hrs_in r hr).1, (hrs_in r hr).2⟩, hrs_sum⟩
  · exact h_derivs P.coupling.control.zeroth
  · intro slot
    exact h_derivs (P.coupling.control.first slot)
  · exact le_trans (le_max_right _ _) h_taylor
  · exact le_trans P.window h_collar
  · exact (le_max_left (Hilbert16.RootTargets.leadingSideWeight F) _).trans
      ((le_max_right P.request.minimumSideWeight _).trans h_weight)
  · intro q
    have h_ell : 2 + (∑ j, |ell j|) ≤ R''.minimumSideWeight :=
      (le_max_right (Hilbert16.RootTargets.leadingSideWeight F) _).trans
        ((le_max_right P.request.minimumSideWeight _).trans h_weight)
    exact h_ell.trans (S.family.test q).side_weight_guard
  · intro j hj
    rw [hjoins] at hj
    exact h_no_later j hj

end Hilbert16.Separation
