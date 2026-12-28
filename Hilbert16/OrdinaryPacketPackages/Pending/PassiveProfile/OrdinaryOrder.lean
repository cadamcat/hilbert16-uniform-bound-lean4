import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
/-! # Finite orders of a retained ordinary test -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Filter
open scoped Topology
open Hilbert16.Blueprint

/- Copy all fields of the original ordinary test, replacing only slow_jets
with the supplied evidence at M. Its domain, global complex function, real
reference, start and width are unchanged definitionally. No estimate or
uniformity is inferred from analyticity. -/
/-- The same ordinary functions and domain support another finite order once
its positive real-jet limits are supplied.
Source: 04-calculus.tex:34–42,67–77,746–784. -/
theorem ordinaryTest_at_order_exists {n N : ℕ} {b : Space n}
    (O : OrdinaryTest n b N) (M : ℕ)
    (slow : ∀ j (a : ℕ), 0 < a → a ≤ M →
      Tendsto (realJet a (fun u => (O.real_reference u j : ℂ))) atTop (nhds 0)) :
    ∃ O' : OrdinaryTest n b M,
      O'.domain = O.domain ∧ O'.value = O.value ∧
      O'.real_reference = O.real_reference ∧ O'.start = O.start ∧
      O'.halfWidth = O.halfWidth := by
  exact ⟨{
    domain := O.domain
    domain_open := O.domain_open
    value := O.value
    holomorphic := O.holomorphic
    real_symmetric := O.real_symmetric
    start := O.start
    halfWidth := O.halfWidth
    halfWidth_positive := O.halfWidth_positive
    forward_domain := O.forward_domain
    real_reference := O.real_reference
    real_agreement := O.real_agreement
    return_to_germ := O.return_to_germ
    slow_jets := slow
  }, rfl, rfl, rfl, rfl, rfl⟩

end Hilbert16.OrdinaryPacketPackages
