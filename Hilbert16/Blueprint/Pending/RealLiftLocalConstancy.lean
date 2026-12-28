import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-! # Local constancy of a selected lift on its actual real domain -/

noncomputable section

namespace Hilbert16.Blueprint

/-- On-domain equality transports the old lift's local-constancy certificate.
Use C.realLift_locally_fixed at x. Its neighborhood is already contained in
C.realDomain, so hL identifies both L y and L x with the original lift.
The global function L is unconstrained outside the actual real domain.
Source: 04-calculus.tex:95–109,280–313; 05-elimination.tex:419–450. -/
theorem realLift_locally_fixed_of_eqOn {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) :
    ∀ x ∈ C.realDomain, ∃ U : Set (Space (n + k)),
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ C.realDomain ∧ L y = L x := by
  intro x hx
  obtain ⟨U, hUopen, hxU, hU⟩ := C.realLift_locally_fixed x hx
  refine ⟨U, hUopen, hxU, fun y hy => ⟨(hU y hy).1, ?_⟩⟩
  rw [hL (hU y hy).1, (hU y hy).2]
  exact (hL hx).symm

end Hilbert16.Blueprint
