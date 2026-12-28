import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # The retained working room of a residual additive primitive

The room in the primitive carrier and the original middle-interval source
bounds refer to the same certificate and the same original solution.
Source: 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

/-- Packing the profile and state radii together preserves the original source room. -/
theorem additiveB_workingRoom_iff_source {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) :
    (PrimitiveCertificate.additiveB S C).WorkingRoom ↔ AdditiveBSourceRoom C := by
  constructor
  · rintro ⟨ρ, r, hρ, hρR, hr, hrR, h⟩
    exact ⟨⟨ρ, hρ, hρR, fun x hx t ht =>
      ⟨(h x hx t ht).1, (h x hx t ht).2.1, (h x hx t ht).2.2.1⟩⟩,
      ⟨r, hr, hrR, fun x hx t ht => (h x hx t ht).2.2.2⟩⟩
  · rintro ⟨⟨ρ, hρ, hρR, hp⟩, ⟨r, hr, hrR, hs⟩⟩
    exact ⟨ρ, r, hρ, hρR, hr, hrR, fun x hx t ht =>
      ⟨(hp x hx t ht).1, (hp x hx t ht).2.1, (hp x hx t ht).2.2, hs x hx t ht⟩⟩

end Hilbert16.RawPackets
