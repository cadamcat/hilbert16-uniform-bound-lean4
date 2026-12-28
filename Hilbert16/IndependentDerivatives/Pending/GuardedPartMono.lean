import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.RootRequest
/-!
# The guarded part of a request is monotone

Source: 04-calculus.tex:95–127.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {m n k : ℕ} {b : Space n}

/- Proof sketch. `guardedPart R` (RootRequest.lean:23–28) is `R` with the signed zero labels and with its domain uses
filtered by a predicate of the use alone. Unpack `h : L.Refines R` (PacketTests.lean:197–207); the uses conjunct is
`fun u hu => List.mem_filter.mpr ⟨h.uses u (List.mem_filter.mp hu).1, (List.mem_filter.mp hu).2⟩`, every
other conjunct is `h`'s, as in `guardedPart_growthExtension` (RootRequest.lean:56–63).
Source: 04-calculus.tex:95–127. -/
/-- The guarded part of a request is monotone in the request. Source: 04-calculus.tex:95–127. -/
theorem guardedPart_mono {L R : PacketRequest m n k b} (h : L.Refines R) :
    (guardedPart L).Refines (guardedPart R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  classical
  refine ⟨Finset.union_subset_union_left h1, h2, h3, ?_, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  intro u hu
  simp only [guardedPart, List.mem_filter] at hu ⊢
  exact ⟨h4 u hu.1, hu.2⟩

end Hilbert16.IndependentDerivatives
