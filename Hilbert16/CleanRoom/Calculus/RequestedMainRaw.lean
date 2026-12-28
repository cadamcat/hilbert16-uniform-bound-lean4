import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Paid main raw readings on the owning bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual sample is paid by a band label or a prescribed use
on the owning band, collar or fringe. Source: `03-separation.tex:91–147`,
`04-calculus.tex:34–42,95–109,1006–1048`. -/
def RequestedMainRawAt {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (label : PacketLabel m) (z : ℂ) : Prop :=
  T.MainDemandAt R sign label z

/-- On the evaluation's own interval the paid sample is in its actual
domain, even for an outer raw on a preceding fringe.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,1006–1048`. -/
theorem RequestedMainRawAt.evaluationDomain {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {C : PacketCore Tag F n b} (E : PacketEvaluation C T) {sign : Bool} {label : PacketLabel m}
    {z : ℂ} (paid : RequestedMainRawAt T sign label z)
    (window : T.InWindow E.coverageThreshold z.re) : z ∈ E.domain sign label := by
  rcases paid with ⟨j, α, rfl, requested, hz⟩ |
    ⟨item, requested, main, rfl, rfl, useRoom, hz⟩
  · exact E.requested_band sign j α requested ⟨hz, window⟩
  · have reads := E.requested_domains item requested useRoom
    simp only [main] at reads
    exact reads ⟨hz, window⟩

#print axioms RequestedMainRawAt.evaluationDomain

end Hilbert16.CleanRoom
