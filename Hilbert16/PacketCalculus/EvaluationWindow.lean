import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Coverage on a packet evaluation's working interval -/

namespace Hilbert16.Blueprint

/-- On its working interval an evaluation covers all requested main and background occurrences.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
theorem PacketEvaluation.coverAtOfWindow {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) {z : ℂ}
    (hw : T.InWindow E.coverageThreshold z.re) :
    T.CoverAt E.domain E.backgroundRawDomain z := by
  refine ⟨?_, ?_⟩
  · intro sign α hd
    rcases hd with ⟨j, v, rfl, hl, hz⟩ | ⟨v, hv, hb, rfl, rfl, ho, hz⟩
    · exact E.requested_band sign j v hl ⟨hz, hw⟩
    · have h := E.requested_domains v hv ho
      simp only [hb] at h
      exact h ⟨hz, hw⟩
  · intro v hv l hb ho hz
    have h := E.requested_domains v hv ho
    simp only [hb] at h
    exact h ⟨hz, hw⟩

end Hilbert16.Blueprint
