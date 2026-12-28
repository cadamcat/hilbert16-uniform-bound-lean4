import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Retain output labels, words, uses and transitions through the two refinements.
Read numerical, room, angular and requirement clauses from the context extension.
Read new normalizations from S', rewrite with hnorm, and apply the old
output extension's vanishing clause. The ordinary overlay uses other norms. -/
/-- A later frame overlay keeps the output normalizations and
the transitions at previously selected joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`.
Source: 03-separation.tex:106–112; 04-calculus.tex:34–39,59–63,101–109. -/
theorem frameOverlay_later_step
    {S R' S' O O' : PacketRequest m n k b}
    (hr : LaterRequestExtension (S.frameOverlay O) R')
    (hOO' : LaterRequestExtension O O')
    (hR'S' : R'.Refines S')
    (hnorm : S'.normalizations = R'.normalizations)
    (kept : ∀ t ∈ S'.transitions, t.band ∈ O.retainedJoins → t ∈ R'.transitions) :
    LaterRequestExtension (S.frameOverlay O) (S'.frameOverlay O') := by
  rcases hr with ⟨hWR, hWε, hWang, hWsafe, hWcollar, hWnorm, hWtrans⟩
  rcases hWR with ⟨hWlabels, _, hWderivatives, hWuses, _, _, hWtransitions, hWnorm_sub, _, _, _, _, _, _⟩
  rcases hR'S' with ⟨hRlabels, _, hRderivatives, hRuses, _, _, hRtransitions, hRnorm_sub, _, _, _, _, _, _⟩
  rcases hOO' with ⟨hOO, hOε, hOang, hOsafe, hOcollar, _⟩
  rcases hOO with ⟨_, hOjoins, _, _, hOweight, hOepsilon, _, _,
    hOjet, hOtaylor, hObackstep, hOsmall, hOlarge, hOreq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun t ht hj => hWtrans t (kept t ht hj) hj⟩
  · refine ⟨hWlabels.trans hRlabels, hOjoins, hWderivatives.trans hRderivatives,
      ?_, hOweight, hOepsilon, ?_, hWnorm_sub.trans hRnorm_sub, hOjet, hOtaylor, hObackstep,
      hOsmall, hOlarge, hOreq⟩
    · intro u hu
      exact hRuses u (hWuses u hu)
    · intro t ht
      exact hRtransitions t (hWtransitions t ht)
  · exact hOε
  · exact hOang
  · exact hOsafe
  · exact hOcollar
  · intro r hr hrW j hj l hlj
    have hrR : r ∈ R'.normalizations := hnorm ▸ hr
    exact hWnorm r hrR hrW j hj l hlj

end Hilbert16.FramePolynomial
