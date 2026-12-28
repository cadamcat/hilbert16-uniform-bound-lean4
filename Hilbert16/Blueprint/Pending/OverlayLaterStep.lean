import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Compatibility of later output overlays -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The output overlay uses the new base controls and the
prepared output transitions. At an earlier join the output
preparation must keep exactly the transition data already requested.
Source: `03-separation.tex:106–112,132–147,1107–1115`,
`04-calculus.tex:34–77,291–313`. -/
theorem LaterRequestExtension.overlay_step {m n k : ℕ} {b : Space n}
    {S R' S' Q Q' : PacketRequest m n k b}
    (hr : LaterRequestExtension (S.overlay Q) R')
    (hQQ' : LaterRequestExtension Q Q')
    (hR'S' : R'.Refines S')
    (kept : ∀ t ∈ S'.transitions, t.band ∈ Q.retainedJoins → t ∈ R'.transitions) :
    LaterRequestExtension (S.overlay Q) (S'.overlay Q') := by
  rcases hr with ⟨hWR, hWε, hWang, hWsafe, hWcollar, hWnorm, hWtrans⟩
  rcases hWR with ⟨hWlabels, _, hWderivatives, hWuses, _, _, hWtransitions, _, _, _, _, _, _⟩
  rcases hR'S' with ⟨hRlabels, _, hRderivatives, hRuses, _, _, hRtransitions, _, _, _, _, _, _⟩
  rcases hQQ' with ⟨hQQ, hQε, hQang, hQsafe, hQcollar, hQnorm, _⟩
  rcases hQQ with ⟨_, hQjoins, _, _, hQweight, hQepsilon, _, hQnormalizations,
    hQjet, hQtaylor, hQbackstep, hQsmall, hQlarge, hQreq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hWlabels.trans hRlabels, hQjoins, hWderivatives.trans hRderivatives,
      ?_, hQweight, hQepsilon, ?_, hQnormalizations, hQjet, hQtaylor, hQbackstep,
      hQsmall, hQlarge, hQreq⟩
    · intro u hu
      exact hRuses u (hWuses u hu)
    · intro t ht
      exact hRtransitions t (hWtransitions t ht)
  · exact hQε
  · exact hQang
  · exact hQsafe
  · exact hQcollar
  · intro r hr hrW j hj l hlj
    exact hQnorm r hr hrW j hj l hlj
  · intro t ht hj
    exact hWtrans t (kept t ht hj) hj

end Hilbert16.Blueprint
