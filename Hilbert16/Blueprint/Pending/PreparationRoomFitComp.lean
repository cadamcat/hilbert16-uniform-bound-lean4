import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Room fit of a composite preparation -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `prepare_refines`: compose `hN.prepare_refines` and `hM.prepare_refines`.
`prepare_roomFits`: take `hRR' : R.Refines R'`, `h : OrdinaryRoomFits W (R.overlay O) R'` and
`hO : (p (p' R)).Refines O`. Put `O' := (p' R).overlay O`.
(1) `(p' R).Refines O'`: the items of `O'` are those of `p' R` (reflexive inclusions), and its
numerical controls, room and requirements are those of `O`, which `p' R` refines through
`hp (p' R)` and `hO` (`PacketRequest.Refines.trans`, then read the non-item components).
(2) `R.overlay O' = R.overlay O` (`PacketRequest.overlay` keeps the second request's room, controls
and requirements and the first one's items: `rfl` or `cases` on the structures), so `h` is the fit
at `R.overlay O'`; `hN.prepare_roomFits R R' O' hRR' h (1)` gives
`OrdinaryRoomFits Q ((p' R).overlay O) (p' R')`.
(3) `hM.prepare_roomFits (p' R) (p' R') O (hN.prepare_refines R R' hRR') (2) hO` is the claim.
source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,245–313.
constants: none. -/
/-- The room-fit clause composes along composite preparations (the outer preparation `p'` first,
then `p`), when `p` refines its requests.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,245–313. -/
theorem PreparationRoomFit.comp {C Q W : PacketCore Tag F n b}
    {p p' : PacketRequest m n k b → PacketRequest m n k b}
    (hp : ∀ R : PacketRequest m n k b, R.Refines (p R))
    (hM : PreparationRoomFit C Q p) (hN : PreparationRoomFit Q W p') :
    PreparationRoomFit C W (fun R => p (p' R)) := by
  refine ⟨?_, ?_⟩
  · intro R R' hRR'
    exact hM.prepare_refines (p' R) (p' R') (hN.prepare_refines R R' hRR')
  · intro R R' O hRR' hfit hPO
    let O' := (p' R).overlay O
    have hp'O : (p' R).Refines O :=
      PacketRequest.Refines.trans (hp (p' R)) hPO
    have hp'O' : (p' R).Refines O' := by
      rcases hp'O with ⟨_, hjoins, _, _, hweight, hepsilon, _, hnorm, hjet,
          htaylor, hbackstep, hsmaller, hlarger, hrequirements⟩
      exact ⟨Subset.rfl, hjoins, Subset.rfl, (fun _ h => h), hweight, hepsilon,
        (fun _ h => h), hnorm, hjet, htaylor, hbackstep, hsmaller, hlarger,
        hrequirements⟩
    have hfit' : OrdinaryRoomFits W (R.overlay O') R' := by
      simpa [O', PacketRequest.overlay] using hfit
    have hfitQ : OrdinaryRoomFits Q O' (p' R') :=
      hN.prepare_roomFits R R' O' hRR' hfit' hp'O'
    exact hM.prepare_roomFits (p' R) (p' R') O
      (hN.prepare_refines R R' hRR') hfitQ hPO

end Hilbert16.Blueprint
