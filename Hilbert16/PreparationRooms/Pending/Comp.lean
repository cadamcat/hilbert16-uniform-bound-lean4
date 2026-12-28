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
import Hilbert16.PreparationRooms.Kept
/-! # Fitted-room retention by a composite preparation -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Given `K,L,O`, use `hp` and the composite refinement to get
`(p' K).Refines O`. Apply `hN` to put both rooms of `O` in `p' L`.
Set `O' := (p' K).overlay O`; as in `PreparationRoomFit.comp`, obtain
`(p' K).Refines O'` and `K.overlay O' = K.overlay O`.
Use `hNfit.prepare_roomFits` for the fit on `Q`, then apply `hM` at
`p' K,p' L,O`, using `hNfit.prepare_refines` for monotonicity.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313. -/
/-- Room retention composes when the intermediate fit is transported by the
second map and the first preparation refines its input. -/
theorem PreparationKeepsFittedRoomsIn.comp {Q W : PacketCore Tag F n b}
    {p p' : PacketRequest m n k b → PacketRequest m n k b}
    (hp : ∀ R : PacketRequest m n k b, R.Refines (p R))
    (hNfit : PreparationRoomFit Q W p')
    (hM : PreparationKeepsFittedRoomsIn Q p)
    (hN : PreparationKeepsFittedRoomsIn W p') :
    PreparationKeepsFittedRoomsIn W (fun R => p (p' R)) := by
  intro K L O hKL hsmall hlarge hfit hPO
  have hp'O : (p' K).Refines O :=
    PacketRequest.Refines.trans (hp (p' K)) hPO
  have hrooms :
      O.ordinary.smaller ⊆ (p' L).ordinary.smaller ∧
        O.ordinary.larger ⊆ (p' L).ordinary.larger :=
    hN K L O hKL hsmall hlarge hfit hp'O
  let O' := (p' K).overlay O
  have hp'O' : (p' K).Refines O' := by
    rcases hp'O with ⟨_, hjoins, _, _, hweight, hepsilon, _, hnorm, hjet,
        htaylor, hbackstep, hsmaller, hlarger, hrequirements⟩
    exact ⟨Set.Subset.rfl, hjoins, Set.Subset.rfl, (fun _ h => h), hweight, hepsilon,
      (fun _ h => h), hnorm, hjet, htaylor, hbackstep, hsmaller, hlarger,
      hrequirements⟩
  have hfit' : OrdinaryRoomFits W (K.overlay O') L := by
    simpa [O', PacketRequest.overlay] using hfit
  have hfitQ : OrdinaryRoomFits Q O' (p' L) :=
    hNfit.prepare_roomFits K L O' hKL hfit' hp'O'
  exact hM (p' K) (p' L) O (hNfit.prepare_refines K L hKL) hrooms.1 hrooms.2 hfitQ hPO

end Hilbert16.Blueprint
