import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FittedRoomRetention
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Set O' := (s K).overlay O. Outer refinement gives (s K).Refines O and O'.
The source's equal-room clause gives containment in s L. Its room-fit clause
at O' gives the exact outer fit, and prepare_refines gives (s K).Refines(s L).
Apply the outer fitted clause; no equality between the prepared rooms is used.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313. -/
/-- An equal-room source preparation followed by a fitted preparation retains fitted rooms.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313. -/
theorem preparedSource_keepsFittedRooms (Q W : PacketCore Tag F n b) :
  ∀ p s : PacketRequest m n k b → PacketRequest m n k b,
    (∀ R : PacketRequest m n k b, R.Refines (p R)) →
    PreparationRoomFit Q W s →
    PreparationKeepsFittedRooms W s →
    FittedRoomRetention Q p →
      PreparationKeepsFittedRooms W (fun R => p (s R)) := by
  intro p s hp hfit hkeep houter K L O hKL hord hfitW hPO
  let O' := (s K).overlay O
  have hsO : (s K).Refines O :=
    PacketRequest.Refines.trans (hp (s K)) hPO
  have hsO' : (s K).Refines O' := by
    rcases hsO with ⟨_, hjoins, _, _, hweight, hepsilon, _, hnorm, hjet,
        htaylor, hbackstep, hsmaller, hlarger, hrequirements⟩
    exact ⟨Finset.Subset.rfl, hjoins, Finset.Subset.rfl, (fun _ h => h), hweight,
      hepsilon, (fun _ h => h), hnorm, hjet, htaylor, hbackstep, hsmaller, hlarger,
      hrequirements⟩
  have hcont' : RoomContained O (s L) :=
    hkeep K L O hKL hord hfitW hsO
  have hfit' : OrdinaryRoomFits W (K.overlay O') L := by
    simpa [O', PacketRequest.overlay] using hfitW
  have hQfit : OrdinaryRoomFits Q O' (s L) :=
    hfit.prepare_roomFits K L O' hKL hfit' hsO'
  exact houter (s K) (s L) O
    (hfit.prepare_refines K L hKL) hcont' hQfit hPO

end Hilbert16.OrdinaryPacketPackages
