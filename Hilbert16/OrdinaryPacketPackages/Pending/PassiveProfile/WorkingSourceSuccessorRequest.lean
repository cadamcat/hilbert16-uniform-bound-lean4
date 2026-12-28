import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.WorkingSourceRoomFits
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRequestFacts
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The actual source join, with its source room retained, is a legal
same-room successor request over that source request.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:34–77,1089–1144. -/
/- Use passiveRequestFacts for the source join's later extension and
passiveWorkingRequest_sourceRoomFits for every source room-fit conjunct.
Replacing only the join room by W.ordinary makes the two refinement room
inclusions identities. All other later-extension fields and room-fit item
lists are unchanged. This constructs a request, not a successor family. -/
theorem passiveWorkingRequest_sourceSuccessorRequest_facts
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R₀).Refines W)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (later : LaterRequestExtension (passiveWorkingRequest r R₀ W) R')
    (fit : OrdinaryRoomFits (passiveCore P q r) (passiveWorkingRequest r R₀ W) R')
    (epsilon : ℝ) (positive : 0 < epsilon) :
    let J := (passiveJoinRequest r W R' epsilon positive).withRoom W.ordinary
    LaterRequestExtension W J ∧ J.ordinary = W.ordinary ∧
      OrdinaryRoomFits P.core W J := by
  intro J
  have hJoinExt := ((passiveRequestFacts r).2.2.2 R₀ W R' epsilon positive refines later).1
  rcases hJoinExt with ⟨hRef, hMaxEps, hAng, hSafe, hCollar, hNorm⟩
  rcases hRef with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, -, -, hreq⟩
  have hRefJ : W.Refines J :=
    ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, fun _ h => h, fun _ h => h, hreq⟩
  have hLaterJ : LaterRequestExtension W J :=
    ⟨hRefJ, hMaxEps, hAng, hSafe, hCollar, hNorm⟩
  have hFit : OrdinaryRoomFits P.core W J :=
    passiveWorkingRequest_sourceRoomFits P r R₀ W refines R' fit epsilon positive
  exact ⟨hLaterJ, rfl, hFit⟩

end Hilbert16.OrdinaryPacketPackages
