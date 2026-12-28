import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedReverse
/-! # Reverse Taylor comparison through the actual input map

The earlier input of a final anchor is its own transported center. Its
cut ball is available from the final room, and the input map has bounded
jets with no width loss. Thus the comparison needs a transverse size
bound at those images only.
Source: `05-elimination.tex:264–281,307–332,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n k' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I W : Endpoint source}

/-- Reverse Taylor error on the lifted chart, differentiated on its
own independent inputs and evaluated with the free inputs of its hit. -/
theorem Earlier.reverse_pullback (h : I.Earlier W)
    (f : PacketFormula (I.d + 1) I.n I.m I.k) (ok : (I.history.packet f).isSome)
    (pos : ((I.history.packet f).get ok).Positive)
    (w : Fin I.n) (center : I.b w = 0)
    (J order requested cost : ℕ) (hc : 1 ≤ cost)
    (one : 1 ≤ order) (depth : order < J) (accuracy : cost * requested + order ≤ J)
    {ρ : ℕ → ℝ} {pw : ℕ} (hpower : 1 ≤ pw) (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (free : Fin k' → Fin W.k)
    (room : RoomIn W.anchors.point ρ pw (frozenSlice free W.anchors.point) W.field.core.realDomain)
    (transverse : ∃ C : ℝ, ∀ᶠ i in atTop,
      |I.inputAt W h (W.anchors.point i) (Fin.castAdd I.k w)| ^ cost ≤ C * ρ i) :
    NearIn W.anchors.point ρ pw (frozenSlice free W.anchors.point) order requested
      (fun _ x => I.history.value (f.reverseTaylor w J) (I.inputAt W h x))
      (fun _ x => I.history.value f (transverseCenter (Fin.castAdd I.k w) (I.inputAt W h x))) := by
  exact h.reverse_pullback_at (Tracks.self tendsto_id W.anchors.ordinary_converges) f ok pos w center
    J order requested cost hc one depth accuracy hpower lim unit free room transverse

#print axioms Earlier.reverse_pullback

end Hilbert16.CleanRoom.Endpoint
