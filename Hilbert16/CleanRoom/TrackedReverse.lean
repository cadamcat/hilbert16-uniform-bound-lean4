import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CarriedTools
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.ReverseTracking
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
import Hilbert16.CleanRoom.TransportedBall
/-! # Reverse Taylor comparison through the actual input map

The earlier input of a tracking point is its transported center. Its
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
theorem Earlier.reverse_pullback_at (h : I.Earlier W)
    {u : ℕ → Space (W.n + W.k)} {s : ℕ → ℕ} (track : Tracks W.anchors.point W.b u s)
    (f : PacketFormula (I.d + 1) I.n I.m I.k) (ok : (I.history.packet f).isSome)
    (pos : ((I.history.packet f).get ok).Positive)
    (w : Fin I.n) (center : I.b w = 0)
    (J order requested cost : ℕ) (hc : 1 ≤ cost)
    (one : 1 ≤ order) (depth : order < J) (accuracy : cost * requested + order ≤ J)
    {ρ : ℕ → ℝ} {pw : ℕ} (hpower : 1 ≤ pw) (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (free : Fin k' → Fin W.k)
    (room : RoomIn u ρ pw (frozenSlice free u) W.field.core.realDomain)
    (transverse : ∃ C : ℝ, ∀ᶠ i in atTop,
      |I.inputAt W h (u i) (Fin.castAdd I.k w)| ^ cost ≤ C * ρ i) :
    NearIn u ρ pw (frozenSlice free u) order requested
      (fun _ x => I.history.value (f.reverseTaylor w J) (I.inputAt W h x))
      (fun _ x => I.history.value f (transverseCenter (Fin.castAdd I.k w) (I.inputAt W h x))) := by
  obtain ⟨hk, _⟩ := inputAt_free h
  let freeI (j : Fin k') := Fin.cast hk.symm (free j)
  have same (j) : (freeI j).val = (free j).val := rfl
  have unit' := unit.mono fun _ hi => And.intro hi.1.le hi.2
  have inside : ∀ᶠ i in atTop, u i ∈ W.field.core.realDomain := by
    obtain ⟨c, hc, ev⟩ := room
    filter_upwards [ev, unit] with i hi hu
    exact hi ⟨Metric.mem_ball_self (mul_pos hc (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩
  have tr := h.tracks track inside
  have earlier := h.transported_ball_at tr.2.1 same unit room
  have cut := (I.history.packet_result f (Option.some_get ok).symm).1
  have dom := RoomIn.of_restriction_tracking cut I.anchors tr earlier unit'
  have near := I.history.reverse_tracking f ok pos w center J order requested cost hc depth accuracy
    tr hpower lim unit _ dom transverse
  have jets (l : Fin (I.n + I.k)) : GrowDIn u ρ pw (frozenSlice free u) order 0
      (fun _ x => I.inputAt W h x l) :=
    growDIn_of_tracking track.2.1
      (fun _ _ tr dom => (h.jets_along (track.trans tr) dom order).apply l) room unit'
  have frozen (i : ℕ) (x : Space (W.n + W.k)) (hx : x ∈ frozenSlice free u i) :
      I.inputAt W h x ∈ frozenSlice freeI (I.inputAt W h ∘ u) i := by
    obtain ⟨_, flow⟩ := inputAt_free h
    intro j
    simp only [Function.comp_apply, freeI, flow, hx j]
  exact NearIn.pullback_carried (a := u) (Φ := I.inputAt W h)
    near jets one (frozenSlice_convex _ _)
    (Eventually.of_forall (frozenSlice_anchor _ _))
    (Eventually.of_forall frozen) le_rfl unit

#print axioms Earlier.reverse_pullback_at

end Hilbert16.CleanRoom.Endpoint
