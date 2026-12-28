import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InputMove
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.OrdinaryTestRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionSelect
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Independent estimates under an exact change of coordinates

Transport a frozen test along the actual history map. All
positive derivatives of that map are bounded on a smaller
ball. The free coordinates need only retain the indices
that were frozen in the earlier test.
Source: `05-elimination.tex:264–281,319–332,425–435,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a b' pw o t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U W U' W' : Endpoint source}
  {free : Fin a → Fin W.k} {free' : Fin b' → Fin W'.k}
  {x : ℕ → Space (W.n + W.k)} {y : ℕ → Space (W'.n + W'.k)}
  {w : ℕ → ℝ} {s : ℕ → ℕ}

theorem Endpoint.Earlier.transport_tests (h : W.Earlier W')
    (track : Tracks W'.anchors.point W'.b y s)
    (room : RoomIn y w pw (frozenSlice free' y) W'.field.core.realDomain)
    (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (points : ∀ᶠ i in atTop, W.inputAt W' h (y i) = x i)
    (same : ∀ j, ∃ l, (free' l).val = (free j).val) (o : ℕ) :
    (∀ i, GrowDIn y w pw (frozenSlice free' y) o 0 (fun _ z => W.inputAt W' h z i)) ∧
    MapsRegions y w pw (frozenSlice free' y) x pw (frozenSlice free x) (fun _ => W.inputAt W' h) := by
  have grow (l : ℕ) (i : Fin (W.n + W.k)) :
      GrowDIn y w pw (frozenSlice free' y) l 0 (fun _ z => W.inputAt W' h z i) :=
    growDIn_of_tracking track.2.1 (fun _ _ tr inside =>
      (h.jets_along (track.trans tr) inside l).apply i) room
      (units.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  refine ⟨grow o, MapsRegions.of_growDIn le_rfl (grow 1) (frozenSlice_convex _ _)
    (points.mono fun _ hi => ⟨frozenSlice_anchor _ _ _, hi⟩) ?_ le_rfl units⟩
  obtain ⟨hk, _⟩ := Endpoint.inputAt_free h
  filter_upwards [points] with i hi z hz j
  obtain ⟨l, same⟩ := same j
  have eq : Fin.cast hk (free j) = free' l := Fin.ext same.symm
  rw [← hi, h.read_free hk, h.read_free hk, eq]
  exact hz l

theorem NearIn.along_history (h : W.Earlier W')
    (track : Tracks W'.anchors.point W'.b y s)
    (room : RoomIn y w pw (frozenSlice free' y) W'.field.core.realDomain)
    (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (points : ∀ᶠ i in atTop, W.inputAt W' h (y i) = x i)
    (same : ∀ j, ∃ l, (free' l).val = (free j).val)
    {f g : Space (W.n + W.k) → ℝ}
    (near : NearIn x w pw (frozenSlice free x) o t (fun _ => f) (fun _ => g)) :
    NearIn y w pw (frozenSlice free' y) o t (fun _ => f ∘ W.inputAt W' h)
      (fun _ => g ∘ W.inputAt W' h) := by
  obtain ⟨grow, maps⟩ := h.transport_tests track room units points same o
  have bound := NearIn.comp_right' near grow maps (by simp) units
  rw [Nat.mul_zero, Nat.sub_zero] at bound
  exact bound

theorem CommonInputs.scalarEstimate.commute {e : ℕ} {p : CommonInputs U W e}
    (hU : U.Earlier U') (hW : W.Earlier W') (q : CommonInputs U' W' e)
    (commute : ∀ z, p.project (W.inputAt W' hW z) = U.inputAt U' hU (q.project z))
    (track : Tracks W'.anchors.point W'.b y s)
    (room : RoomIn y w pw (frozenSlice free' y) W'.field.core.realDomain)
    (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (points : ∀ᶠ i in atTop, W.inputAt W' hW (y i) = x i)
    (same : ∀ j, ∃ l, (free' l).val = (free j).val)
    {f : Space (U.n + U.k) → ℝ} {g : Space (W.n + W.k) → ℝ}
    (cmp : p.scalarEstimate x w pw (frozenSlice free x) o t 0 f g) :
    q.scalarEstimate y w pw (frozenSlice free' y) o t 0
      (f ∘ U.inputAt U' hU) (g ∘ W.inputAt W' hW) := by
  obtain ⟨grow, maps⟩ := hW.transport_tests track room units points same o
  have pull := NearIn.comp_right' cmp.1 grow maps (by simp) units
  have bounded := GrowIn.comp_right_d cmp.2 grow maps units
  simp only [Function.comp_apply, commute, Nat.mul_zero, Nat.sub_zero] at pull bounded
  exact ⟨pull, bounded⟩

#print axioms Endpoint.Earlier.transport_tests
#print axioms NearIn.along_history
#print axioms CommonInputs.scalarEstimate.commute

end Hilbert16.CleanRoom
