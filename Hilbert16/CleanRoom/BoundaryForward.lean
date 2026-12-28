import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LayoutForwardJets
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Forward estimates at a transported boundary

The ball pulled back along the actual suffix is cut at the
original free inputs. The assembly sends the displayed center
to that transported point. Apply the forward jet estimates on
this ball to both the physical outputs and the records.
Source: `05-elimination.tex:413–435,495–506,580–588,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r j pw order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {ρ : ℕ → ℝ} {p : Powers}

theorem Segment.boundary_forward (M : Layout (C.atBoundary j) e r)
    (fixed : ∀ᶠ i in atTop, ∀ l, C.atStart (E.anchors.point i) (Fin.natAdd I.n (C.retention.free l)) =
      X.anchors.point (C.index i) (Fin.natAdd X.n l))
    (units : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (room : C.HitRoom (C.stage j) (C.stage_earlier j) ρ pw)
    (le : pw ≤ p.availableSource) :
    M.forwardAt ((C.stage j).indexAt E (C.stage_earlier j))
      (fun a l => C.hitAt (C.stage j) (C.stage_earlier j) a (M.perm (Fin.castAdd X.k l)))
      (C.hitScale ρ) order p := by
  let time := (C.stage j).indexAt E (C.stage_earlier j)
  let point := fun a l => C.hitAt (C.stage j) (C.stage_earlier j) a (M.perm (Fin.castAdd X.k l))
  let q := C.hitAt (C.stage j) (C.stage_earlier j)
  have center : ∀ᶠ i in atTop, M.assemble (time i) (point i) = q i :=
    fixed.mono (C.assemble_atBoundary _ M)
  have track : Tracks (C.stage j).anchors.point (C.stage j).b q time :=
    (C.stage_earlier j).tracks_anchors
  unfold Segment.HitRoom at room
  rw [funext (C.hitSlice_eq (C.stage_earlier j) (C.atBoundary j).sameFree)] at room
  have cut : RoomIn q (C.hitScale ρ) pw (frozenSlice (C.atBoundary j).oldFree q)
      (C.stage j).field.core.realDomain := room
  obtain ⟨c, K, hc, hK, near⟩ :=
    M.forward_jets (time := time) (point := point) (max order 2)
      (track.congr center) units (cut.congr_frozen center)
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [near, units] with i hi hu
  have sub : ball (point i) (c * C.hitScale ρ i ^ p.availableSource) ⊆
      ball (point i) (c * C.hitScale ρ i ^ pw) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 le) hc.le)
  have cost (n : ℕ) : K ≤ K * (C.hitScale ρ i ^ n)⁻¹ := by
    have one : 1 ≤ (C.hitScale ρ i ^ n)⁻¹ := by
      simpa only [inv_one] using inv_anti₀ (pow_pos hu.1 n) (pow_le_one₀ hu.1.le hu.2)
    exact le_mul_of_one_le_right hK.le one
  refine ⟨fun _ h => (hi _ (sub h)).1, ?_⟩
  intro x hx l lo high
  obtain ⟨f, g⟩ := (hi _ (sub hx)).2.2 l lo high
  exact ⟨f.trans (cost _), g.trans (cost _)⟩

#print axioms Segment.boundary_forward

end Hilbert16.CleanRoom
