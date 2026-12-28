import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CarriedTools
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PlaceSelected
import Hilbert16.CleanRoom.PlacedHitRoom
import Hilbert16.CleanRoom.PrefixHitRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.StartRoomTransfer
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Placing a varying thickness parameter

Set the additional ordinary input to the value prescribed at the
reference hit. Its convergence suffices for the first placement.
The projection and all free inputs are unchanged, so both source
rooms are available there.
Source: `05-elimination.tex:233–245,254–262,389–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CommonInputs

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I Y J D W : Endpoint source}
  {C : Segment Y J D} (p : CommonInputs J W 1) {j : Fin W.n}

def withParameter (x : Space (W.n + W.k)) (j : Fin W.n) (a : ℝ) :=
  Function.update x (Fin.castAdd W.k j) a

theorem withParameter_free (x : Space (W.n + W.k)) (a : ℝ) (i : Fin W.k) :
    withParameter (W := W) x j a (Fin.natAdd W.n i) = x (Fin.natAdd W.n i) := by
  apply Function.update_of_ne
  intro eq
  have := congrArg Fin.val eq
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

theorem project_parameter (retained : p.retains) (fresh : j.val = 0)
    (x : Space (W.n + W.k)) (a : ℝ) :
    p.project (withParameter (W := W) x j a) = p.project x := by
  funext l
  induction l using Fin.addCases with
  | left l =>
    simp only [project, Fin.append_left]
    apply Function.update_of_ne
    intro eq
    have same : (p.ordinary l).val = j.val := congrArg Fin.val (Fin.castAdd_injective _ _ eq)
    have order := retained l
    omega
  | right l => simp only [project, Fin.append_right, withParameter_free]

theorem parameter_tracks {z : ℕ → Space (W.n + W.k)} (tr : Tracks W.anchors.point W.b z id)
    {u : ℕ → ℝ} (limit : Tendsto u atTop (𝓝 (W.b j))) :
    Tracks W.anchors.point W.b (fun i => withParameter (W := W) (z i) j (u i)) id := by
  refine ⟨tendsto_id, tendsto_pi_nhds.mpr fun l => ?_, ?_⟩
  · by_cases eq : l = j
    · subst l
      simpa only [withParameter, Function.update_self] using limit
    · have ne : Fin.castAdd W.k l ≠ Fin.castAdd W.k j := fun h =>
        eq (Fin.castAdd_injective _ _ h)
      simpa only [withParameter, Function.update_of_ne ne] using tendsto_pi_nhds.mp tr.2.1 l
  · simpa only [withParameter_free] using tr.2.2

theorem place_parameter (retained : p.retains) (fresh : j.val = 0)
    (u : ℕ → ℝ) (limit : Tendsto u atTop (𝓝 (W.b j)))
    (L : Layout C e r) (hC : C.Hits)
    {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds ρ order powers accuracy) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hIJ : I.Earlier J) (hIW : I.Earlier W) (kept : I.KeepsFreeDomain W)
    (time : ℕ → ℕ) (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, p.project (W.anchors.point i) =
      J.anchors.point (J.indexAt D C.earlier (time i)))
    (frozen : Fin Y.k → Fin W.k) (same : ∀ j, (frozen j).val = (C.retention.free j).val) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness W.field.core) (H' : StageHistory source W.slots B')
      (S : Segment W W H'.endpoint),
      StrictMono s ∧ (S.retention = Retention.identity W ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      W.indexAt H'.endpoint S.earlier = s ∧ W.inputAt H'.endpoint S.earlier = id ∧
      (∀ a, B'.point a (Fin.castAdd W.k j) = u (time (s a))) ∧
      (∀ a, p.project (B'.point a) = J.inputAt D C.earlier (D.anchors.point (time (s a)))) ∧
      ∀ pw, powers.availableSource ≤ pw →
        RoomIn B'.point (ρ ∘ time ∘ s) pw (frozenSlice frozen B'.point) W.field.core.realDomain ∧
        RoomIn B'.point (ρ ∘ time ∘ s) pw (frozenSlice frozen B'.point)
          (p.project ⁻¹' J.field.core.realDomain) := by
  let z := p.placedHit C.earlier time
  let y (i : ℕ) := withParameter (W := W) (z i) j (u (time i))
  have tr : Tracks W.anchors.point W.b y id :=
    parameter_tracks (p.placedHit_tracks C.earlier time ht aligned) (limit.comp ht)
  have projectY (i : ℕ) : p.project (y i) = J.inputAt D C.earlier (D.anchors.point (time i)) :=
    (p.project_parameter retained fresh _ _).trans (p.project_replaceCommon _ _)
  have fixed : ∀ᶠ i in atTop, ∀ l, y i (Fin.natAdd W.n (W.oldFree l)) =
      W.anchors.point i (Fin.natAdd W.n (W.oldFree l)) := by
    filter_upwards [p.placedHit_fixed C.earlier time hIJ hIW aligned] with i hi l
    exact (withParameter_free (W := W) (j := j) _ _ _).trans (hi l)
  have rooms (pw : ℕ) (hpw : powers.availableSource ≤ pw) :
      RoomIn y (ρ ∘ time) pw (frozenSlice frozen y) W.field.core.realDomain ∧
      RoomIn y (ρ ∘ time) pw (frozenSlice frozen y) (p.project ⁻¹' J.field.core.realDomain) := by
    have base := L.transported_room hC bounds unit C.earlier (fun l => C.retention.free l)
      (fun l => ⟨l, rfl⟩) hpw
    have nonneg := unit.mono fun _ h => And.intro h.1.le h.2
    have pulled := p.roomIn_project (slice := frozenSlice frozen y) time ht base
      (Eventually.of_forall projectY)
      (Eventually.of_forall fun i _ hy => p.project_frozenSlice _ _ same (projectY i) hy) nonneg
    exact ⟨p.room_of_project hIJ kept tr pulled (ht.eventually nonneg), pulled⟩
  have inside := (rooms powers.availableSource le_rfl).1.centers (frozenSlice_anchor _ _)
    (ht.eventually (unit.mono fun _ h => h.1))
  obtain ⟨s, B', H', S, hs, eq, plain, ch, idx, inp⟩ :=
    W.history.select_adjustment tr inside fixed
  refine ⟨s, B', H', S, hs, plain, ch, idx, inp, ?_, ?_, ?_⟩
  · intro a
    simp only [eq, Function.comp_apply, y, withParameter, Function.update_self]
  · intro a
    rw [eq]
    exact projectY _
  · intro pw hpw
    rw [eq]
    obtain ⟨rW, rJ⟩ := rooms pw hpw
    exact ⟨rW.comp hs.tendsto_atTop, rJ.comp hs.tendsto_atTop⟩

#print axioms project_parameter
#print axioms parameter_tracks
#print axioms place_parameter

end Hilbert16.CleanRoom.CommonInputs
