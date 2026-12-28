import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # A common frame lead for finitely many reserved request classes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {order jets : ℕ} {power side lead lead' : ℝ} {near near' : Set (ComplexSpace n)}
  {depth : RayDepth C} {W : PacketRequest m n k b}

/-- The same service is valid at a larger lead and in a smaller ordinary
neighbourhood. Its exact physical start continues to be the trial start.
Source: `04-calculus.tex:46–77,199–202,223–241,795–855`. -/
theorem WindowServesRoomsAt.raiseLead (h : WindowServesRoomsAt C mark order power near depth jets W side lead)
    (le : lead ≤ lead') (room : near' ⊆ near) : WindowServesRoomsAt C mark order power near' depth jets W side lead' := by
  intro n₁ b₁ R₁ ι A sides joins jet taylor angular explicit inner less powers window X inside fit starts
  obtain ⟨far, common, D, D0, serve⟩ := h A sides joins jet taylor angular explicit inner less powers X (inside.trans room) fit starts
  refine ⟨far, common, D, D0, fun κ index ready => ?_⟩
  obtain ⟨S, bounds, paths, exactStart⟩ := serve κ index fun a => (ready a).lead_le le
  exact ⟨S, bounds, paths, fun step stepLe => exactStart step (le.trans stepLe)⟩

/-- A finite collection of working classes fixes one nonnegative lead
before any member chooses its final backstep or side weight. Each exact
working request keeps the service of its own representative and room.
Source: `02-flags.tex:305–336,581–634,659–697`; `04-calculus.tex:46–77,223–241,795–855`. -/
theorem exists_reservedWindowFrameLead {Key : Type} (keys : Finset Key)
    (representative : Key → PacketRequest m n k b) (room : Key → Set (ComplexSpace n)) (orders : Key → ℕ)
    (served : ∀ key ∈ keys, WindowServesRoomsWith C mark order power (room key) depth (orders key) (representative key)) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ key ∈ keys, ∀ W' : PacketRequest m n k b,
      (representative key).SameBeforeCeiling W' → (∀ j, W'.maximumJoinEpsilon j ≤ (representative key).maximumJoinEpsilon j) →
      ∃ side : ℝ, WindowServesRoomsAt C mark order power (room key) depth (orders key) W' side lead ∧
        WindowServesStartsAt C mark order power (room key) (orders key) W' side lead := by
  classical
  choose lead lead0 serve using served
  let piece (key : Key) : ℝ := if h : key ∈ keys then lead key h else 0
  let bound := ∑ key ∈ keys, piece key
  have nonneg (key : Key) (here : key ∈ keys) : 0 ≤ piece key := by
    simpa [piece, here] using lead0 key here
  refine ⟨bound, Finset.sum_nonneg nonneg, fun key here W' same fits => ?_⟩
  have le : lead key here ≤ bound := by
    simpa [piece, here] using Finset.single_le_sum nonneg here
  obtain ⟨side, paid⟩ := serve key here W' same fits
  have common : WindowServesRoomsAt C mark order power (room key) depth (orders key) W' side bound :=
    paid.raiseLead le Subset.rfl
  exact ⟨side, common, common.startsAt⟩

/-- For the finite reserved keys a backstep chosen after the lead uses
that very lead on the unchanged class.
Source: `04-calculus.tex:46–77,199–202,223–241,795–855`. -/
theorem exists_reservedWindowFrameLead_withBackstep {Key : Type} (keys : Finset Key)
    (representative : Key → PacketRequest m n k b) (room : Key → Set (ComplexSpace n)) (orders : Key → ℕ)
    (served : ∀ key ∈ keys, WindowServesRoomsWith C mark order power (room key) depth (orders key) (representative key)) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ key ∈ keys, ∀ (back : ℝ) (longer : (representative key).backstep ≤ back),
      ∃ side : ℝ, WindowServesStartsAt C mark order power (room key) (orders key)
        ((representative key).withBackstep back longer) side lead := by
  obtain ⟨lead, lead0, all⟩ := exists_reservedWindowFrameLead keys representative room orders served
  refine ⟨lead, lead0, fun key here back longer => ?_⟩
  obtain ⟨side, _, starts⟩ := all key here ((representative key).withBackstep back longer)
    (sameBeforeCeiling_withBackstep (representative key) back longer) (fun _ => le_rfl)
  exact ⟨side, starts⟩

#print axioms WindowServesRoomsAt.raiseLead
#print axioms exists_reservedWindowFrameLead
#print axioms exists_reservedWindowFrameLead_withBackstep

end Hilbert16.CleanRoom.JointGrowth
