import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.ScheduledFrameProfile
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
/-! # One physical lead through a bounded range of orders

Take the sum of the nonnegative leads on a finite rectangle of
Taylor and jet orders. The test strips are independent of the items
of the request. The weight of the side may still be chosen after
the full numerical request is given.
Source: `04-calculus.tex:34–77,199–241,704–817,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k order jets B : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {near area : Set (ComplexSpace n)} {depth : RayDepth C} {upper : Fin m → ℝ}

theorem frameLeadAtOrders (template : PacketRequest m n k b) (room : area ⊆ template.ordinary.larger)
    (sub : area ⊆ near) (pos : ∀ j, 0 < upper j)
    (serve : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ B → Q.taylorOrder ≤ B →
      (∀ j, Q.maximumJoinEpsilon j ≤ upper j) →
      WindowServesRoomsWith C mark order power near depth jets Q) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ W : PacketRequest m n k b,
      W.jetOrder ≤ B → W.taylorOrder ≤ B → (∀ j, W.maximumJoinEpsilon j ≤ upper j) →
        ∃ side, WindowServesRoomsAt C mark order power area depth jets W side lead := by
  let I := Fin (B + 1) × Fin (B + 1)
  let model (i : I) := { template with
    jetOrder := i.1.val, taylorOrder := i.2.val,
    maximumJoinEpsilon := upper, maximumJoinEpsilon_positive := pos }
  have service (i : I) : WindowServesRoomsWith C mark order power near depth jets (model i) :=
    serve (model i) (Nat.le_of_lt_succ i.1.isLt) (Nat.le_of_lt_succ i.2.isLt) (fun _ => le_rfl)
  choose lead lead0 select using service
  refine ⟨∑ i, lead i, Finset.sum_nonneg (fun i _ => lead0 i), ?_⟩
  intro W jet taylor angles
  let i : I := (⟨_, Nat.lt_succ_of_le jet⟩, ⟨_, Nat.lt_succ_of_le taylor⟩)
  have same : (model i).SameBeforeCeiling (frameProfile template W) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨side, paid⟩ := select i _ same angles
  have large : lead i ≤ ∑ j, lead j := Finset.single_le_sum (fun j _ => lead0 j) (Finset.mem_univ i)
  exact ⟨side, WindowServesRoomsAt.forRequest (W := W) (template := template) (WindowServesRoomsAt.raiseLead paid large sub) room⟩

#print axioms frameLeadAtOrders

end Hilbert16.CleanRoom.JointGrowth
