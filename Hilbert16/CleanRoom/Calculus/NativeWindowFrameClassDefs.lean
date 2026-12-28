import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The finite request classes of a served frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {depth : RayDepth W.chart}

/-- Each selected request class has a representative with a positive angle
ceiling and a window frame service in an ordinary neighbourhood.
Source: `03-separation.tex:91–112,142–147,191–205`; `04-calculus.tex:34–77,795–855`. -/
def NativeWindowFrameClasses (W : WideChart S.context) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (order : ℕ) (power : ℝ) (depth : RayDepth W.chart) : Prop :=
  ∀ R : PacketRequest m (n + q) k (Fin.append b u),
    ∃ (R₀ : PacketRequest m (n + q) k (Fin.append b u)) (near : Set (ComplexSpace (n + q))) (jets : ℕ),
      R.SameBeforeCeiling R₀ ∧ IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith W.chart mark order power near depth jets R₀

/-- A common frame angle ceiling supplies the representative of each class. -/
theorem nativeWindowFrameClasses_of_commonCeiling (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u), (∀ j, R.maximumJoinEpsilon j ≤ cap j) →
      ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith W.chart mark order power near depth jets R) :
    NativeWindowFrameClasses W mark order power depth := by
  intro R
  let R₀ := { R with maximumJoinEpsilon := cap, maximumJoinEpsilon_positive := positive }
  obtain ⟨near, jets, opened, germ, serving⟩ := frame R₀ (fun _ => le_rfl)
  exact ⟨R₀, near, jets, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    opened, germ, serving⟩

/-- The window classes of a chart can use the ceiling and reading order
at the finite bound of each request's orders.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,199–202,795–869`. -/
theorem nativeWindowFrameClasses_of_boundedOrderService
    (cap : ℕ → Fin m → ℝ) (positive : ∀ B j, 0 < cap B j)
    (frame : ∀ B : ℕ, ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ),
      IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      ∀ R : PacketRequest m (n + q) k (Fin.append b u), R.jetOrder ≤ B → R.taylorOrder ≤ B →
        (∀ j, R.maximumJoinEpsilon j ≤ cap B j) →
        WindowServesRoomsWith W.chart mark order power near depth jets R) :
    NativeWindowFrameClasses W mark order power depth := by
  intro R
  let B := max R.jetOrder R.taylorOrder
  let R₀ := { R with maximumJoinEpsilon := cap B, maximumJoinEpsilon_positive := positive B }
  obtain ⟨near, jets, opened, germ, serve⟩ := frame B
  exact ⟨R₀, near, jets, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, opened, germ,
    serve R₀ (le_max_left _ _) (le_max_right _ _) (fun _ => le_rfl)⟩

#print axioms nativeWindowFrameClasses_of_boundedOrderService
#print axioms nativeWindowFrameClasses_of_commonCeiling

end Hilbert16.CleanRoom
