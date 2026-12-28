import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFrameOrder
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Serving a trial whose comparison uses more jets

Serving the strip uses only the identifying jets. If the trial
already matches further real jets, the same actual family is its
serving at that higher matching order.
Source: `04-calculus.tex:46–77,695–817,839–869`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {ι : Type}
  {A : ControlledPacketTests F b₁ R ι} {near : Set (ComplexSpace n)} {J order jets : ℕ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead : ℝ} {depth : RayDepth C}
  {W : PacketRequest m n k b}

/-- Only the proof of the matched order differs. The served tests and
all of their receipts are the same. -/
def WindowFrameServing.onHigherOrder {X : WindowFrameTrials C near J A} (le : order ≤ J)
    (S : WindowFrameServing C mark power W (X.weakenOrder le)) : WindowFrameServing C mark power W X :=
  { S with }

/-- Serve a sufficiently matched trial using the original frame
service at its identifying order. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.WindowServesRoomsAt.raiseTrialOrder (le : order ≤ J)
    (h : WindowServesRoomsAt C mark order power near depth jets W side lead) :
    WindowServesRoomsAt C mark J power near depth jets W side lead := by
  intro n₀ b₀ R₀ ι A sideWeight joins jet taylor angular explicit inner less powers near' X room oldRoom anchor
  obtain ⟨far, common, D, D0, serve⟩ :=
    h A sideWeight joins jet taylor angular explicit inner less powers (X.weakenOrder le) room oldRoom anchor
  refine ⟨far, common, D, D0, fun κ pick ready => ?_⟩
  obtain ⟨S, bounds, paths, starts⟩ := serve κ pick ready
  let T : WindowFrameServing C mark power W (X.reindex pick) :=
    WindowFrameServing.onHigherOrder le S
  exact ⟨T, ⟨bounds.weight, bounds.buffer, bounds.positive, bounds.first⟩, paths, starts⟩

/-- Raising the already matched order leaves the class lead and
the side and angle controls unchanged. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.WindowServesRoomsWith.raiseTrialOrder (le : order ≤ J)
    (h : WindowServesRoomsWith C mark order power near depth jets W) :
    WindowServesRoomsWith C mark J power near depth jets W := by
  obtain ⟨lead, lead0, serves⟩ := h
  refine ⟨lead, lead0, fun R same angles => ?_⟩
  obtain ⟨side, serve⟩ := serves R same angles
  exact ⟨side, serve.raiseTrialOrder le⟩

section FrameClasses

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : WideChart S.context} {depthV : RayDepth V.chart}

/-- The chosen representative of an old frame class serves the same
higher-order trial, with the original lead and ordinary room. -/
theorem NativeWindowFrameClasses.raiseTrialOrder (le : order ≤ J)
    (frame : NativeWindowFrameClasses V mark order power depthV) :
    NativeWindowFrameClasses V mark J power depthV := by
  intro R
  obtain ⟨key, near, jets, same, opened, germ, service⟩ := frame R
  exact ⟨key, near, jets, same, opened, germ, service.raiseTrialOrder le⟩

end FrameClasses

#print axioms WindowFrameServing.onHigherOrder
#print axioms Hilbert16.CleanRoom.JointGrowth.WindowServesRoomsAt.raiseTrialOrder
#print axioms Hilbert16.CleanRoom.JointGrowth.WindowServesRoomsWith.raiseTrialOrder
#print axioms NativeWindowFrameClasses.raiseTrialOrder

end Hilbert16.CleanRoom
