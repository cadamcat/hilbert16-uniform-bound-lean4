import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # Graph admission with bounded forward jets and anchor windows
Source: 02-flags.tex:288–336,366–387,502–508; 04-calculus.tex:34–77,795–812.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}
  {W : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b W ι}

/-- Admission on the actual graph inputs. The Taylor control bounds the
jets on their forward range, with small positive jets on every fixed
window about the original path anchors. -/
structure WindowAdmittedFamily (branch : RealOrdinaryBranch room.problem)
    (A : ControlledPacketTests F b W ι) : Prop where
  angular : A.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)
  references : ChartReferences branch A
  free : OldFreePaths (system := system) A
  explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)
  floor : FloorAfterStarts A

theorem WindowAdmittedFamily.tuned (held : WindowAdmittedFamily branch A) (i : ι) :
    TunedFreeRules (A.test i).path := (held.explicit i).tuned

/-- Reindex the original bounds, windows and real references together. -/
theorem WindowAdmittedFamily.reindex (held : WindowAdmittedFamily branch A) (index : κ → ι) :
    WindowAdmittedFamily branch (A.reindex index) := by
  obtain ⟨p, guard, rooms⟩ := held.angular
  refine ⟨⟨p, guard, fun i => rooms (index i)⟩, ?_, fun i => held.references (index i),
    fun i => held.free (index i), fun i => held.explicit (index i), fun i => held.floor (index i)⟩
  exact held.taylor.map fun h => {
    constant := h.constant
    constant_positive := h.constant_positive
    smallJets := h.smallJets
    real_jet_bound := fun i => h.real_jet_bound (index i)
    positive_jet_small := fun L i => h.positive_jet_small L (index i)
    comparison := fun i => h.comparison (index i) }

end Hilbert16.CleanRoom
