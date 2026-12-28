import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
/-! # Ordinary substitutions of a complete library of raw expressions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Move

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)

/-- A passive extension, affine map or zero section operates on
every old determination, including the negative orders. Only the
context must be positive. The actual scalar on the new chart is
the old scalar at the prescribed input.
Source: `04-calculus.tex:185–241,1068–1105,1121–1133`. -/
def RawPull : Prop :=
  ∃ Z : Fin (d+1) → PacketCore Tag F l c,
    Compatible (Z 0) Z ∧ (∀ j, (Z j).realDomain = (Z 0).realDomain) ∧
    (Z 0).tree.array.IsPositive ∧ JointGrowth.Recorded (Z 0) Z ∧
    ∀ j, Stage.Pull M.ordinary (M.input k) (M.complexInput k) (Y j) (Z j)

theorem RawPull.listed (h : M.RawPull Y) : JointGrowth.Recorded (h.choose 0) h.choose :=
  h.choose_spec.2.2.2.1

theorem RawPull.pulls (h : M.RawPull Y) (j : Fin (d+1)) :
    Stage.Pull M.ordinary (M.input k) (M.complexInput k) (Y j) (h.choose j) :=
  h.choose_spec.2.2.2.2 j

def rawSlots (h : M.RawPull Y) (j : Fin (d+1)) : RealPacketField Tag F l c :=
  realize (h.choose j) ((h.listed M Y).complex j) fun x hx => by
    rw [((h.pulls M Y j).2.2.1 x hx).1,Complex.ofReal_im]

theorem raw_value (h : M.RawPull Y) (j : Fin (d+1)) {x : Space (l+k)}
    (hx : x ∈ (M.rawSlots Y h j).core.realDomain) :
    M.input k x ∈ (Y j).core.realDomain ∧
    (M.rawSlots Y h j).value x = (Y j).value (M.input k x) := by
  have step := h.pulls M Y j
  exact ⟨(step.2.1 x).mp hx, (congrArg Complex.re (step.2.2.1 x hx).1).trans (Complex.ofReal_re _)⟩

#print axioms raw_value

end Hilbert16.CleanRoom.Move
