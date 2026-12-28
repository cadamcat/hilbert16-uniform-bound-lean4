import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.RoomPos
/-!
# Explicit constants of the fast-damping room

All radii, weights and smallness thresholds of the fast-damping room are
explicit functions of the room data: the number of fast variables, the field
bound, the state, parameter and profile radii, and the lattice gap of the
imbalance.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped NNReal

variable (D : MixedRoomData)

/-- The number of fast variables. -/
def roomCount : ℕ := D.left.count + D.right.count

/-- Target for the input and detuning majorants. -/
def roomInputTarget : ℝ≥0 := 1 / (64 * 2 ^ roomCount D)

/-- The state weight of the input contraction, eight times the state room. -/
def roomStateWeight : ℝ≥0 := D.stateRadius.toNNReal / 16

/-- Target for the state derivative of the input logarithm. -/
def roomDerivTarget : ℝ≥0 := roomInputTarget D / roomStateWeight D

/-- Target for the output graph in the weighted norm. -/
def roomGraphTarget : ℝ≥0 := D.stateRadius.toNNReal / (4096 * 2 ^ roomCount D)

/-- The geometric factor of the state Cauchy estimates. -/
def roomSigma : ℝ≥0 := (2 / D.stateRadius).toNNReal

/-- The field bound. -/
def roomBound : ℝ≥0 := D.fieldBound.toNNReal

/-- The lattice gap of the imbalance. -/
def roomGap : ℝ≥0 := (imbalanceGap D).toNNReal

/-- Smallness threshold for the field bound times the first-order fast factor. -/
def roomTau : ℝ≥0 :=
  min (min (16 * roomGraphTarget D)
      (16 * roomStateWeight D * roomDerivTarget D / (roomSigma D + roomDerivTarget D)))
    (roomGap D * roomInputTarget D / (2 * (roomSigma D + roomDerivTarget D)))

/-- The fast weight ratio `2 w / R_p` of the room. -/
def roomQ : ℝ≥0 :=
  min (1 / (2 * ((roomCount D : ℝ≥0) + 1)))
    (roomTau D / (2 * ((roomCount D : ℝ≥0) + 1) * (roomBound D + 1)))

/-- The amplitude of the room. -/
def roomAmplitude : ℝ := roomPos ((roomQ D : ℝ) * D.profileRadius / 16)

/-- The state room radius. -/
def roomStateRadius : ℝ := roomPos (D.stateRadius / 128)

/-- The parameter room radius. -/
def roomParameterRadius : ℝ := roomPos (D.parameterRadius / 64)

/-- The explicit lower bound of the three room radii. -/
def roomKappa : ℝ := min (min (roomAmplitude D) (roomStateRadius D)) (roomParameterRadius D)

theorem roomKappa_pos : 0 < roomKappa D :=
  lt_min (lt_min (roomPos_pos _) (roomPos_pos _)) (roomPos_pos _)

end Hilbert16.MixedLayers
