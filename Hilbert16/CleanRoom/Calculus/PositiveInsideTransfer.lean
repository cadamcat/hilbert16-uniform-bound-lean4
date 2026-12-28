import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
/-! # Raws of two evaluations at a point with the same input and lift

Every raw jet of a packet evaluation at a point of its domain is the jet of the lifted raw function at the lift of its
band and at the input there. So two evaluations of the same packet, along two tests with the same input at a point and
with the same lift of a band, have the same raw jets of every label of that band at the point. This carries the raws of
one test to the raws of another at a common point. Source: `03-separation.tex:78–86,106–109`;
`04-calculus.tex:93–100`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Two evaluations with the same lift of a band and the same input at a point of both raw domains of a label of that
band have the same raw jets there. -/
theorem raw_jet_eq_of_same_input {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T') (sign : Bool) (j : Fin m) (α : Space j.val)
    (lift : E.lift sign j = E'.lift sign j) {z : ℂ} (input : T.input z = T'.input z)
    (hz : z ∈ E.domain sign ⟨j.castSucc, α⟩) (hz' : z ∈ E'.domain sign ⟨j.castSucc, α⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign ⟨j.castSucc, α⟩).jet w z = (E'.raw sign ⟨j.castSucc, α⟩).jet w z := by
  rw [evaluation_jet_eq_germJet _ hz, evaluation_jet_eq_germJet _ hz', E.raw_lift, E'.raw_lift, lift, input]

#print axioms raw_jet_eq_of_same_input

/-- Two evaluations with the same lift of a band and the same input at a point of the rooms of that band of both tests
have the same band logarithms there. -/
theorem logarithm_eq_of_same_input {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C T') (sign : Bool) (j : Fin m)
    (lift : E.lift sign j = E'.lift sign j) {z : ℂ} (input : T.input z = T'.input z)
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T'.geometry.room sign j).domain) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z = (T'.geometry.determination sign j).logarithm l z := by
  rw [← E.logarithm_identity sign j l z hz, ← E'.logarithm_identity sign j l z hz',
    evaluation_jet_eq_germJet _ hz, evaluation_jet_eq_germJet _ hz', E.logarithm_lift, E'.logarithm_lift, lift, input]

#print axioms logarithm_eq_of_same_input

/-- Two evaluations of one lifted function with the same lift, at a point of both domains where the inputs agree, have
the same jets there. -/
theorem liftedEvaluation_jet_eq {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ} {input input' : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (E' : LiftedEvaluation g D' input') (lift : E.lift = E'.lift) {z : ℂ}
    (same : input z = input' z) (hz : z ∈ D) (hz' : z ∈ D') (w : List (ComplexDerivativeSlot d)) :
    E.jet w z = E'.jet w z := by
  rw [evaluation_jet_eq_germJet E hz, evaluation_jet_eq_germJet E' hz', lift, same]

#print axioms liftedEvaluation_jet_eq

end Hilbert16.CleanRoom
