import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointWordRoom
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
/-! # Positivity of the corrected ambient operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

include pos in
/-- Each new summand is an ordinary polynomial times a whole
positive jet. The number of summands can depend on the request.
The radius is independent of the free input on the chosen tail.
Source: `05-elimination.tex:264–281,452–474`. -/
theorem reverse_bounded (w : Fin N) (J : ℕ) :
    PacketFormula.BoundedNear B.point c (H.value (f.reverseTaylor w J)) := by
  rw [H.reverse_value]
  let a := Fin.castAdd K w
  let v (j : ℕ) (x : Space (N+K)) :=
    (-x a) ^ j / (Nat.factorial j : ℝ) *
      ambientJet (List.replicate j a) (H.value f) x
  refine PacketFormula.BoundedNear.sum (Finset.range J) v ?_
  intro j _
  have factor : PacketFormula.BoundedNear B.point c
      (fun x => (-x a) ^ j / (Nat.factorial j : ℝ)) :=
    PacketFormula.bounded_ordinary (v := fun t => (-t w) ^ j / (Nat.factorial j : ℝ))
      (((continuous_apply w).continuousAt.neg.pow j).div_const _) _
  exact factor.mul (H.jet_bounded f ok pos (List.replicate j a))

include pos in
theorem reverse_positive (w : Fin N) (J : ℕ)
    (computed : (H.packet (f.reverseTaylor w J)).isSome) :
    ((H.packet (f.reverseTaylor w J)).get computed).Positive :=
  (H.packet_result _ (Option.some_get computed).symm).2.2.2 (H.reverse_bounded f ok pos w J)

#print axioms reverse_bounded
#print axioms reverse_positive

end Hilbert16.CleanRoom.StageHistory
