import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Transport
/-! # The retained ordinary square of a matched geometric instruction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The ordinary part of every actual move is its specified ordinary map. -/
theorem Move.input_ordinary_at {n l k : ℕ} {b : Space n} {c : Space l} (M : Move b c)
    (x : Space (l+k)) (j : Fin n) :
    M.input k x (Fin.castAdd k j) = M.ordinary (packetOrdinaryInput x) j := by
  cases M with
  | affine b c L => exact affinePacketInput_ordinary b c L x j
  | passive b r u conv => simp [Move.input,Move.ordinary,passiveOrdinaryProjection,passiveInputProjection,
      passiveInputIndex,coordinateSelector_apply,packetOrdinaryInput]
  | «section» n =>
    simp [Move.input,Move.ordinary,Move.insert,packetOrdinaryInput]
    rfl

namespace Retention

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {l l' : ℕ} {c : Space l} {c' : Space l'}
  (M : Move E.b c) (N : Move D.b c') (old : (M.calculate E.slots).isSome)
  (new : (N.calculate D.slots).isSome)
  (oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point))
  (newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point))
  (ordinary : Fin l ↪ Fin l') (base : ∀ i, c' (ordinary i) = c i)

set_option backward.isDefEq.respectTransparency false in
/-- The actual commuting map on the full real inputs pays the ordinary
commuting square for the coefficient germs. -/
theorem moved_ordinaryMap
    (maps : ∀ x, p.project (N.input D.k x) = M.input E.k ((p.moved M N old new oldSamples newSamples ordinary base).project x)) :
    ∀ x, coordinateSelector (𝕜 := ℝ) p.ordinary (N.ordinary x) =
      M.ordinary (coordinateSelector (𝕜 := ℝ) ordinary x) := by
  intro x
  let y : Space (l'+D.k) := Fin.append x 0
  let out := p.moved M N old new oldSamples newSamples ordinary base
  have read := maps y
  have first : packetOrdinaryInput y = x := funext fun _ => Fin.append_left _ _ _
  have second : packetOrdinaryInput (out.project y) = coordinateSelector (𝕜 := ℝ) ordinary x := by
    funext j
    change out.project y (Fin.castAdd E.k j) = _
    change Fin.append (fun i : Fin l => y (Fin.castAdd D.k (ordinary i)))
      (fun i : Fin E.k => y (Fin.natAdd l' (p.free i))) (Fin.castAdd E.k j) = x (ordinary j)
    exact (Fin.append_left _ _ _).trans (Fin.append_left _ _ _)
  funext j
  have eq := congrFun read (Fin.castAdd E.k j)
  change p.project (N.input D.k y) (Fin.castAdd E.k j) = M.input E.k (out.project y) (Fin.castAdd E.k j) at eq
  change Fin.append (fun i : Fin E.n => N.input D.k y (Fin.castAdd D.k (p.ordinary i)))
    (fun i : Fin E.k => N.input D.k y (Fin.natAdd D.n (p.free i))) (Fin.castAdd E.k j) =
      M.input E.k (out.project y) (Fin.castAdd E.k j) at eq
  rw [Fin.append_left,N.input_ordinary_at] at eq
  have right := M.input_ordinary_at (out.project y) j
  change M.input E.k (out.project y) (Fin.castAdd E.k j) = M.ordinary (packetOrdinaryInput (out.project y)) j at right
  rw [right,first] at eq
  exact eq.trans (congrArg (fun z => M.ordinary z j) second)

#print axioms Move.input_ordinary_at
#print axioms moved_ordinaryMap

end Retention
end Hilbert16.CleanRoom
