import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.AnchoredMap
/-! # Anchor indices and anchors of single history steps

A store drops finitely many anchors, a move keeps the index and moves
each anchor by its sample map, and a regular solve takes a subsequence
of the erased anchors. The input map of an affine or passive move undoes
its sample. Source: `04-calculus.tex:95–127,1068–1105`,
`05-elimination.tex:256–262,319–332`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The affine input map undoes the affine sample. -/
theorem affinePacketInput_inverse {n k : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (x : Space (n + k)) : affinePacketInput k b c L (affinePacketInput k c b L.symm x) = x := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    have inner : (fun i => affinePacketInput k c b L.symm x (Fin.castAdd k i)) =
        affineOrdinaryMap c b L.symm (fun i => x (Fin.castAdd k i)) := by
      funext i
      exact affinePacketInput_ordinary c b L.symm x i
    rw [affinePacketInput_ordinary, inner]
    simp only [affineOrdinaryMap, map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply,
      Pi.add_apply, Pi.sub_apply]
    ring
  | right j => simp only [affinePacketInput_free]

namespace Move

variable {n k : ℕ}

theorem input_sample_affine (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (x : ℕ → Space (n + k)) (a : ℕ) :
    (Move.affine b c L).input k ((Move.affine b c L).sample k x a) = x a :=
  affinePacketInput_inverse b c L (x a)

end Move

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

section plain

variable {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

end plain

section solve

variable {q : ℕ} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

end solve

end StageHistory

end Hilbert16.CleanRoom
