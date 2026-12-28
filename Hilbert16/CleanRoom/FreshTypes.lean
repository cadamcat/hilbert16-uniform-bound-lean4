import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePosition
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PassivePosition
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # The chart just before an interchange

Read the origin of the old coordinate from the actual
affine instruction. A retained projection fixes that last
coordinate on the new chart as well.
Source: `05-elimination.tex:254–269,319–332,710–724,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a l e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E D : Endpoint source}
  {b₀ : Space l} {z u : Space 1}

private theorem origin_of_swap {p : ℕ} {c : Space (p + 1)}
    {A : Space (p + 1) ≃L[ℝ] Space (p + 1)} {y : Space p}
    (eq : Instruction.affine (Fin.append (Fin.append b₀ z) u) (Fin.append (Fin.append b₀ u) z)
      (Replacement.swap l) = .affine (Fin.append y u) c A) :
    p = l + 1 ∧ HEq y (Fin.append b₀ z) := by
  obtain ⟨len, h, _, _⟩ := Instruction.affine.inj eq
  have hp : p = l + 1 := (Nat.succ.inj len).symm
  subst p
  refine ⟨rfl, heq_of_eq ?_⟩
  have correct := eq_of_heq h
  funext i
  have read := congrFun correct (Fin.castAdd 1 i)
  rwa [Fin.append_left, Fin.append_left, eq_comm] at read

theorem Endpoint.origin_at_fresh
    (start : D.atStep a = U)
    (enter : D.instructions[a]? = some (.passive u))
    (read : D.instructions[a + 1]? = some (.affine (Fin.append (Fin.append b₀ z) u)
      (Fin.append (Fin.append b₀ u) z) (Replacement.swap l))) :
    U.n = l + 1 ∧ HEq U.b (Fin.append b₀ z) := by
  have move := D.each_passive _ _ enter
  rw [start] at move
  obtain ⟨v, hv, ok, points, next⟩ := move 1 u rfl
  have atNext := D.each_affine _ _ read
  rw [← next] at atNext
  obtain ⟨c, A, _, _, eq, _⟩ := atNext _ _ _ _ rfl
  exact origin_of_swap (y := U.b) (c := c) (A := A) eq

theorem Endpoint.present (E : Endpoint source) {l' : ℕ} {b' : Space l'}
    (count : E.n = l') (base : HEq E.b b') :
    ∃ (Tag : Type) (M K d : ℕ) (G : FlagSignature M K)
      (Y : Fin (d + 1) → RealPacketField Tag G l' b')
      (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B),
      E = H.endpoint := by
  subst l'
  obtain rfl := eq_of_heq base
  exact ⟨_, _, _, _, _, _, _, E.history, rfl⟩

theorem CommonInputs.last_origin (p : CommonInputs U E e) (keep : p.retains)
    (count : U.n = l + 1) (base : HEq U.b (Fin.append b₀ z)) :
    ∃ b' : Space (l + e), E.n = (l + e) + 1 ∧ HEq E.b (Fin.append b' z) := by
  rcases U with ⟨TU, MU, KU, NU, dU, GU, bU, YU, BU, HU⟩
  rcases E with ⟨TE, ME, KE, NE, dE, GE, bE, YE, BE, HE⟩
  change NU = l + 1 at count
  change HEq bU (Fin.append b₀ z) at base
  subst NU
  obtain rfl := eq_of_heq base
  have size : NE = (l + e) + 1 := by
    have read : NE = l + 1 + e := p.count
    omega
  subst NE
  refine ⟨fun i => bE (Fin.castAdd 1 i), rfl, heq_of_eq ?_⟩
  funext j
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]
  | right i =>
    have eq : p.ordinary (Fin.natAdd l i) = Fin.natAdd (l + e) i := by
      exact Fin.ext (by rw [keep]; simp only [Fin.val_natAdd]; omega)
    rw [Fin.append_right, ← eq]
    exact (p.base (Fin.natAdd l i)).trans (Fin.append_right _ _ _)

#print axioms Endpoint.origin_at_fresh
#print axioms Endpoint.present
#print axioms CommonInputs.last_origin

end Hilbert16.CleanRoom
