import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Transport
/-! # Anchor indices and anchors of single history steps

A store drops finitely many anchors, a move keeps the index and moves
each anchor by its sample map, and a regular solve takes a subsequence
of the erased anchors. The input map of an affine or passive move undoes
its sample. Source: `04-calculus.tex:95–127,1068–1105`,
`05-elimination.tex:256–262,319–332`. -/

set_option autoImplicit false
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

theorem input_sample_passive {q : ℕ} (b : Space n) (r : Space q) (u : ℕ → Space q)
    (conv : Tendsto u atTop (𝓝 r)) (x : ℕ → Space (n + k)) (a : ℕ) :
    (Move.passive b r u conv).input k ((Move.passive b r u conv).sample k x a) = x a :=
  passiveInputProjection_insert n q k (x a) (u a)

end Move

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

section plain

variable {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem absorb_indexAt (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (stored : Stage.canStore Y B f ok)
    (h : H.endpoint.Earlier (H.absorb f adm ok pos stored).endpoint) :
    H.endpoint.indexAt (H.absorb f adm ok pos stored).endpoint h =
      fun a => a + (Stage.store_tail Y B f ok H.ready stored).choose :=
  (Endpoint.at_last_step (H.absorb_path f adm ok pos stored)).choose_spec.2

theorem absorb_anchors (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (stored : Stage.canStore Y B f ok) (a : ℕ) :
    (H.absorb f adm ok pos stored).endpoint.anchors.point a =
      B.point (a + (Stage.store_tail Y B f ok H.ready stored).choose) := rfl

theorem move_indexAt {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point))
    (h : H.endpoint.Earlier (H.move M ok points).endpoint) :
    H.endpoint.indexAt (H.move M ok points).endpoint h = id :=
  (Endpoint.at_last_step (E := (H.move M ok points).endpoint) (D := H.endpoint)
    (i := M.instruction) (f := M.input k) (s := id) rfl).choose_spec.2

theorem move_anchors {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point)) :
    (H.move M ok points).endpoint.anchors.point = M.sample k B.point :=
  points.choose_spec

end plain

section solve

variable {q : ℕ} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem implicit_indexAt (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a))))
    (h : H.endpoint.Earlier (H.implicit idx reg ok s strict along).endpoint) :
    H.endpoint.indexAt (H.implicit idx reg ok s strict along).endpoint h = s :=
  (Endpoint.at_last_step (E := (H.implicit idx reg ok s strict along).endpoint) (D := H.endpoint)
    (i := .solve b u idx) (f := ((Stage.solveWithRaws Y B idx H.ready reg).get ok).input)
    (s := s) (H.implicit_path idx reg ok s strict along)).choose_spec.2

theorem implicit_anchors (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    (H.implicit idx reg ok s strict along).endpoint.anchors.point =
      fun a => eraseGraphState (B.point (s a)) :=
  along.choose_spec

end solve

end StageHistory

#print axioms affinePacketInput_inverse
#print axioms Move.input_sample_affine
#print axioms Move.input_sample_passive
#print axioms StageHistory.absorb_indexAt
#print axioms StageHistory.absorb_anchors
#print axioms StageHistory.move_indexAt
#print axioms StageHistory.move_anchors
#print axioms StageHistory.implicit_indexAt
#print axioms StageHistory.implicit_anchors

end Hilbert16.CleanRoom
