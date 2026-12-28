import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Anchors carried along a history

Every index map of a history is strictly increasing. The input map of
an earlier prefix carries the anchors of the later stage to the anchors
of the earlier one when each step does so: a store and an affine or
passive move always, and a regular solve along anchors that are zeros
of its equations. Source: `05-elimination.tex:35–58,254–262,319–332`,
`04-calculus.tex:675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- The input map of an earlier prefix carries the later anchors to the
earlier ones, for all large indices. -/
def AnchorsKept (D E : Endpoint source) (h : D.Earlier E) : Prop :=
  ∀ᶠ a in atTop, D.inputAt E h (E.anchors.point a) = D.anchors.point (D.indexAt E h a)

theorem AnchorsKept.trans {D E Z : Endpoint source} {h : D.Earlier E} {g : E.Earlier Z}
    (hk : D.AnchorsKept E h) (gk : E.AnchorsKept Z g) : D.AnchorsKept Z (h.trans g) := by
  have tend := (indexAt_strictMono g).tendsto_atTop
  unfold AnchorsKept
  filter_upwards [gk, tend.eventually hk] with a ga ha
  rw [inputAt_trans h g, indexAt_trans h g, Function.comp_apply, Function.comp_apply, ga]
  exact ha

end Endpoint

namespace StageHistory

section plain

variable {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem absorb_anchorsKept (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (stored : Stage.canStore Y B f ok)
    (h : H.endpoint.Earlier (H.absorb f adm ok pos stored).endpoint) :
    H.endpoint.AnchorsKept (H.absorb f adm ok pos stored).endpoint h := by
  unfold Endpoint.AnchorsKept
  rw [H.absorb_inputAt f adm ok pos stored h, H.absorb_indexAt f adm ok pos stored h]
  exact Eventually.of_forall fun _ => rfl

theorem move_anchorsKept {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point))
    (inv : ∀ a, M.input k (M.sample k B.point a) = B.point a)
    (h : H.endpoint.Earlier (H.move M ok points).endpoint) :
    H.endpoint.AnchorsKept (H.move M ok points).endpoint h := by
  unfold Endpoint.AnchorsKept
  rw [H.move_inputAt M ok points h, H.move_indexAt M ok points h, H.move_anchors M ok points]
  exact Eventually.of_forall fun a => inv a

end plain

section solve

variable {q : ℕ} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- A regular solve carries its anchors back when the earlier anchors
are zeros of the solved equations. -/
theorem implicit_anchorsKept (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a))))
    (zero : ∀ᶠ a in atTop, ∀ i, (Y (idx i)).value (B.point a) = 0)
    (h : H.endpoint.Earlier (H.implicit idx reg ok s strict along).endpoint) :
    H.endpoint.AnchorsKept (H.implicit idx reg ok s strict along).endpoint h := by
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  unfold Endpoint.AnchorsKept
  rw [H.implicit_inputAt idx reg ok s strict along h, H.implicit_indexAt idx reg ok s strict along h,
    H.implicit_anchors idx reg ok s strict along]
  have conv : Tendsto (fun a => Stage.graphState (B.point a)) atTop (𝓝 u) := by
    have cont : Continuous (fun x : Space (n + q) => fun j : Fin q => x (Fin.natAdd n j)) :=
      continuous_pi fun j => continuous_apply _
    have h2 := (cont.tendsto _).comp B.ordinary_converges
    have e : (fun j : Fin q => (Fin.append b u : Space (n + q)) (Fin.natAdd n j)) = u := by
      funext j
      exact Fin.append_right b u j
    rw [e] at h2
    exact h2
  have near := conv.eventually (closedBall_mem_nhds u J.1.problem.radius_positive)
  have tend := strict.tendsto_atTop
  filter_upwards [tend.eventually zero, tend.eventually near] with a hz hn
  have mem : eraseGraphState (B.point (s a)) ∈ (J.scalar 0).core.realDomain := by
    have hmem := along.choose.admissible a
    rwa [along.choose_spec] at hmem
  exact J.input_of_zero (J.source_of_scalar mem) hn (B.admissible _) hz

end solve

end StageHistory

#print axioms Endpoint.AnchorsKept.trans
#print axioms StageHistory.absorb_anchorsKept
#print axioms StageHistory.move_anchorsKept
#print axioms StageHistory.implicit_anchorsKept

end Hilbert16.CleanRoom
