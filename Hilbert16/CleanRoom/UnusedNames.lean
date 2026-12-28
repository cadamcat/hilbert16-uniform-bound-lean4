import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetestedSupport
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.UnusedFree
import Hilbert16.CleanRoom.UnusedGraph
import Hilbert16.CleanRoom.UnusedMonomials
import Hilbert16.CleanRoom.UnusedScales
import Hilbert16.CleanRoom.UnusedTransport
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationNumerics.MonomialTools
import Hilbert16.LocalElimination.TestLaws
/-! # Independence of the retained scalar names

A new scalar can depend on additional independent inputs. The old
recipe uses only its retained names, and every matched regular solve
uses its original equations at those names. Source:
`04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,254–269`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

section Transport

variable {T Tag Tag' : Type} {m₀ k₀ n₀ m n k d l D : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {c : Space l}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {kept : Set (Fin k)} {S names : Set ℕ}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {Z : Fin (D+1) → RealPacketField Tag' F l c}

/-- Independence of the selected scalar names and all actual dependent
backgrounds. No requirement is imposed on the unused new names. -/
def UnusedInputsOn (Y : Fin (d+1) → RealPacketField Tag F n b)
    (kept : Set (Fin k)) (names : Set ℕ) : Prop :=
  (∀ i, i.val ∈ names → UnusedFree kept (Y 0).core.realDomain (Y i).value) ∧
  ∀ i, i ∉ range F.freeNode →
    UnusedFree kept (Y 0).core.realDomain (fun x => (Y 0).core.realBackgroundFunction x i)

theorem UnusedInputs.on (h : UnusedInputs Y kept) : UnusedInputsOn Y kept names :=
  ⟨fun i _ => h.1 i,h.2⟩

theorem UnusedInputsOn.retained_scale (h : UnusedInputsOn Y kept names) (closed : ClosedRows F S kept)
    (i : Fin m) (keep : i.val ∈ S) :
    UnusedFree kept (Y 0).core.realDomain (fun x => (Y 0).scale x i) := by
  intro x hx y hy pair
  let C := (Y 0).core
  have pos (x) (hx : x ∈ C.realDomain) (l : Fin m) : 0 < C.realScaleFunction x l := by
    rw [C.realScale_identity x hx]; exact Real.exp_pos _
  have claim : ∀ l : Fin m, i ≤ l → l.val ∈ S →
      C.realScaleFunction x l = C.realScaleFunction y l := by
    apply downward_induction i (fun l => l.val ∈ S →
      C.realScaleFunction x l = C.realScaleFunction y l)
    intro l _ ih hl
    by_cases free : l ∈ range F.freeNode
    · obtain ⟨u, rfl⟩ := free
      rw [Target.independent C x hx, Target.independent C y hy]
      exact pair.free u (closed.1 u hl)
    have sum : (∑ t, F.coefficient l t * C.realScaleFunction x t) =
        ∑ t, F.coefficient l t * C.realScaleFunction y t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases zero : F.coefficient l t = 0
      · rw [zero, zero_mul, zero_mul]
      rw [ih t (lt_of_not_ge (fun le => zero (F.triangular l t le))) (closed.2 l hl free t zero)]
    have eq : Real.log (C.realScaleFunction x l) = Real.log (C.realScaleFunction y l) := by
      rw [Target.dependent C x hx l free, Target.dependent C y hy l free, sum]
      exact congrArg (_ + ·) (h.2 l free _ hx _ hy pair)
    exact Real.log_injOn_pos (pos _ hx _) (pos _ hy _) eq
  change (Y 0).scale x i = (Y 0).scale y i
  rw [RealPacketField.scale_eq_real _ _ hx, RealPacketField.scale_eq_real _ _ hy]
  exact claim i le_rfl keep

theorem UnusedInputsOn.transport (h : UnusedInputsOn Y kept names)
    (f : Space (l + k) → Space (n + k))
    (old : ∀ x ∈ (Z 0).core.realDomain, f x ∈ (Y 0).core.realDomain)
    (scale : ∀ x ∈ (Z 0).core.realDomain, (Z 0).core.realScaleFunction x = (Y 0).scale (f x))
    (pres : ∀ x ∈ (Z 0).core.realDomain, ∀ y ∈ (Z 0).core.realDomain, FreePair kept x y →
      FreePair kept (f x) (f y))
    (slots : ∀ i, i.val ∈ names → UnusedFree kept (Z 0).core.realDomain (Z i).value) : UnusedInputsOn Z kept names := by
  refine ⟨slots, ?_⟩
  intro i dep x hx y hy pair
  have eq (z) (hz : z ∈ (Z 0).core.realDomain) :=
    dependent_background (old z hz) hz dep
      ((scale z hz).trans (RealPacketField.scale_eq_real _ _ (old z hz)))
  exact (eq x hx).trans ((h.2 i dep _ (old _ hx) _ (old _ hy) (pres _ hx _ hy pair)).trans
    (eq y hy).symm)

theorem UnusedInputsOn.store (h : UnusedInputsOn Y kept names) (closed : ClosedRows F S kept)
    (H : StageHistory source Y B) (f : PacketFormula (d + 1) n m k)
    (support : Instruction.retainedUse names S (.absorb f)) (adm : Stage.wellFormed Y B f)
    (ok : (f.interpret Y B).isSome) (pos : ((f.interpret Y B).get ok).Positive)
    (can : Stage.canStore Y B f ok) : UnusedInputsOn (Stage.store Y B f ok can) kept names := by
  have cut := Stage.store_restriction Y B f ok H.ready can
  refine h.transport id (fun _ hx => cut.real_subset hx) ?_ (fun _ _ _ _ pair => pair) ?_
  · intro x hx
    exact (RealPacketField.scale_eq_real _ _ hx).symm.trans (Stage.store_scale Y B f ok can hx)
  · intro i hi x hx y hy pair
    induction i using Fin.lastCases with
    | last =>
      rw [H.store_last_value f adm ok pos can x hx, H.store_last_value f adm ok pos can y hy]
      have paid := support (show d+1 ∈ names from hi)
      exact paid.1.unused_on (Y 0).core.realDomain_open
        (fun i used => h.1 i (paid.2 _ used)) (h.retained_scale closed)
        _ (cut.real_subset hx) _ (cut.real_subset hy) pair
    | cast t =>
      rw [Stage.store_value_castSucc]
      exact h.1 t hi _ (cut.real_subset hx) _ (cut.real_subset hy) pair

theorem UnusedInputsOn.move (h : UnusedInputsOn Y kept names) (M : Move b c) (ok : (M.calculate Y).isSome) :
    UnusedInputsOn (M.slots Y ok) kept names := by
  refine h.transport (M.input k) (fun _ hx => (M.actual Y ok 0 hx).1)
    (fun x hx => ((((M.calculate Y).get ok).property.2 0).2.2.1 x hx).2)
    (fun _ _ _ _ pair => pair.move M) ?_
  intro i hi x hx y hy pair
  have dom := (M.ready Y ok).2.2.2 i
  rw [(M.actual Y ok i (dom.symm.subset hx)).2, (M.actual Y ok i (dom.symm.subset hy)).2]
  exact h.1 i hi _ (M.actual Y ok 0 hx).1 _ (M.actual Y ok 0 hy).1 (pair.move M)

end Transport

section Graph

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  {kept : Set (Fin k)} {x y : Space (n + k)} {names : Set ℕ}

theorem UnusedInputsOn.graph (h : UnusedInputsOn Y kept names) (J : Stage.Solution Y idx ready reg)
    (equations : ∀ i, (idx i).val∈names)
    (hx : x ∈ (J.scalar 0).core.realDomain) (hy : y ∈ (J.scalar 0).core.realDomain)
    (pair : FreePair kept x y) : FreePair kept (J.input x) (J.input y) := by
  let z := J.2.1.value x
  let trial := realOrdinaryGraphInput y z
  have root : z ∈ closedBall u J.1.problem.radius := J.1.root_room J.2.1 (J.source_of_scalar hx)
  have room : trial ∈ (Y 0).core.realDomain := J.1.context_room y (J.source_of_scalar hy) z root
  have zeros (i : Fin q) : (Y (idx i)).value trial = 0 :=
    (h.1 _ (equations i) _ (J.actual 0 hx).1 _ room (pair.insert z)).symm.trans (J.equations_zero hx i)
  have erased : eraseGraphState trial = y := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;>
      simp only [trial, eraseGraphState, realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput,
        Fin.append_left, Fin.append_right]
  have atRoot : Stage.graphState trial = z := by
    funext i
    simp only [trial, Stage.graphState, realOrdinaryGraphInput, Fin.append_left, Fin.append_right]
  have solved := J.input_of_zero (z := trial) (by rw [erased]; exact J.source_of_scalar hy)
    (by rwa [atRoot]) room zeros
  rw [erased] at solved
  rw [solved]
  exact pair.insert z

theorem UnusedInputsOn.solve (h : UnusedInputsOn Y kept names) (J : Stage.Solution Y idx ready reg)
    (equations : ∀ i, (idx i).val∈names) :
    UnusedInputsOn J.scalar kept names := by
  refine h.transport J.input (fun _ hx => (J.actual 0 hx).1) ?_
    (fun _ hx _ hy pair => h.graph J equations hx hy pair) ?_
  · intro x hx
    exact ((J.2.2.2.property.2.1 0).real x hx).2.2
  · intro i hi x hx y hy pair
    have dom := J.scalar_ready.2.2.2 i
    rw [(J.actual i (dom.symm.subset hx)).2, (J.actual i (dom.symm.subset hy)).2]
    exact h.1 i hi _ (J.actual 0 hx).1 _ (J.actual 0 hy).1 (h.graph J equations hx hy pair)

end Graph

#print axioms UnusedInputsOn.retained_scale
#print axioms UnusedInputsOn.transport
#print axioms UnusedInputsOn.store
#print axioms UnusedInputsOn.move
#print axioms UnusedInputsOn.graph
#print axioms UnusedInputsOn.solve

end Hilbert16.CleanRoom
