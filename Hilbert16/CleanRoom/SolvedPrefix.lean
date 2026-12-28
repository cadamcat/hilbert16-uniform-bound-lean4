import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SlotValues
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.TrialBlock
/-! # The solved equations vanish at every later input -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Stage.Solution

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y indices}
  (J : Solution Y indices ready reg)

/-- The room of the solved chart lies in the source domain of the
selected branch. Source: `04-calculus.tex:675–687,943–953`. -/
theorem source_of_scalar {y : Space (n + k)} (hy : y ∈ (J.scalar 0).core.realDomain) :
    y ∈ J.1.problem.sourceDomain := by
  have room := (J.2.2.2.property.2.1 0).room hy
  exact J.2.2.1.source_room y room.1 room.2

/-- On the room of the solved chart the solved equations vanish at the
graph input. Source: `04-calculus.tex:210–221,675–687`,
`05-elimination.tex:319–332`. -/
theorem equations_zero {y : Space (n + k)} (hy : y ∈ (J.scalar 0).core.realDomain)
    (i : Fin q) : (Y (indices i)).value (J.input y) = 0 := by
  have hs := J.source_of_scalar hy
  have room : realOrdinaryGraphInput y (J.2.1.value y) ∈ (Y 0).core.realDomain :=
    J.1.context_room y hs _ (J.1.root_room J.2.1 hs)
  have same : J.1.problem.equation (Fin.append y (J.2.1.value y)) =
      fun i => (Y (indices i)).value (realOrdinaryGraphInput y (J.2.1.value y)) := by
    rw [J.1.actual_equation]
    funext i
    rw [(system Y indices ready reg).equation_append, equation_value Y indices ready reg i _ room]
  exact congrFun (same.symm.trans (J.2.1.equation y hs)) i

#print axioms source_of_scalar
#print axioms equations_zero

end Stage.Solution

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem Endpoint.equations_of_slots {q d' : ℕ} (E : Endpoint source)
    (idx : Fin q → Fin (d' + 1)) (h : d' = E.d) (x : Space (E.n + E.k))
    (zero : ∀ i, ∀ j : Fin (E.d + 1), j.val = (idx i).val → (E.slots j).value x = 0) :
    E.equations idx h x = 0 :=
  funext fun i => zero i _ rfl

namespace Position

variable {N : ℕ}

/-- At a solve position the solved equations of the preceding stage
vanish at the input computed from `x`. -/
def Solved (p : Position source N) (x : Space N) : Prop :=
  ∀ (n' q' d' : ℕ) (b' : Space n') (u' : Space q') (idx : Fin q' → Fin (d' + 1)),
    p.instruction = .solve b' u' idx → ∀ h : d' = p.before.d,
      p.before.equations idx h (p.input x) = 0

def Solves (ps : List (Position source N)) (x : Space N) : Prop :=
  ∀ p ∈ ps, p.Solved x

theorem Solves.append {E : Endpoint source} {x : Space N}
    (i : Instruction) (g : Space N → Space (E.n + E.k)) (s : ℕ → ℕ)
    (earlier : Solves E.path (g x)) (fresh : Position.Solved ⟨E, i, g, s⟩ x) :
    Solves (Position.append E E.path i g s) x := by
  intro p hp
  rcases List.mem_append.mp hp with old | last
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp old
    exact earlier r hr
  · obtain rfl := List.mem_singleton.mp last
    exact fresh

end Position

/-- Every regular solve of the history holds on all later rooms: the
solved equations of the stage before it vanish at the computed input.
Source: `04-calculus.tex:210–241,675–687`, `05-elimination.tex:48–58,256–269,319–332`. -/
theorem StageChain.solves {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B)
    (x : Space (n + k)) (hx : x ∈ (Y 0).core.realDomain) :
    Position.Solves H.path x := by
  induction H with
  | start O _ => intro p hp; simp [path] at hp
  | @absorb _ _ d _ Y B H r f _ ok pos can ih =>
    have inside := (Stage.store_restriction Y B f ok r can).real_subset hx
    exact Position.Solves.append (E := H.endpoint) (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose) (ih x inside)
      (fun _ _ _ _ _ _ eq => nomatch eq)
  | @move _ _ _ _ _ _ Y B H M ok _ ih =>
    have inside := (M.actual Y ok 0 hx).1
    refine Position.Solves.append (E := H.endpoint) M.instruction (M.input _) id
      (ih _ inside) ?_
    intro _ _ _ _ _ _ eq
    cases M <;> cases eq
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    have inside := (J.actual 0 hx).1
    refine Position.Solves.append (E := H.endpoint) (.solve b u idx) J.input s
      (ih _ inside) ?_
    intro n' q' d' b' u' idx' eq h
    obtain ⟨rfl, rfl, rfl, -, -, same⟩ := Instruction.solve.inj eq
    obtain rfl := eq_of_heq same
    refine Endpoint.equations_of_slots _ _ h _ fun i j hj => ?_
    change (Y j).value (J.input x) = 0
    rw [show j = idx i from Fin.ext hj]
    exact J.equations_zero hx i
  | adjust H _ _ _ _ ih =>
    exact Position.Solves.append (E := H.endpoint) .adjust id id (ih x hx)
      (fun _ _ _ _ _ _ eq => nomatch eq)
  | narrow H U W h _ ih =>
    have inside := (h.choose 0).2.2.2 hx
    exact Position.Solves.append (E := H.endpoint) (.narrow U W) id id (ih x inside)
      (fun _ _ _ _ _ _ eq => nomatch eq)
  | subsequence H s _ ih =>
    exact Position.Solves.append (E := H.endpoint) .select id s (ih x hx)
      (fun _ _ _ _ _ _ eq => nomatch eq)

namespace Endpoint

/-- If the instruction after `D` in the history of `E` is a regular
solve, the solved equations of `D` vanish at the input computed from
every point of the room of `E`.
Source: `05-elimination.tex:256–269,319–332,528–550`. -/
theorem Earlier.solved {D E : Endpoint source} (h : D.Earlier E) {n' q' d' : ℕ}
    {b' : Space n'} {u' : Space q'} {idx : Fin q' → Fin (d' + 1)}
    (atStep : E.instructions[D.instructions.length]? = some (.solve b' u' idx))
    (hd : d' = D.d) (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
    D.equations idx hd (D.inputAt E h x) = 0 := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simp at atStep
  · have before : E.instructions[p.before.instructions.length]? = some p.instruction := by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      simp only [instructions, List.length_map, List.getElem?_map, E.ordered i p hi, hi,
        Option.map_some]
    have eq := Option.some.inj (before.symm.trans atStep)
    rw [inputAt_before hp]
    exact E.history.chain.solves x hx p hp _ _ _ _ _ _ eq hd

end Endpoint

#print axioms StageChain.solves
#print axioms Endpoint.Earlier.solved

end Hilbert16.CleanRoom
