import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ScaleLossTransportIdentity
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.RawPacketCovers.LiteralCover
/-!
# Polynomial residuals on one atomic packet frame

After declared denominators and roots are cleared, each residual is a real
polynomial in coordinate, primitive-jet, affine-exponential and bounded
ordinary analytic atoms. Those atoms share one flag chart. Finite polynomial
calculus compiles them to raw terminal packets.
Source: 11-counting.tex:704–778,838–879; 04-calculus.tex:245–354,623–652.
-/

noncomputable section

namespace Hilbert16.RawPacketCovers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- After adding argument copies and clearing declared denominators and
roots, each residual is polynomial in these atoms. Analytic operations
have independent bounded coordinate arguments. No inverse or rational
power remains.
Source: 11-counting.tex:704–778,838–879. -/
inductive TerminalAtom {D calls : ℕ} (P : Fin calls → PrimitiveCall D) where
  | coordinate (j : Fin D)
  | primitive (j : Fin calls) (word : List (Fin (P j).argumentCount))
  | affineExponential (constant : ℝ) (coefficient : Space D)
  | ordinaryAnalytic (a : ℕ) (op : BoundedAnalyticOperation a) (slot : Fin a → Fin D)

namespace TerminalAtom

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

def expression : TerminalAtom P → TerminalExpression P
  | .coordinate j => .coordinate j
  | .primitive j word => .primitive j word
  | .affineExponential c a => .affineExponential c a
  | .ordinaryAnalytic a op slot => .analytic a op (fun j => .coordinate (slot j))

def eval (a : TerminalAtom P) : Space D → ℝ := a.expression.eval

def RegularAt (a : TerminalAtom P) : Space D → Prop := a.expression.RegularAt

end TerminalAtom

/-- Real constants make the reality of the finite residual compilation
explicit. This grammar has no inverse and no root.
Source: 11-counting.tex:838–879. -/
inductive RealPacketPolynomial (s : ℕ) where
  | constant (c : ℝ)
  | input (i : Fin s)
  | add (p q : RealPacketPolynomial s)
  | mul (p q : RealPacketPolynomial s)

namespace RealPacketPolynomial

def eval {s : ℕ} : RealPacketPolynomial s → Space s → ℝ
  | .constant c => fun _ => c
  | .input i => fun x => x i
  | .add p q => fun x => p.eval x + q.eval x
  | .mul p q => fun x => p.eval x * q.eval x

def complex {s : ℕ} : RealPacketPolynomial s → PacketPolynomial s
  | .constant c => .constant (c : ℂ)
  | .input i => .input i
  | .add p q => .add p.complex q.complex
  | .mul p q => .mul p.complex q.complex

def terminal {D calls s : ℕ} {P : Fin calls → PrimitiveCall D}
    (atoms : Fin s → TerminalAtom P) : RealPacketPolynomial s → TerminalExpression P
  | .constant c => .constant c
  | .input i => (atoms i).expression
  | .add p q => .add (p.terminal atoms) (q.terminal atoms)
  | .mul p q => .mul (p.terminal atoms) (q.terminal atoms)

theorem complex_eval {s : ℕ} (p : RealPacketPolynomial s) (x : Space s) :
    p.complex.eval (fun i => (x i : ℂ)) = (p.eval x : ℂ) := by
  induction p with
  | constant c =>
    simp [complex, PacketPolynomial.eval, eval, Complex.ofReal_re, Complex.ofReal_im]
  | input i =>
    simp [complex, PacketPolynomial.eval, eval]
  | add p q hp hq =>
    simp only [complex, PacketPolynomial.eval, hp, hq, eval, Complex.ofReal_add]
  | mul p q hp hq =>
    simp only [complex, PacketPolynomial.eval, hp, hq, eval, Complex.ofReal_mul]

theorem terminal_eval {D calls s : ℕ} {P : Fin calls → PrimitiveCall D}
    (atoms : Fin s → TerminalAtom P) (p : RealPacketPolynomial s) (x : Space D) :
    (p.terminal atoms).eval x = p.eval (fun i => (atoms i).eval x) := by
  induction p with
  | constant c => rfl
  | input i => rfl
  | add p q hp hq =>
    simp only [terminal, TerminalExpression.eval, eval, hp, hq]
  | mul p q hp hq =>
    simp only [terminal, TerminalExpression.eval, eval, hp, hq]

/-- A real residual polynomial is a real packet polynomial. -/
theorem isReal {s : ℕ} (p : RealPacketPolynomial s) : polynomialIsReal p.complex := by
  induction p with
  | constant c =>
    simpa [complex, polynomialIsReal] using Complex.ofReal_im c
  | input _ =>
    simp [complex, polynomialIsReal]
  | add _ _ ihp ihq =>
    simpa [complex, polynomialIsReal] using And.intro ihp ihq
  | mul _ _ ihp ihq =>
    simpa [complex, polynomialIsReal] using And.intro ihp ihq

/-- Real evaluation agrees with the packet-polynomial evaluation on reals. -/
theorem polynomialRealEval_eq {s : ℕ} (p : RealPacketPolynomial s) (v : Space s) :
    polynomialRealEval p.complex v = p.eval v := by
  induction p with
  | constant c =>
    simp [complex, polynomialRealEval, eval, Complex.ofReal_re]
  | input i =>
    simp [complex, polynomialRealEval, eval]
  | add p q hp hq =>
    simp only [complex, polynomialRealEval, eval, hp, hq]
  | mul p q hp hq =>
    simp only [complex, polynomialRealEval, eval, hp, hq]

end RealPacketPolynomial

/-- Denominator and declared-root graph variables leave polynomial
residuals in coordinate, independent-kernel-jet, affine-exponential and
bounded ordinary analytic atoms. The old ambient derivatives have already
been formed before any graph tie is substituted.
Source: 11-counting.tex:704–778,838–879. -/
structure TerminalAtomicPresentation {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  count : ℕ
  atom : Fin count → TerminalAtom T.call
  polynomial : Fin T.equationCount → RealPacketPolynomial count
  equation : ∀ j, T.equation j = (polynomial j).terminal atom
  regular : ∀ i z, z ∈ T.domain → (atom i).RegularAt z

/-- An evaluation map with its transport of the factor bounds at every modulus
(`PreparedScaleLossTransport`).
Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429. -/
abbrev ScaledEvaluationMap {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C Q : PacketCore Tag F n b) : Type :=
  {M : PreparedPacketEvaluationMap C Q // PreparedScaleLossTransport M}

/-- Joint source selection supplies only the actual atomic packets. Their
finite residual polynomials are compiled afterwards. The flag and call
inputs, common frame and exact old reference are chosen together.
Source: 11-counting.tex:838–871; 04-calculus.tex:245–313,623–652. -/
structure TerminalAtomicPacketData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (P : TerminalAtomicPresentation T) where
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  point : Space ordinaryCount
  coordinates : RealFlagCoordinates signature ordinaryCount point
  Tag : Type
  context : RealPacketField Tag signature ordinaryCount point
  context_flag : FieldFlagIdentity context coordinates
  atomic : Fin P.count → RealPacketField Tag signature ordinaryCount point
  atomic_flag : ∀ i, FieldFlagIdentity (atomic i) coordinates
  atomic_eval : ∀ i, PreparedPacketEvaluationMap context.core (atomic i).core
  /-- Each atomic map transports the factor bounds at every modulus, as the frame-library
  bridges need. Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429. -/
  atomic_scale : ∀ i, PreparedScaleLossTransport (atomic_eval i)
  input_room : ∀ i, context.core.realDomain ⊆ (atomic i).core.realDomain
  backgroundAtlas : ∀ i, (atomic i).core.backgroundAtlas = context.core.backgroundAtlas
  background : ∀ i, (atomic i).core.background = context.core.background
  logarithm : ∀ i, (atomic i).core.logarithm = context.core.logarithm
  lift : ∀ i, (atomic i).core.realLift = context.core.realLift
  free_domain : ∀ i, (atomic i).core.freeDomain = context.core.freeDomain
  map : Space (ordinaryCount + freeCount) → Space ((a + n + extra) + T.added)
  map_continuous : ContinuousOn map coordinates.domain
  input : ∀ j, TerminalCallFlagInput (T.call j) coordinates map
  /-- The union of the anchors' graph-uniqueness, strict-domain and recovery neighbourhoods,
  chosen separately for every anchor; the graph domain, the residual identities and the recovery
  are asked on it only. Source: 11-counting.tex:670–702,911–923. -/
  selected : Set (Space (ordinaryCount + freeCount)) := Set.univ
  selected_open : IsOpen selected := by exact isOpen_univ
  reference_selected : ∀ q, coordinates.reference q ∈ selected := by
    exact fun _ => Set.mem_univ _
  atomic_identity : ∀ i x, x ∈ context.core.realDomain → x ∈ selected →
    (atomic i).value x = (P.atom i).eval (map x)
  ordinary_arguments : ∀ i, match P.atom i with
    | .ordinaryAnalytic arity op slot =>
        ∃ args : Space ordinaryCount → Space arity,
          AnalyticOnNhd ℝ args coordinates.ordinaryDomain ∧
          (∀ x ∈ coordinates.domain, args (fun j => x (Fin.castAdd freeCount j)) =
            fun j => map x (slot j)) ∧
          ∀ t ∈ coordinates.ordinaryDomain, args t ∈ Metric.ball op.center op.radius
    | _ => True
  target_room : ∀ x ∈ context.core.realDomain, x ∈ selected → map x ∈ T.domain
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  hit : ∀ q, map (coordinates.reference q) =
    Fin.append (sequence (T.subsequence (subsequence q)))
      (T.graph.branch (sequence (T.subsequence (subsequence q))))
  retainedFree : Fin freeCount
  /-- The recovery of the retained old free input at each anchor, by that anchor's locally
  invertible affine and lifted logarithmic flag changes. It is asked only near that anchor's
  reference point; anchors are not compared. Source: 11-counting.tex:683–697,911–923. -/
  recover : ℕ → Space (a + n + extra) → ℝ
  free_recovery : ∀ q, ∀ᶠ x in 𝓝 (coordinates.reference q),
    x ∈ context.core.realDomain → x ∈ selected →
    (∀ j, (P.polynomial j).eval (fun i => (atomic i).value x) = 0) →
      recover q (fun j => map x (Fin.castAdd T.added j)) =
        x (Fin.natAdd ordinaryCount retainedFree)

/-- The actual atomic frame is an input of the ordinary finite polynomial
calculus, with literal original backgrounds, logarithms and free domain. -/
def TerminalAtomicPacketData.tuple {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalAtomicPacketData P) : PacketTuple D.context.core P.count where
  core := fun i => (D.atomic i).core
  data := fun i => (D.atomic i).data
  path_supply := fun i => (D.atomic i).path_supply
  backgroundAtlas := D.backgroundAtlas
  background := D.background
  logarithm := D.logarithm
  lift := D.lift
  free_domain := D.free_domain

/-- Each atomic packet is a literal leaf on the context chart. -/
def atomicLeaf {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalAtomicPacketData P) (i : Fin P.count) :
    LiteralPacketOn D.coordinates D.context where
  field := D.atomic i
  flag := D.atomic_flag i
  evalMap := D.atomic_eval i
  backgroundAtlas := D.backgroundAtlas i
  background := D.background i
  logarithm := D.logarithm i
  lift := D.lift i
  free_domain := D.free_domain i

/-- Finite real polynomials in the atomic packets are raw terminal packets.
The named input is `Packages.packet_polynomial_calculus`. -/
theorem atomic_packet_raw_data {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalAtomicPacketData P) : Nonempty (TerminalRawPacketData T) := by
  classical
  have hpack : ∀ j, ∃ Q : LiteralPacketOn D.coordinates D.context,
      Q.field.core.realDomain ⊆ D.context.core.realDomain ∧
      ∀ x ∈ Q.field.core.realDomain,
        Q.field.value x =
          polynomialRealEval (P.polynomial j).complex
            (fun i => (D.atomic i).value x) := by
    intro j
    obtain ⟨Q, hsub, hQ⟩ := polynomial_literal_packet D.coordinates D.context
      D.context_flag (atomicLeaf D) (P.polynomial j).complex
      (RealPacketPolynomial.isReal (P.polynomial j))
    refine ⟨Q, hsub, ?_⟩
    intro x hx
    simpa [atomicLeaf] using hQ x hx
  let rawPacket : Fin T.equationCount → LiteralPacketOn D.coordinates D.context :=
    fun j => Classical.choose (hpack j)
  have raw_spec : ∀ j,
      (rawPacket j).field.core.realDomain ⊆ D.context.core.realDomain ∧
      ∀ x ∈ (rawPacket j).field.core.realDomain,
        (rawPacket j).field.value x =
          polynomialRealEval (P.polynomial j).complex
            (fun i => (D.atomic i).value x) :=
    fun j => Classical.choose_spec (hpack j)
  have hpoly : ∀ j {x}, x ∈ D.context.core.realDomain → x ∈ D.selected →
      (P.polynomial j).eval (fun i => (D.atomic i).value x) =
        (T.equation j).eval (D.map x) := by
    intro j x hx hsel
    have hargs : (fun i => (D.atomic i).value x) =
        fun i => (P.atom i).eval (D.map x) := by
      funext i
      exact D.atomic_identity i x hx hsel
    rw [hargs]
    rw [← RealPacketPolynomial.terminal_eval P.atom (P.polynomial j) (D.map x)]
    rw [P.equation j]
  have hidentity : ∀ j x, x ∈ (rawPacket j).field.core.realDomain → x ∈ D.selected →
      (rawPacket j).field.value x = (T.equation j).eval (D.map x) := by
    intro j x hx hsel
    rw [(raw_spec j).2 x hx, RealPacketPolynomial.polynomialRealEval_eq]
    exact hpoly j ((raw_spec j).1 hx) hsel
  have hfree : ∀ q, ∀ᶠ x in 𝓝 (D.coordinates.reference q),
      x ∈ D.context.core.realDomain → x ∈ D.selected →
      (∀ j, x ∈ (rawPacket j).field.core.realDomain ∧
        (rawPacket j).field.value x = 0) →
      D.recover q (fun t => D.map x (Fin.castAdd T.added t)) =
        x (Fin.natAdd D.ordinaryCount D.retainedFree) := by
    intro q
    refine (D.free_recovery q).mono fun x hD hx hsel hj => ?_
    apply hD hx hsel
    intro j
    have hxj := (hj j).1
    have hv := (hj j).2
    have hval := (raw_spec j).2 x hxj
    rw [RealPacketPolynomial.polynomialRealEval_eq] at hval
    rw [← hval]
    exact hv
  exact ⟨{
    scaleCount := D.scaleCount
    freeCount := D.freeCount
    ordinaryCount := D.ordinaryCount
    signature := D.signature
    point := D.point
    coordinates := D.coordinates
    Tag := D.Tag
    context := D.context
    context_flag := D.context_flag
    raw := fun j => (rawPacket j).field
    raw_flag := fun j => (rawPacket j).flag
    raw_source := .maps (fun j => (rawPacket j).evalMap)
    backgroundAtlas := fun j => (rawPacket j).backgroundAtlas
    background := fun j => (rawPacket j).background
    logarithm := fun j => (rawPacket j).logarithm
    lift := fun j => (rawPacket j).lift
    free_domain := fun j => (rawPacket j).free_domain
    map := D.map
    map_continuous := D.map_continuous
    input := D.input
    selected := D.selected
    selected_open := D.selected_open
    reference_selected := D.reference_selected
    raw_identity := hidentity
    target_room := D.target_room
    subsequence := D.subsequence
    strictMono := D.strictMono
    hit := D.hit
    retainedFree := D.retainedFree
    recover := D.recover
    free_recovery := hfree
  }⟩

#print axioms RealPacketPolynomial.complex_eval
#print axioms RealPacketPolynomial.terminal_eval
#print axioms RealPacketPolynomial.isReal
#print axioms RealPacketPolynomial.polynomialRealEval_eq
#print axioms atomic_packet_raw_data

end Hilbert16.RawPacketCovers
