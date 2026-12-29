import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
import Hilbert16.Blueprint.Subdivision.LiteralCharts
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

end Hilbert16.RawPacketCovers
