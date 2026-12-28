import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteFirstTerm
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistoryExact
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteZeroBase
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The two induction parameters of the prepared exact calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The inner order is the first nonzero homogeneous Taylor order of
the actual leading germ of the distinguished slot.
Source: `05-elimination.tex:687–724,790–816`. -/
def PreparedLeadingOrder (E : PreparedEndpoint later source) (r : ℕ) : Prop :=
  ∃ (nonzero : ¬ (E.slots 0).core.tree.array.IsZero) (g : Space E.n → ℝ)
    (an : AnalyticAt ℝ g E.b),
    0 < r ∧
    (∀ side, ((E.slots 0).core.tree.array side).coeff (first_paired_exponent _ nonzero).choose =
      realCoefficientGerm g an) ∧
    (∀ p < r, ∀ v, iteratedFDeriv ℝ p g E.b (fun _ => v) = 0) ∧
    ∃ v, iteratedFDeriv ℝ r g E.b (fun _ => v) ≠ 0

/-- At a selected exact hit the initial Taylor order follows from that
chart's two normalization rules.
Source: `04-calculus.tex:223–264,561–586`; `05-elimination.tex:687–718`. -/
theorem prepared_leadingOrder (E : PreparedEndpoint later source) (hit : E.chain.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (formed : PreparedFormulaFormation (@later E.m E.n E.k E.b) E.slots E.anchors)
    (nonzero : ¬ (E.slots 0).core.tree.array.IsZero) : ∃ r, PreparedLeadingOrder E r := by
  obtain ⟨r, g, an, positive, coeff, lower, top⟩ :=
    formed.first_term_at_zeros E.chain.ready.1 0 nonzero (E.chain.zero_on_anchors hit rootZero)
  exact ⟨r, nonzero, g, an, positive, coeff, lower, top⟩

/-- The selected next chart is either the result, a strict ordinary
restriction, or a calibrated chart of the same dimension and lower
directional order. The latter two alternatives retain exact root hits.
Source: `05-elimination.tex:623–626,710–729,790–816,1098–1125`. -/
def PreparedExactSuccessor (E : PreparedEndpoint later source) (r : ℕ) : Prop :=
  Nonempty (ExactZeroChart P A) ∨
    (∃ J : PreparedEndpoint later source, J.chain.Through ∧ J.n < E.n) ∨
    ∃ J : PreparedEndpoint later source, J.chain.Through ∧ J.n = E.n ∧
      ∃ s < r, PreparedLeadingOrder J s

/-- Compose exact exits using the ordinary count and then the first
directional order. The classification and successor are read on the
particular exact endpoint at each step.
Source: `05-elimination.tex:618–628,687–729,790–816,1098–1125`. -/
theorem prepared_exact_of_ranked_successors
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (classify : ∀ E : PreparedEndpoint later source, E.chain.Through → E.n ≤ n →
      ¬ (E.slots 0).core.tree.array.IsZero → ∃ r, PreparedLeadingOrder E r)
    (advance : ∀ (E : PreparedEndpoint later source) (r : ℕ), E.chain.Through → E.n ≤ n →
      PreparedLeadingOrder E r → PreparedExactSuccessor E r)
    (E : PreparedEndpoint later source) (through : E.chain.Through) (dimension : E.n ≤ n) :
    Nonempty (ExactZeroChart P A) := by
  suffices all : ∀ d ≤ n, ∀ E : PreparedEndpoint later source, E.n = d →
      E.chain.Through → Nonempty (ExactZeroChart P A) by
    exact all E.n dimension E rfl through
  intro d
  induction d using Nat.strong_induction_on with
  | h d lower =>
    intro limit E dim hit
    have le : E.n ≤ n := dim.le.trans limit
    by_cases vanished : (E.slots 0).core.tree.array.IsZero
    · exact ⟨E.chain.exactChart hit le vanished⟩
    by_cases dz : d = 0
    · exact E.chain.exact_at_zero_dimension hit rootZero (dim.trans dz)
    obtain ⟨r, order⟩ := classify E hit le vanished
    suffices recur : ∀ r (X : PreparedEndpoint later source), X.n = d → X.chain.Through →
        PreparedLeadingOrder X r → Nonempty (ExactZeroChart P A) by
      exact recur r E dim hit order
    intro r
    induction r using Nat.strong_induction_on with
    | h r lowerOrder =>
      intro X dimX hitX current
      rcases advance X r hitX (dimX.le.trans limit) current with
        result | ⟨J, hitJ, smaller⟩ | ⟨J, hitJ, same, s, smaller, next⟩
      · exact result
      · have drop : J.n < d := smaller.trans_eq dimX
        exact lower J.n drop (drop.le.trans limit) J rfl hitJ
      · exact lowerOrder s smaller J (same.trans dimX) hitJ next

#print axioms prepared_leadingOrder
#print axioms prepared_exact_of_ranked_successors

end Hilbert16.CleanRoom.Route
