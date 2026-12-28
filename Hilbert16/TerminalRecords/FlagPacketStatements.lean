import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Retest.PrefixSupport
/-!
# Common flag packets: assembly statements

A divergent enlarged terminal graph compiles to one saturated independent
flag carrying actual residual packets, current leading monomials, a positive
sum of squares, and a recoverable original free input. The helpers below
split that compilation into flag construction, per-call routing, finite
expression packets, leading normalization with the scalar sum of squares,
and anchor recovery. Sources: `11-counting.tex:838-879`;
`02-flags.tex:92-188`; `10-terminal.tex:846-946`.
-/

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- Flag data compiled from a divergent graph: one saturated independent
chart, a continuous lift of flag points into the graph domain hitting the
sequence, and a free coordinate readable from the retained tuple whenever
the scalar residual vanishes. -/
structure CompiledFlagData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  point : Space ordinaryCount
  coordinates : RealFlagCoordinates signature ordinaryCount point
  map : Space (ordinaryCount + freeCount) → Space ((a + n + extra) + T.added)
  map_continuous : ContinuousOn map coordinates.domain
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  hit : ∀ q, map (coordinates.reference q) =
    Fin.append (sequence (T.subsequence (subsequence q)))
      (T.graph.branch (sequence (T.subsequence (subsequence q))))
  target_room : ∀ x ∈ coordinates.domain, map x ∈ T.domain
  retainedFree : Fin freeCount
  recover : Space (a + n + extra) → ℝ
  free_recovery : ∀ x ∈ coordinates.domain,
    recover (fun j => map x (Fin.castAdd T.added j)) =
      x (Fin.natAdd ordinaryCount retainedFree)

/-- The divergent coordinates of the enlarged sequence route through the
affine flag construction, logarithm insertion and saturation to one
saturated independent chart with a continuous hit into the graph domain.
Bounded remainders stay ordinary; a large scale keeps a free input
readable from the retained tuple. -/
def FlagConstructionStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence),
    Nonempty (CompiledFlagData T)

/-- Every primitive call is either a bounded-clock ordinary analytic
extension or an actual independent flag input through its canonical
primitive library, on the compiled flag. -/
def CallRoutingStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    (F : CompiledFlagData T) (j : Fin T.callCount),
    Nonempty (TerminalCallFlagInput (T.call j) F.coordinates F.map)

/-- Expression packet data: every residual equation is an actual packet on
the compiled flag, through the finite calculus and the canonical per-call
primitive constructions, with values matching the terminal evaluation. -/
structure ExpressionPacketData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    (F : CompiledFlagData T)
    (input : ∀ j, TerminalCallFlagInput (T.call j) F.coordinates F.map) where
  Tag : Type
  raw : Fin T.equationCount → RealPacketField Tag F.signature F.ordinaryCount F.point
  raw_flag : ∀ j, FieldFlagIdentity (raw j) F.coordinates
  raw_identity : ∀ j x, x ∈ (raw j).core.realDomain →
    (raw j).value x = (T.equation j).eval (F.map x)

/-- Finite terminal expressions compile to actual residual packets: the
induction over expressions through the frozen finite calculus and the
library packet constructions. -/
def ExpressionPacketStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    (F : CompiledFlagData T)
    (input : ∀ j, TerminalCallFlagInput (T.call j) F.coordinates F.map),
    Nonempty (ExpressionPacketData F input)

/-- Normalized residual data: current nonzero exponential factors normalize
the raw packets, with a positive sum-of-squares scalar on one genuine
chart. -/
structure NormalizedResidualData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    (F : CompiledFlagData T)
    (input : ∀ j, TerminalCallFlagInput (T.call j) F.coordinates F.map)
    (P : ExpressionPacketData F input) where
  normalized : Fin T.equationCount →
    RealPacketField P.Tag F.signature F.ordinaryCount F.point
  exponent : Fin T.equationCount → Retest.FlagExponent F.scaleCount
  positive : ∀ j, (normalized j).Positive
  normalized_flag : ∀ j, FieldFlagIdentity (normalized j) F.coordinates
  raw_room : ∀ j, (normalized j).core.realDomain ⊆ (P.raw j).core.realDomain
  normalization : ∀ j x, x ∈ (normalized j).core.realDomain →
    (P.raw j).value x =
      (normalized j).monomial (exponent j) x * (normalized j).value x
  scalar : RealPacketField P.Tag F.signature F.ordinaryCount F.point
  scalar_flag : FieldFlagIdentity scalar F.coordinates
  scalar_positive : scalar.Positive
  scalar_room : ∀ j, scalar.core.realDomain ⊆ (normalized j).core.realDomain
  sum_squares : ∀ x ∈ scalar.core.realDomain,
    scalar.value x = ∑ j, (normalized j).value x ^ 2

/-- Leading shift normalization and the positive sum of squares: nonzero
residuals through the frozen leading-normalization package, formally zero
ones through separation, combined by finite packet algebra. -/
def NormalizationStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    (F : CompiledFlagData T)
    (input : ∀ j, TerminalCallFlagInput (T.call j) F.coordinates F.map)
    (P : ExpressionPacketData F input),
    Nonempty (NormalizedResidualData F input P)

/-- Anchors, rooms and recovery assemble the full common flag packet
system from compiled flags, routed calls, expression packets and the
normalized scalar. -/
def PacketAssemblyStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    (F : CompiledFlagData T)
    (input : ∀ j, TerminalCallFlagInput (T.call j) F.coordinates F.map)
    (P : ExpressionPacketData F input)
    (N : NormalizedResidualData F input P),
    Nonempty (CommonFlagPacketSystem T)

/-- Per-coordinate classification: every finite-dimensional sequence has a
common subsequence on which each coordinate either converges or diverges
in absolute value. The divergent coordinates feed flag scales; the
convergent ones stay ordinary. -/
def CoordinateClassificationStatement : Prop :=
  ∀ {N : ℕ} (Z : ℕ → Space N),
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i : Fin N, (∃ L : ℝ, Tendsto (fun q => Z (σ q) i) atTop (𝓝 L)) ∨
        (Tendsto (fun q => |Z (σ q) i|) atTop atTop)

/-- Pairwise ratio refinement: along one common subsequence, every ratio
of coordinates either converges or diverges in absolute value.
This orders growth rates for flag-scale selection. No divergence is
assumed; divergent coordinates are identified afterwards. -/
def RatioRefinementStatement : Prop :=
  ∀ {N : ℕ} (Z : ℕ → Space N),
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ i j : Fin N,
        (∃ L : ℝ, Tendsto (fun q => Z (τ q) i / Z (τ q) j) atTop (𝓝 L)) ∨
          (Tendsto (fun q => |Z (τ q) i / Z (τ q) j|) atTop atTop)

/-- Rate trichotomy: a convergent ratio either vanishes (strictly slower)
or tends to a nonzero limit (same rate); otherwise the ratio diverges
(strictly faster). This reads off growth order and merge data. -/
def RatioTrichotomyStatement : Prop :=
  ∀ {N : ℕ} (Z : ℕ → Space N),
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ i j : Fin N,
        (Tendsto (fun q => Z (τ q) i / Z (τ q) j) atTop (𝓝 0)) ∨
        (∃ L : ℝ, L ≠ 0 ∧ Tendsto (fun q => Z (τ q) i / Z (τ q) j) atTop (𝓝 L)) ∨
          (Tendsto (fun q => |Z (τ q) i / Z (τ q) j|) atTop atTop)

/-- Rate grouping: divergent coordinates are assigned to representative
scales with convergent ratios; convergent coordinates stay ordinary;
representatives are pairwise strictly separated in rate. -/
def RateGroupingStatement : Prop :=
  ∀ {N : ℕ} (Z : ℕ → Space N),
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (reps : Finset (Fin N)) (assign : Fin N → Fin N),
      (∀ r ∈ reps, Tendsto (fun q => |Z (σ q) r|) atTop atTop) ∧
      (∀ c, (∃ L, Tendsto (fun q => Z (σ q) c) atTop (𝓝 L)) ∨
        (assign c ∈ reps ∧
          ∃ L, Tendsto (fun q => Z (σ q) c / Z (σ q) (assign c)) atTop (𝓝 L))) ∧
      (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ →
        Tendsto (fun q => |Z (σ q) r₁ / Z (σ q) r₂|) atTop atTop ∨
        Tendsto (fun q => |Z (σ q) r₂ / Z (σ q) r₁|) atTop atTop)

/-- Strictly increasing values along a subsequence: an absolute-divergent
coordinate has a subsequence on which both indices and absolute values are
strictly monotone. Distinct reference values keep flag-domain balls and
their affine images disjoint. -/
def IncreasingSubsequenceStatement : Prop :=
  ∀ {N : ℕ} (Z : ℕ → Space N) (c : Fin N),
    Tendsto (fun q => |Z q c|) atTop atTop →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ StrictMono (fun q => |Z (σ q) c|)

/-- All-free single-scale signature: one free node, zero coefficients.
Triangularity holds by `rfl`; the leading-node condition is vacuous since
every node is free. This is the `m = k = 1` flag for one divergent scale. -/
def SingleScaleSignatureStatement : Prop :=
  ∃ F : FlagSignature 1 1, ∀ i, i ∈ Set.range F.freeNode

/-- Single-scale saturated flag: one positive divergent scale `|Z| + 1`
with zero background. Hierarchy and saturation are vacuous for `m = 1`
once every node is free. -/
def SingleScaleFlagSequenceStatement : Prop :=
  ∀ (F : FlagSignature 1 1), (∀ i, i ∈ Set.range F.freeNode) →
    ∀ {N} (Z : ℕ → Space N) (c : Fin N),
      Tendsto (fun q => |Z q c|) atTop atTop →
      ∃ flag : FlagSequence F, Saturated flag ∧
        (∀ q, flag.scale q ⟨0, by omega⟩ = |Z q c| + 1) ∧
        (∀ q, flag.background q = 0)

/-- Single-scale real flag coordinates over no ordinary variables:
identity scales on positive free domain, constant-zero backgrounds,
reference values `|Z| + 1`. -/
def SingleScaleCoordinatesStatement : Prop :=
  ∀ {N} (Z : ℕ → Space N) (c : Fin N),
    Tendsto (fun q => |Z q c|) atTop atTop →
    ∃ (F : FlagSignature 1 1) (b : Space 0) (C : RealFlagCoordinates F 0 b),
      Saturated C.flag ∧
      (∀ q, C.flag.scale q ⟨0, by omega⟩ = |Z q c| + 1) ∧
      (∀ q, C.reference q ⟨0, by omega⟩ = |Z q c| + 1)

/-- Graph points lie in the terminal domain once the sequence is total-zero:
admissibility plus `hzero` puts each appended point in the image of
`G.zeros`, and the `zero_germ` iff forces it into `T.domain`. -/
def GraphPointsInDomainStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence),
    (∀ q, sequence q ∈ G.zeros) →
    ∀ q, Fin.append (sequence (T.subsequence q))
      (T.graph.branch (sequence (T.subsequence q))) ∈ T.domain

/-- Disjoint positive balls around a strictly increasing diverging positive
sequence: radii stay below half the center (balls stay positive) and below
a third of adjacent gaps (balls stay disjoint). Shrinking preserves both,
so later refinements for terminal-domain pullback keep disjointness. -/
def DisjointPositiveBallsStatement : Prop :=
  ∀ (s : ℕ → ℝ), StrictMono s → Tendsto s atTop atTop → (∀ q, 0 < s q) →
    ∃ r : ℕ → ℝ, (∀ q, 0 < r q) ∧ (∀ q, r q < s q / 2) ∧
      ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball (s q₁) (r q₁)) (Metric.ball (s q₂) (r q₂))

/-- Conditional flag construction (`FlagConstructionStatement` with the premise `hzero`):
with total-zero inputs, a divergent graph gives compiled flag data.
Without `hzero` the statement is false. -/
def ConditionalFlagConstructionStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence),
    (∀ q, sequence q ∈ G.zeros) → Nonempty (CompiledFlagData T)

/-- Single-coordinate balls inherit disjointness from the real line:
evaluation at the unique index is 1-Lipschitz (`norm_le_pi_norm`), so a
common point would give a common real value. -/
def Space1BallsDisjointStatement : Prop :=
  ∀ (s : ℕ → ℝ) (r : ℕ → ℝ),
    (∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (s q₁) (r q₁)) (Metric.ball (s q₂) (r q₂))) →
    ∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (fun _ : Fin 1 => s q₁) (r q₁))
        (Metric.ball (fun _ : Fin 1 => s q₂) (r q₂))

/-- Positive terminal-domain radii: openness at each total-zero graph point
gives a ball inside `T.domain`. Shrinking later preserves inclusion. -/
def TerminalDomainRadiiStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence),
    (∀ q, sequence q ∈ G.zeros) →
    ∃ ε : ℕ → ℝ, (∀ q, 0 < ε q) ∧ ∀ q,
      Metric.ball (Fin.append (sequence (T.subsequence q))
        (T.graph.branch (sequence (T.subsequence q)))) (ε q) ⊆ T.domain

/-- Refined radii keep disjointness/positivity while fitting affine images
inside terminal balls: shrinking preserves inclusions, so quarter-minimum
radii compose with terminal radii through any fixed Lipschitz constant. -/
def RefinedRadiiStatement : Prop :=
  ∀ (s : ℕ → ℝ) (r ε : ℕ → ℝ) (L : ℝ), 0 < L →
    (∀ q, 0 < s q) → (∀ q, 0 < r q) →
    (∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (s q₁) (r q₁)) (Metric.ball (s q₂) (r q₂))) →
    (∀ q, 0 < ε q) →
    ∃ ρ : ℕ → ℝ, (∀ q, 0 < ρ q) ∧ (∀ q, ρ q ≤ r q) ∧
      ∀ q, ρ q * L < ε q

/-- Disjoint flag-domain balls in `Space 1` around `s`: union is open,
contains centers, inherits disjointness from the line, and stays positive
since radii are below half the center. -/
def FlagDomainBallsStatement : Prop :=
  ∀ (s : ℕ → ℝ) (r : ℕ → ℝ), StrictMono s → Tendsto s atTop atTop →
    (∀ q, 0 < s q) → (∀ q, 0 < r q) → (∀ q, r q < s q / 2) →
    (∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (s q₁) (r q₁)) (Metric.ball (s q₂) (r q₂))) →
    ∃ (U : Set (Space 1)) (_ : IsOpen U) (center : ℕ → Space 1),
      (∀ q, center q = fun _ => s q) ∧
      (∀ q, Metric.ball (center q) (r q) ⊆ U) ∧
      (∀ q, center q ∈ U) ∧
      (∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball (center q₁) (r q₁))
          (Metric.ball (center q₂) (r q₂))) ∧
      (∀ S ∈ U, 0 < S ⟨0, by omega⟩)

/-- Affine images stay in terminal balls: `c + (x - s) • d` has distance
`‖x - s‖ * ‖d‖` from `c`, so `ρ * ‖d‖ < ε` keeps flag balls inside. -/
def AffineBallImageStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → E) (s : ℕ → ℝ) (d : E) (ρ ε : ℕ → ℝ),
    (∀ q, ρ q * ‖d‖ < ε q) →
    ∀ q, ∀ x : ℝ, x ∈ Metric.ball (s q) (ρ q) →
      c q + (x - s q) • d ∈ Metric.ball (c q) (ε q)

/-- Diverging distinct points admit disjoint balls: far points stay beyond
distance one by reverse-triangle, close points are finitely many, so the
minimum distance to others is positive; third fractions stay disjoint. -/
def TargetSeparationStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ → E),
    Tendsto (fun q => ‖c q‖) atTop atTop →
    (∀ q₁ q₂, q₁ ≠ q₂ → c q₁ ≠ c q₂) →
    ∃ δ : ℕ → ℝ, (∀ q, 0 < δ q) ∧
      ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball (c q₁) (δ q₁)) (Metric.ball (c q₂) (δ q₂))

/-- Shrinking preserves disjointness: smaller balls are subsets, and subsets
of disjoint sets stay disjoint. Used to pass from quarter-minimum radii to
refined radii fitting terminal balls. -/
def ShrunkenDisjointBallsStatement : Prop :=
  ∀ {α : Type} [PseudoMetricSpace α] (s : ℕ → α) (r ρ : ℕ → ℝ),
    (∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (s q₁) (r q₁)) (Metric.ball (s q₂) (r q₂))) →
    (∀ q, ρ q ≤ r q) →
    ∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (s q₁) (ρ q₁)) (Metric.ball (s q₂) (ρ q₂))

/-- Disconnected single-scale coordinates: same flag/scale/background formulas
as the connected version, but free domain is the disjoint union `U` from
flag-domain balls, so later affine maps can stay inside terminal domains with
disjoint images for recovery. -/
def DisconnectedCoordinatesStatement : Prop :=
  ∀ {N} (Z : ℕ → Space N) (c : Fin N),
    Tendsto (fun q => |Z q c|) atTop atTop →
    ∃ (F : FlagSignature 1 1) (b : Space 0) (C : RealFlagCoordinates F 0 b)
      (σ : ℕ → ℕ) (_ : StrictMono σ) (s : ℕ → ℝ) (r : ℕ → ℝ)
      (U : Set (Space 1)),
      StrictMono s ∧ Tendsto s atTop atTop ∧ (∀ q, 0 < s q) ∧
      (∀ q, s q = |Z (σ q) c| + 1) ∧
      (∀ q, 0 < r q) ∧ (∀ q, r q < s q / 2) ∧
      (∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball (s q₁) (r q₁)) (Metric.ball (s q₂) (r q₂))) ∧
      IsOpen U ∧ C.freeDomain = U ∧ (∀ q, C.reference q ∈ U) ∧
      (∀ q, C.reference q ⟨0, by omega⟩ = s q) ∧
      Saturated C.flag

/-- Old-projection separation along a shared subsequence: when one old
coordinate diverges in absolute value with strictly monotone absolute
values, the old points have diverging norms and are distinct, so they
admit disjoint balls. Used to keep affine old-images disjoint for
recovery when the divergent enlarged coordinate lies in the old block. -/
def OldSeparationStatement : Prop :=
  ∀ {Nold : ℕ} (O : ℕ → Space Nold) (j0 : Fin Nold) (σ : ℕ → ℕ),
    StrictMono σ →
    Tendsto (fun q => |O (σ q) j0|) atTop atTop →
    StrictMono (fun q => |O (σ q) j0|) →
    ∃ δ : ℕ → ℝ, (∀ q, 0 < δ q) ∧
      ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball ((O ∘ σ) q₁) (δ q₁))
          (Metric.ball ((O ∘ σ) q₂) (δ q₂))

/-- Old-divergent conditional flag data: when the divergent enlarged
coordinate lies in the old block, the shared-subsequence flag, terminal
radii and old separation assemble to compiled flag data. The affine maps
shift along the constant-one diagonal, so old-images stay inside old
separation balls and the free coordinate recovers linearly after
identifying the unique ball. -/
def ConditionalOldDivergentStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence),
    (∀ q, sequence q ∈ G.zeros) →
    ∀ (j0 : Fin (a + n + extra)),
      T.coordinate = Fin.castAdd T.added j0 →
      Nonempty (CompiledFlagData T)

/-- Flag-ball transfer from `Space 1` to the line: evaluation at the sole
coordinate is 1-Lipschitz, so membership in a flag ball gives membership
of the free value in the corresponding real ball. Feeds affine map images
(`affineBallImage_proof`) from flag-domain points. -/
def Space1BallTransferStatement : Prop :=
  ∀ (s : ℕ → ℝ) (ρ : ℕ → ℝ) (center : ℕ → Space 1),
    (∀ q, center q = fun _ => s q) →
    ∀ q (x : Space 1), x ∈ Metric.ball (center q) (ρ q) →
      (x ⟨0, by omega⟩) ∈ Metric.ball (s q) (ρ q)

/-- Unique ball index from disjointness: a point in two balls forces equal
indices. Pins the `Classical.choose` ball for affine `map`/`recover`
definitions on flag balls and old separation balls. -/
def DisjointBallUniqueStatement : Prop :=
  ∀ {α : Type} [PseudoMetricSpace α] (c : ℕ → α) (ρ : ℕ → ℝ),
    (∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (c q₁) (ρ q₁)) (Metric.ball (c q₂) (ρ q₂))) →
    ∀ (x : α) (q q' : ℕ), x ∈ Metric.ball (c q) (ρ q) →
      x ∈ Metric.ball (c q') (ρ q') → q = q'

/-- Continuity over a countable open cover: a function agreeing with a
continuous function on each member is continuous on the union. Applies the
affine pieces of `map` on the disjoint flag balls covering the free
domain. -/
def OpenCoverContinuityStatement : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : ℕ → Set X), (∀ q, IsOpen (U q)) →
    ∀ (f : X → Y) (g : ℕ → X → Y),
      (∀ q, Continuous (g q)) →
      (∀ q, ∀ y ∈ U q, f y = g q y) →
      ContinuousOn f (⋃ q, U q)

/-- Unbounded old projections admit a subsequence with diverging norms:
large values occur at arbitrarily large indices (a finite head has a
maximum, so some tail value exceeds any bound), and a greedy recursion
picks increasing indices with growing norms. Feeds old separation in the
branch-divergent subcase with unbounded old part. -/
def UnboundedNormSubsequenceStatement : Prop :=
  ∀ {Nold : ℕ} (O : ℕ → Space Nold),
    (∀ B : ℝ, ∃ q, B ≤ ‖O q‖) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun q => ‖O (σ q)‖) atTop atTop

/-- Unbounded-old separation along a shared subsequence: successive maxima
of the diverging norms give strictly monotone norms (hence distinct
points), so target separation applies. Supplies disjoint old balls for
recovery in the branch-divergent subcase with unbounded old part. -/
def UnboundedOldSeparationStatement : Prop :=
  ∀ {Nold : ℕ} (O : ℕ → Space Nold),
    (∀ B : ℝ, ∃ q, B ≤ ‖O q‖) →
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (δ : ℕ → ℝ), (∀ q, 0 < δ q) ∧
      ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball ((O ∘ σ) q₁) (δ q₁))
          (Metric.ball ((O ∘ σ) q₂) (δ q₂))

/-- Bounded old projections admit a convergent subsequence
(Bolzano–Weierstrass in finite dimension). Starts the bounded-old branch
of the branch-divergent subcase; later thinning removes repetitions and
the limit before separating. -/
def BoundedConvergentSubsequenceStatement : Prop :=
  ∀ {Nold : ℕ} (O : ℕ → Space Nold),
    (∃ B, ∀ q, ‖O q‖ ≤ B) →
    ∃ (τ : ℕ → ℕ) (_ : StrictMono τ) (L : Space Nold),
      Tendsto (O ∘ τ) atTop (𝓝 L)

/-- An injective sequence admits a subsequence avoiding any given point:
a value taken at most once is dropped by shifting past its (possible)
single occurrence. Applied to convergent old parts (injective via full
strict monotonicity) to keep the limit out of all separation balls. -/
def AvoidLimitSubsequenceStatement : Prop :=
  ∀ {N : ℕ} (Y : ℕ → Space N) (L : Space N),
    Function.Injective Y →
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ q, Y (τ q) ≠ L

/-- Convergent distinct points avoiding the limit admit disjoint balls:
each point keeps a positive minimum distance (a finite head gives a
minimum, the tail stays beyond half the distance to the limit), and
third fractions stay disjoint. Supplies old balls for recovery in the
bounded-old branch. -/
def ConvergentSeparationStatement : Prop :=
  ∀ {N : ℕ} (c : ℕ → Space N) (L : Space N),
    Tendsto c atTop (𝓝 L) →
    (∀ q, c q ≠ L) →
    (∀ q₁ q₂, q₁ ≠ q₂ → c q₁ ≠ c q₂) →
    ∃ δ : ℕ → ℝ, (∀ q, 0 < δ q) ∧
      ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball (c q₁) (δ q₁)) (Metric.ball (c q₂) (δ q₂))

/-- Bounded-old route combination: an injective convergent old part gives,
after limit avoidance, a subsequence with disjoint old balls. The
convergence persists along the avoiding subsequence, distinctness comes
from injectivity, and convergent separation applies. -/
def BranchBoundedRouteStatement : Prop :=
  ∀ {Nold : ℕ} (O : ℕ → Space Nold) (L : Space Nold) (τc : ℕ → ℕ),
    StrictMono τc →
    Tendsto (O ∘ τc) atTop (𝓝 L) →
    Function.Injective (O ∘ τc) →
    ∃ (τ : ℕ → ℕ) (_ : StrictMono τ) (δ : ℕ → ℝ), (∀ q, 0 < δ q) ∧
      ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball ((O ∘ τ) q₁) (δ q₁))
          (Metric.ball ((O ∘ τ) q₂) (δ q₂))

/-- Branch-divergent conditional flag data: when the divergent enlarged
coordinate lies in the added block, the flag follows full divergence.
Old projections split into unbounded (norm separation) and bounded
(convergent subsequence, injectivity via full strict monotonicity,
avoidance, convergent separation) routes; the shared tail assembles
compiled flag data exactly as in the old-divergent case. -/
def ConditionalBranchDivergentStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence),
    (∀ q, sequence q ∈ G.zeros) →
    ∀ (j1 : Fin T.added),
      T.coordinate = Fin.natAdd (a + n + extra) j1 →
      Nonempty (CompiledFlagData T)

/-- A saturated flag persists along a tail shift: scales, backgrounds and
all height comparisons reindex; eventual properties by cofinality and
limits by composition. Lets anchor domains drop finitely many bad
reference points while keeping saturation. -/
def ShiftedFlagStatement : Prop :=
  ∀ {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F),
    Saturated A →
    ∀ (N₀ : ℕ),
    ∃ B : FlagSequence F, Saturated B ∧
      (∀ q, B.scale q = A.scale (q + N₀)) ∧
      (∀ q, B.background q = A.background (q + N₀)) ∧
      B.backgroundLimit = A.backgroundLimit

/-- Shifted flag coordinates with full scalar coverage: keeping the same
ordinary/free domains, scales and backgrounds, but referencing a tail of
the flag sequence past all bad anchor indices, with a saturated shifted
flag. Lets packet anchors attain every reference point. -/
def ShiftedCoordinatesStatement : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    (F : CompiledFlagData T)
    (input : ∀ j, TerminalCallFlagInput (T.call j) F.coordinates F.map)
    (P : ExpressionPacketData F input)
    (N : NormalizedResidualData F input P),
    ∃ (C' : RealFlagCoordinates F.signature F.ordinaryCount F.point)
      (sub : ℕ → ℕ), StrictMono sub ∧
      C'.ordinaryDomain = F.coordinates.ordinaryDomain ∧
      C'.freeDomain = F.coordinates.freeDomain ∧
      C'.scale = F.coordinates.scale ∧
      C'.background = F.coordinates.background ∧
      C'.backgroundBound = F.coordinates.backgroundBound ∧
      (∀ q, C'.reference q = F.coordinates.reference (sub q)) ∧
      (∀ q, C'.reference q ∈ N.scalar.core.realDomain) ∧
      Saturated C'.flag ∧
      (∀ q i, C'.flag.scale q i = F.coordinates.flag.scale (sub q) i) ∧
      (∀ q i, C'.flag.background q i = F.coordinates.flag.background (sub q) i)

end Hilbert16.TerminalRecords
