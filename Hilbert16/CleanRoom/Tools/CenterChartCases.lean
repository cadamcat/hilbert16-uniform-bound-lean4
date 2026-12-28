import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.BoundedPlacedPrefix
import Hilbert16.CleanRoom.Tools.ChartRecursion
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.MatchedStructuralDimensions
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Unit
/-! # The two cases with a visible center

With bounded transverse ratio the lifted center recipe is a completed prefix.
At its end the ordinary dimension or the directional order has decreased, and
the answer there is composed with the prefix. With unbounded ratio the
transverse value is promoted and the scalar is a unit after the lift. The
statements which these reductions use are named here with their sources.
Source: `05-elimination.tex:710–834,1016–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The rescaled center recipe at its exact hits. The leading coefficient of
the scalar is read as the Taylor polynomial of the source.
Source: `05-elimination.tex:750–803`. -/
structure BoundedChartPrefix {source : RootCertificate P A} (X : Endpoint source) (i : Fin (X.d+1)) (p : ℕ)
    (mode : Mode) where
  I : Endpoint source
  E : Endpoint source
  segment : Segment X I E
  recordCount : ℕ
  layout : Layout segment 0 recordCount
  regular : layout.Regular
  active : 0 < segment.shape.length
  reading : BoundedTaylorReading E (segment.outputSlot i regular.1.slots) p
  roots : E.HitsOf X segment.input segment.index
  keepsSlices : X.history.chain.cutsKeepSlices → E.history.chain.cutsKeepSlices
  visible : (∃ δ, mode = .visible δ) → segment.VisiblePrefix i layout

section leaves

variable (origin : RootCertificate P A)

/-- A completed prefix followed by a visible chart is a visible chart.
Source: `05-elimination.tex:69–98,233–261,413–435,793–816,1022–1036`. -/
def VisibleChartComposition : Prop :=
  available origin → ∀ {X I E : Endpoint origin.prepared} (i : Fin (X.d+1)) {r : ℕ} (C : Segment X I E)
    (L : Layout C 0 r) (ready : C.VisiblePrefix i L), 0 < C.shape.length →
    (∀ᶠ a in atTop, X.samples i a ≠ 0) → Tendsto (X.samples i) atTop (𝓝 0) →
    VisibleChart E (C.outputSlot i ready.regular.1.slots) → VisibleChart X i

/-- The visible output when the transverse value dominates the center scale.
Source: `05-elimination.tex:233–261,383–401,818–834`. -/
def UnboundedVisible : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.visible δ) r → ∀ Z j l s w θ,
    centerCall X i r (.visible δ) Z j l s w θ → Visible θ (Z.samples j) →
    ∀ (I E : Endpoint origin.prepared) (C : Segment Z I E) (q : ℕ) (L : Layout C 0 q)
      (response : C.VisibleResponse j L)
      (nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero),
      UnboundedRatio C response.regular.1 j l w nz → VisibleChart X i

/-- The lift of the visible center at a bounded transverse ratio, in the exact
and in the visible mode. Source: `05-elimination.tex:233–261,383–401,750–803`. -/
def BoundedChartPlacement : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → (∀ δ, mode ≠ .coarse δ) → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → Visible θ (Z.samples j) →
    ∀ (I E : Endpoint origin.prepared) (C : Segment Z I E) (q : ℕ) (L : Layout C 0 q)
      (response : C.VisibleResponse j L)
      (nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero),
      BoundedRatio C response.regular.1 j l w nz → Nonempty (BoundedChartPrefix X i r mode)

variable (Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop)

/-- The coarse mode of the bounded case.
Source: `05-elimination.tex:653–673,793–816`. -/
def BoundedCoarse : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.coarse δ) r → ∀ Z j l s w θ,
    centerCall X i r (.coarse δ) Z j l s w θ → Visible θ (Z.samples j) →
    ∀ (I E : Endpoint origin.prepared) (C : Segment Z I E) (q : ℕ) (L : Layout C 0 q)
      (response : C.VisibleResponse j L)
      (nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero),
      BoundedRatio C response.regular.1 j l w nz → lowerCharts origin Coarse X.n →
      (∀ p < r, orderCharts origin Coarse X.n p) → Coarse X i δ

/-- The bounded coarse mode uses the coarse answers at smaller dimension or
smaller directional order. Source: `05-elimination.tex:793–816`. -/
def BoundedCoarseFromCoarse : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.coarse δ) r → ∀ Z j l s w θ,
    centerCall X i r (.coarse δ) Z j l s w θ → Visible θ (Z.samples j) →
    ∀ (I E : Endpoint origin.prepared) (C : Segment Z I E) (q : ℕ) (L : Layout C 0 q)
      (response : C.VisibleResponse j L)
      (nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero),
      BoundedRatio C response.regular.1 j l w nz →
      (∀ a < X.n, ∀ D : Endpoint origin.prepared, D.n = a → ∀ e f,
        FloorNegligible f (D.samples e) → Coarse D e f) →
      (∀ p < r, ∀ D : Endpoint origin.prepared, D.n = X.n → ∀ e f,
        active D e (.coarse f) p → Coarse D e f) →
      Coarse X i δ

/-- A leading monomial which is negligible on a subsequence is the immediate
coarse exit. Source: `05-elimination.tex:41–48,687–708`. -/
def SelectedLeadingWith : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (t : ℕ → ℕ) (ht : StrictMono t), 0 < t 0 →
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      FloorNegligible (alongFloor δ t ht) (X.leadingSize i nz ∘ t)) → Coarse X i δ

end leaves

variable {origin : RootCertificate P A}
  {Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop}

theorem BoundedCoarseFromCoarse.toBoundedCoarse (h : BoundedCoarseFromCoarse origin Coarse) :
    BoundedCoarse origin Coarse := by
  intro given X i r δ high run Z j l s w θ call seen I E C q L response nz small low smaller
  exact h given X i r δ high run Z j l s w θ call seen I E C q L response nz small
    (fun a ha D dim e f tiny => (low a ha D dim e).2.2 f tiny)
    (fun p hp D dim e f act => smaller p hp D dim e (.coarse f) act)

/-- The answer at the end of the prefix comes from the smaller dimension or
from the smaller directional order, unless the scalar is a unit there.
Source: `05-elimination.tex:785–803,1016–1021`. -/
theorem BoundedChartPrefix.finish_of_answers {X : Endpoint origin.prepared} {i : Fin (X.d+1)} {r : ℕ} {mode : Mode}
    (B : BoundedChartPrefix X i r mode) (given : available origin) (compose : VisibleChartComposition origin)
    (high : 1 < r) (run : InductionCases.active X i mode r) (noFloor : ∀ δ, mode ≠ .coarse δ)
    (low : B.E.n < X.n → ∀ j next, asks B.E j next → chartAnswer origin Coarse B.E j next)
    (smaller : ∀ q < r, B.E.n = X.n → ∀ j next, InductionCases.active B.E j next q → chartAnswer origin Coarse B.E j next) :
    chartAnswer origin Coarse X i mode := by
  let slot := B.segment.outputSlot i B.regular.1.slots
  let next := mode.onClock B.segment.index B.regular.1.strict
  have ask : asks B.E slot next := asks_onClock B.segment B.regular.1 i mode run.1
  have join (h : chartAnswer origin Coarse B.E slot next) : chartAnswer origin Coarse X i mode := by
    cases mode with
    | zeros => exact ExactChart.compose B.segment B.regular.1 B.layout.ordinary_dimension_le.1 B.roots i h
    | visible δ =>
      have positive : ∀ᶠ a in atTop, X.samples i a ≠ 0 := by
        obtain ⟨K,_,bound⟩ := run.1
        exact bound.mono fun a ha => abs_pos.mp ((pow_pos (δ.positive a) K).trans_le ha)
      exact compose given i B.segment B.layout (B.visible ⟨δ,rfl⟩) B.active positive
        (leadingOrder.samples_tends_zero run.2.2.1 run.2.1 given.1) h
    | coarse δ => exact (noFloor δ rfl).elim
  rcases B.layout.ordinary_dimension_le.1.lt_or_eq with less | dim
  · exact join (low less slot next ask)
  by_cases unit : B.E.UnitAt slot
  · cases mode with
    | zeros => exact (B.E.no_unit_of_zero slot ask unit).elim
    | visible δ =>
      show VisibleChart X i
      apply B.I.reached
      apply B.E.reached
      exact ⟨B.segment,B.recordCount,B.layout,{ toVisiblePrefix := B.visible ⟨δ,rfl⟩, unit := unit }⟩
    | coarse δ => exact (noFloor δ rfl).elim
  · rcases B.reading.exit high given.1 with impossible | ⟨q,hq,small,ord⟩
    · exact (unit impossible).elim
    refine join (smaller q small dim slot next ⟨ask,hq,ord,unit,?_⟩)
    intro δ eq
    cases mode with
    | zeros => simp only [next,Mode.onClock,reduceCtorEq] at eq
    | visible δ' => simp only [next,Mode.onClock,reduceCtorEq] at eq
    | coarse δ' => exact (noFloor δ' rfl).elim

theorem BoundedChartPrefix.finish {X : Endpoint origin.prepared} {i : Fin (X.d+1)} {r : ℕ} {mode : Mode}
    (B : BoundedChartPrefix X i r mode) (given : available origin) (compose : VisibleChartComposition origin)
    (high : 1 < r) (run : InductionCases.active X i mode r) (noFloor : ∀ δ, mode ≠ .coarse δ)
    (low : lowerCharts origin Coarse X.n) (smaller : ∀ p < r, orderCharts origin Coarse X.n p) :
    chartAnswer origin Coarse X i mode := by
  refine B.finish_of_answers given compose high run noFloor ?_ (fun p hp dim => smaller p hp B.E dim)
  intro less j next ask
  have previous := low B.E.n less B.E rfl j
  cases next with
  | zeros => exact previous.1 ask
  | visible δ => exact previous.2.1 δ ask
  | coarse δ => exact previous.2.2 δ ask

/-- The bounded case. Source: `05-elimination.tex:750–816`. -/
theorem bounded_charts_of_leaves (placement : BoundedChartPlacement origin)
    (compose : VisibleChartComposition origin) (coarse : BoundedCoarse origin Coarse) :
    BoundedCharts origin Coarse := by
  intro given X i r mode high run Z j l s w θ call seen I E C q L response nz small low smaller
  by_cases floor : ∃ δ, mode = .coarse δ
  · obtain ⟨δ,rfl⟩ := floor
    exact coarse given X i r δ high run Z j l s w θ call seen I E C q L response nz small low smaller
  · have noFloor : ∀ δ, mode ≠ .coarse δ := fun δ eq => floor ⟨δ,eq⟩
    obtain ⟨B⟩ := placement given X i r mode high run noFloor Z j l s w θ call seen I E C q L response nz small
    exact B.finish given compose high run noFloor low smaller

/-- The unbounded case. Source: `05-elimination.tex:818–834`. -/
theorem unbounded_charts_of_leaves (visible : UnboundedVisible origin)
    (leading : SelectedLeadingWith origin Coarse) : UnboundedCharts origin Coarse := by
  intro given X i r mode high run Z j l s w θ call seen I E C q L response nz far _
  cases mode with
  | zeros => exact (unbounded_response_not_zero high run.1 call seen response.regular.1 response.unit far).elim
  | visible δ => exact visible given X i r δ high run Z j l s w θ call seen I E C q L response nz far
  | coarse δ =>
    obtain ⟨t,ht,positive,small⟩ :=
      unbounded_response_leading high run.1 call seen response.regular.1 response.unit far
    exact leading given X i δ t ht positive small

/-- The exact zero chart from the statements of the two cases with a visible
center and the remaining cases. Source: `05-elimination.tex:618–1125`. -/
theorem exact_zero_of_center_leaves (positive : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (replay : ∀ (I J : Endpoint origin.prepared) (p : Retention I.first J), RetestAlong I J p)
    (compose : VisibleChartComposition origin) (far : UnboundedVisible origin)
    (placement : BoundedChartPlacement origin) (single : SimpleVisibleChart origin)
    (coarse : BoundedCoarse origin Coarse) (leading : SelectedLeadingWith origin Coarse)
    (thin : SimpleThicknessWith origin Coarse) (immediate : ImmediateWith origin Coarse)
    (promote : PromoteCharts origin Coarse) (thick : ThicknessCharts origin Coarse) :
    Nonempty (ExactZeroChart P A) :=
  exact_zero_of_chart_cases positive record zero calculus replay single thin immediate
    (bounded_charts_of_leaves placement compose coarse) (unbounded_charts_of_leaves far leading) promote thick

#print axioms BoundedChartPrefix.finish
#print axioms BoundedChartPrefix.finish_of_answers
#print axioms bounded_charts_of_leaves
#print axioms unbounded_charts_of_leaves
#print axioms exact_zero_of_center_leaves

end Hilbert16.CleanRoom.InductionCases
