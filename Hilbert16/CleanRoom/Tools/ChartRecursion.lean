import Hilbert16.Blueprint.ComplexGerms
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
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonReplay
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactExport
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TaylorReplay
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.CenterKeepsSlices
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FirstTermProof
import Hilbert16.CleanRoom.Tools.ProjectProof
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.RestrictionDescent
import Hilbert16.CleanRoom.Tools.RetestPrimitiveSlice
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SimpleExact
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnitFloorProof
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.ZeroExit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Simultaneous elimination with the visible data of a replay

The induction is the one of the three assertions. In the visible mode it
carries the assertion together with the data by which the recipe is replayed
over a larger flag, and in the exact mode a chart with zero data and exact
hits. The coarse assertion is a parameter. In the two cases with a visible
center the response of the center is given, together with the alternative for
its transverse ratio. The exact zero chart reads only the exact assertion.
Source: `05-elimination.tex:618–708,710–1036,1098–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}

section

variable (origin) (Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop)

/-- The answer in each mode. Source: `05-elimination.tex:618–673`. -/
def chartAnswer (X : Endpoint origin.prepared) (i : Fin (X.d+1)) : Mode → Prop
  | .zeros => ExactChart X i
  | .visible _ => VisibleChart X i
  | .coarse δ => Coarse X i δ

/-- The three simultaneous assertions in one dimension.
Source: `05-elimination.tex:618–673`. -/
def chartAssertion (dim : ℕ) : Prop :=
  ∀ X : Endpoint origin.prepared, X.n = dim → ∀ i : Fin (X.d+1),
    ((∀ a, X.samples i a = 0) → ExactChart X i) ∧
    (∀ δ, Visible δ (X.samples i) → VisibleChart X i) ∧
    (∀ δ, FloorNegligible δ (X.samples i) → Coarse X i δ)

def lowerCharts (d : ℕ) : Prop := ∀ a < d, chartAssertion origin Coarse a

def orderCharts (d r : ℕ) : Prop :=
  ∀ X : Endpoint origin.prepared, X.n = d → ∀ i mode, active X i mode r → chartAnswer origin Coarse X i mode

/-- Order one in the visible mode. Source: `05-elimination.tex:627–635,687–729`. -/
def SimpleVisibleChart : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i δ, active X i (.visible δ) 1 → VisibleChart X i

/-- The visible center with bounded transverse ratio on a subsequence.
Source: `05-elimination.tex:750–816`. -/
def BoundedCharts : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → Visible θ (Z.samples j) →
    ∀ (I E : Endpoint origin.prepared) (C : Segment Z I E) (q : ℕ) (L : Layout C 0 q)
      (response : C.VisibleResponse j L)
      (nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero),
      BoundedRatio C response.regular.1 j l w nz →
      lowerCharts origin Coarse X.n → (∀ p < r, orderCharts origin Coarse X.n p) →
      chartAnswer origin Coarse X i mode

/-- The visible center whose transverse ratio tends to infinity.
Source: `05-elimination.tex:818–834`. -/
def UnboundedCharts : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → Visible θ (Z.samples j) →
    ∀ (I E : Endpoint origin.prepared) (C : Segment Z I E) (q : ℕ) (L : Layout C 0 q)
      (response : C.VisibleResponse j L)
      (nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero),
      UnboundedRatio C response.regular.1 j l w nz →
      lowerCharts origin Coarse X.n → chartAnswer origin Coarse X i mode

/-- The negligible center whose transverse value is visible.
Source: `05-elimination.tex:836–869,984–1015`. -/
def PromoteCharts : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → FloorNegligible θ (Z.samples j) →
    Coarse Z j θ → transverse mode s w θ → lowerCharts origin Coarse X.n → chartAnswer origin Coarse X i mode

/-- The negligible center with negligible transverse value.
Source: `05-elimination.tex:870–1036`. -/
def ThicknessCharts : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → FloorNegligible θ (Z.samples j) →
    Coarse Z j θ → inherited mode s θ → FloorNegligible θ w → lowerCharts origin Coarse X.n →
    chartAnswer origin Coarse X i mode

end

/-- The zero subsequence of the regular coordinate needs only the exact
assertion in smaller dimension. Source: `05-elimination.tex:710–726`. -/
theorem restriction_exact_chart_with_slices (given : available origin) (X : Endpoint origin.prepared) (i : Fin (X.d+1))
    (r : ℕ) (mode : Mode) (high : 1 < r) (run : active X i mode r) (restrict : restrictible X i r mode)
    (low : ∀ a < X.n, ∀ Z : Endpoint origin.prepared, Z.n = a → ∀ j : Fin (Z.d+1),
      (X.history.chain.cutsKeepSlices → Z.history.chain.cutsKeepSlices) →
      (∀ q, Z.samples j q = 0) → ExactChart Z j) : ExactChart X i := by
  obtain ⟨rfl, axisReached⟩ := restrict
  obtain ⟨Tag,m,k,n,d,F,b,slots,anchors,H,z,direction,zeros⟩ := axisReached
  let Y := H.endpoint
  obtain ⟨B,bp,bh,bv,_,_⟩ := axis_segment direction
  have axisKeeps := direction.cutsKeepSlices
  obtain ⟨_,dim,norm,last,_⟩ := direction
  obtain ⟨Tag',m',k',n',d',F',b',slots',anchors',H',D,dp,dh,_,smaller,keeps⟩ :=
    sectionDescent_keepsSlices given.1 Y z r i.val high norm last zeros
  let Z := H'.endpoint
  let C := B.extend D
  have cp : C.Plain := bp
  have ch : C.Hits := bh.extend dh dp
  have less : Z.n < X.n := smaller.trans_eq dim
  let j := C.outputSlot i ch.slots
  have vanish (a : ℕ) : Z.samples j a = 0 := by
    change (Z.slots j).value (Z.anchors.point a) = 0
    rw [ch.values i _ (Z.anchors.admissible a),ch.exact_hit]
    exact run.1 (C.index a)
  exact (low Z.n less Z rfl j (fun cuts => keeps (axisKeeps cuts)) vanish).compose
    C ch less.le (cp.hitsOf ch) i

theorem restriction_exact_chart (given : available origin) (X : Endpoint origin.prepared) (i : Fin (X.d+1))
    (r : ℕ) (mode : Mode) (high : 1 < r) (run : active X i mode r) (restrict : restrictible X i r mode)
    (low : ∀ a < X.n, ∀ Z : Endpoint origin.prepared, Z.n = a → ∀ j : Fin (Z.d+1),
      (∀ q, Z.samples j q = 0) → ExactChart Z j) : ExactChart X i :=
  restriction_exact_chart_with_slices given X i r mode high run restrict
    (fun a ha Z dim j _ zero => low a ha Z dim j zero)

/-- The order-one exact exit. Source: `05-elimination.tex:623–626,687–729`. -/
theorem simple_zero_chart (given : available origin) (X : Endpoint origin.prepared) (i : Fin (X.d+1))
    (run : active X i .zeros 1) : ExactChart X i := by
  apply Reached.elim (simple_zero_segment given.1 X i run)
  rintro Z ⟨C,hits,plain,_,dim,zero⟩
  exact .of_plain C plain hits dim i zero

section

variable {Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop}

/-- Recursion in the directional order at one dimension.
Source: `05-elimination.tex:676–686,710–1036`. -/
theorem solve_order_charts (given : available origin) (single : SimpleVisibleChart origin)
    (thin : SimpleThicknessWith origin Coarse) (bounded : BoundedCharts origin Coarse)
    (large : UnboundedCharts origin Coarse) (promote : PromoteCharts origin Coarse)
    (thick : ThicknessCharts origin Coarse)
    (d : ℕ) (smaller : lowerCharts origin Coarse d) (r : ℕ) : orderCharts origin Coarse d r := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro X dim i mode run
    have low : lowerCharts origin Coarse X.n := dim.symm ▸ smaller
    have pos := run.2.1
    by_cases one : r = 1
    · subst r
      cases mode with
      | zeros => exact simple_zero_chart given X i run
      | visible δ => exact single given X i δ run
      | coarse δ => exact thin given X i δ run
    have high : 1 < r := by omega
    by_cases restrict : restrictible X i r mode
    · obtain ⟨hm,_⟩ := id restrict
      subst hm
      exact restriction_exact_chart given X i r .zeros high run restrict
        (fun a ha Z hZ j hz => (low a ha Z hZ j).1 hz)
    apply Reached.elim (project origin given X i r mode high run restrict)
    rintro Z ⟨j,l,s,w,θ,call⟩
    have previous := low Z.n call.1.1 Z rfl j
    rcases call.2.2 with seen | tiny
    · apply Reached.elim (previous.2.1 θ seen)
      intro I reached
      apply Reached.elim reached
      rintro E ⟨C,q,L,response⟩
      have nz := response.unit.choose
      rcases bounded_or_unbounded C response.regular.1 j l w nz with small | far
      · apply bounded given X i r mode high run Z j l s w θ call seen I E C q L response nz small low
        intro p hp
        rw [dim]
        exact ih p hp
      · exact large given X i r mode high run Z j l s w θ call seen I E C q L response nz far low
    · have output := previous.2.2 θ tiny
      rcases call.2.1 with direct | ⟨inherited,small⟩
      · exact promote given X i r mode high run Z j l s w θ call tiny output direct low
      exact thick given X i r mode high run Z j l s w θ call tiny output inherited small low

/-- Both inductions. Source: `05-elimination.tex:618–708,710–1036`. -/
theorem recursion_of_charts (calculus : Packages.FormulaPacketClosure origin.prepared)
    (replay : ∀ (I J : Endpoint origin.prepared) (p : Retention I.first J), RetestAlong I J p)
    (single : SimpleVisibleChart origin)
    (thin : SimpleThicknessWith origin Coarse) (immediate : ImmediateWith origin Coarse)
    (bounded : BoundedCharts origin Coarse) (large : UnboundedCharts origin Coarse)
    (promote : PromoteCharts origin Coarse) (thick : ThicknessCharts origin Coarse) :
    ∀ d, chartAssertion origin Coarse d := by
  classical
  have given : available origin := ⟨calculus,retests_of_along replay,
    Packages.FormulaPacketClosure.elimination_lift origin calculus,
    Packages.FormulaPacketClosure.elimination_common_domain origin calculus⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d low =>
    intro X dim i
    have finish (mode : Mode) (ask : asks X i mode)
        (nz : ¬ (X.slots i).core.tree.array.IsZero) (nonunit : ¬ X.UnitAt i)
        (live : ∀ δ, mode = .coarse δ → ∀ h, ¬ FloorNegligible δ (X.leadingSize i h)) :
        chartAnswer origin Coarse X i mode := by
      by_cases zero : X.n = 0
      · exact False.elim (nonunit (X.unit_in_dimension_zero i calculus zero nz))
      obtain ⟨r,pos,order⟩ := firstTerm origin.prepared calculus X i nz nonunit
      exact solve_order_charts given single thin bounded large promote thick d low r X dim i mode
        ⟨ask,pos,order,nonunit,live⟩
    refine ⟨fun vanish => ?_,fun δ seen => ?_,fun δ tiny => ?_⟩
    · by_cases zero : (X.slots i).core.tree.array.IsZero
      · exact exactChart_of_zero X i zero
      exact finish .zeros vanish zero (X.no_unit_of_zero i vanish) (by intro δ eq; cases eq)
    · by_cases unit : X.UnitAt i
      · exact visibleChart_of_unit X i unit
      exact finish (.visible δ) seen (X.not_zero_of_visible i seen) unit (by intro δ eq; cases eq)
    · by_cases small : ∀ h, FloorNegligible δ (X.leadingSize i h)
      · exact immediate given X i δ small
      obtain ⟨nz,live⟩ := not_forall.mp small
      refine finish (.coarse δ) tiny nz
        (fun unit => live (unitFloor origin.prepared X i δ unit tiny nz)) ?_
      intro δ' eq h
      cases eq
      exact live

/-- A chart with zero data whose hits are those of the original problem from
some index on gives the exact zero chart, after its anchors are selected from
that index. Source: `05-elimination.tex:41–48,618–626,1098–1125`. -/
theorem exact_zero_of_chart (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (out : ExactChart (StageHistory.start (Origin.initial (source := origin.prepared) positive record)).endpoint 0) :
    Nonempty (ExactZeroChart P A) := by
  apply Reached.elim out
  rintro E ⟨j,f,s,dim,vanished,first,_,_,_,_,_,roots⟩
  obtain ⟨N,tail⟩ := eventually_atTop.mp roots
  obtain rfl : j = 0 := Fin.ext (first rfl)
  have grows : StrictMono (fun a : ℕ => a + N) := fun a b h => Nat.add_lt_add_right h N
  let D := E.selectAnchors (fun a => a + N) grows
  have through : D.history.Through := by
    intro a
    have hit := (tail (a+N) (Nat.le_add_left N a)).1
    have index := (tail (a+N) (Nat.le_add_left N a)).2
    change E.input (E.anchors.point (a+N)) = A.point (E.index (a+N))
    rw [hit,index]
    rfl
  exact ⟨D.exactChart origin through dim vanished⟩

/-- The exact zero chart from the cases of the induction.
Source: `05-elimination.tex:618–1125`. -/
theorem exact_zero_of_chart_cases (positive : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (replay : ∀ (I J : Endpoint origin.prepared) (p : Retention I.first J), RetestAlong I J p)
    (single : SimpleVisibleChart origin)
    (thin : SimpleThicknessWith origin Coarse) (immediate : ImmediateWith origin Coarse)
    (bounded : BoundedCharts origin Coarse) (large : UnboundedCharts origin Coarse)
    (promote : PromoteCharts origin Coarse) (thick : ThicknessCharts origin Coarse) :
    Nonempty (ExactZeroChart P A) := by
  let X := (StageHistory.start (Origin.initial (source := origin.prepared) positive record)).endpoint
  exact exact_zero_of_chart (origin := origin) positive record
    ((recursion_of_charts calculus replay single thin immediate bounded large promote thick X.n X rfl 0).1 zero)

end

#print axioms restriction_exact_chart_with_slices
#print axioms restriction_exact_chart
#print axioms simple_zero_chart
#print axioms recursion_of_charts
#print axioms exact_zero_of_chart
#print axioms exact_zero_of_chart_cases

end Hilbert16.CleanRoom.InductionCases
