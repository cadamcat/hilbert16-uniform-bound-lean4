import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.BoundedRecordReadings
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.UnboundedModes
import Hilbert16.CleanRoom.Unit
/-! # The bounded-ratio branch after the calibrated rescaling -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- The inherited mode on the exact clock of a completed prefix. -/
def Mode.onClock (mode : Mode) (s : ℕ → ℕ) (strict : StrictMono s) : Mode :=
  match mode with
  | .zeros => .zeros
  | .visible δ => .visible (alongFloor δ s strict)
  | .coarse δ => .coarse (alongFloor δ s strict)

theorem Segment.samples_hit (C : Segment X I E) (h : C.Hits) (i : Fin (X.d+1)) (a : ℕ) :
    E.samples (C.outputSlot i h.slots) a = X.samples i (C.index a) := by
  change (E.slots (C.outputSlot i h.slots)).value (E.anchors.point a) =
    (X.slots i).value (X.anchors.point (C.index a))
  rw [h.values i _ (E.anchors.admissible a),h.exact_hit]

/-- Every numerical request transfers to the transported slot along
its actual exact-hit clock. -/
theorem asks_onClock (C : Segment X I E) (h : C.Hits) (i : Fin (X.d+1))
    (mode : Mode) (ask : asks X i mode) :
    asks E (C.outputSlot i h.slots) (mode.onClock C.index h.strict) := by
  cases mode with
  | zeros =>
    intro a
    rw [Segment.samples_hit C h i a]
    exact ask _
  | visible δ =>
    obtain ⟨K,hK,vis⟩ := ask.reindex C.index h.strict
    refine ⟨K,hK,?_⟩
    filter_upwards [vis] with a hv
    rw [Segment.samples_hit C h i a]
    exact hv
  | coarse δ =>
    intro K
    filter_upwards [(negligible_reindex ask C.index h.strict) K] with a hv
    rw [Segment.samples_hit C h i a]
    exact hv

/-- A unit whose leading monomial is visible at a given floor
has visible samples at that floor. -/
theorem unit_visible_of_leading (E : Endpoint source) (i : Fin (E.d+1))
    (unit : E.UnitAt i) {δ : NumericalWidth}
    (nz : ¬ (E.slots i).core.tree.array.IsZero)
    (visible : Visible δ (E.leadingSize i nz)) : Visible δ (E.samples i) := by
  obtain ⟨c,hc,lim⟩ := E.unit_quotient i unit nz
  obtain ⟨K,hK,lower⟩ := visible
  have pos : 0 < ‖c‖ / 2 := half_pos (norm_pos_iff.mpr hc)
  refine ⟨K+1,Nat.succ_pos _,?_⟩
  filter_upwards [lower,lim.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hc))),
    δ.tends_zero.eventually (gt_mem_nhds pos)] with a hl hq small
  have monPos : 0 < E.leadingSize i nz a := Real.exp_pos _
  rw [abs_of_pos monPos] at hl
  change ‖((E.samples i a / E.leadingSize i nz a : ℝ) : ℂ)‖ > ‖c‖ / 2 at hq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos monPos] at hq
  have low := (lt_div_iff₀ monPos).mp hq
  calc
    δ.value a ^ (K+1) = δ.value a * δ.value a ^ K := by rw [pow_succ,mul_comm]
    _ ≤ (‖c‖ / 2) * E.leadingSize i nz a :=
      mul_le_mul small.le hl (pow_nonneg (δ.positive a).le _) pos.le
    _ ≤ |E.samples i a| := low.le

/-- The completed calibrated prefix and the leading Taylor reading
needed from the actual bounded-ratio lift. The coarse request retains
visibility of the new leading factor at its inherited floor. -/
structure BoundedPrefix (X : Endpoint source) (i : Fin (X.d+1)) (p : ℕ) (mode : Mode) where
  I : Endpoint source
  E : Endpoint source
  segment : Segment X I E
  recordCount : ℕ
  layout : Layout segment 0 recordCount
  regular : layout.Regular
  dimension : E.n = X.n
  originalOrder : leadingOrder X i p
  originalNonunit : ¬ X.UnitAt i
  originalAsk : asks X i mode
  active : 0 < segment.shape.length
  recordReadings : segment.AddedReadings
  literal : segment.retention.LiteralStart segment.clock
  reading : BoundedTaylorReading E (segment.outputSlot i regular.1.slots) p
  visibleControl : (∃ δ, mode = .visible δ) →
    ∀ order : ℕ, ∃ D : PrefixData I, layout.Controlled D
      (fun a => min 1 |X.samples i (segment.clock a)|) order none
  coarseLeading : ∀ δ, mode = .coarse δ →
    Visible (alongFloor δ segment.index regular.1.strict)
      (E.leadingSize (segment.outputSlot i regular.1.slots) reading.nonzero)

/-- The placement of a bounded transverse calibration on the completed
center, with its actual original-hit layout and Taylor germ. -/
def BoundedPlacement (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i p mode, 1 < p →
    active X i mode p → ∀ Z j l s w θ,
    centerCall X i p mode Z j l s w θ → Visible θ (Z.samples j) →
    boundedRatio Z j l w → Nonempty (BoundedPrefix X i p mode)

/-- Composing a lower-order answer with the fixed calibrated prefix
keeps the original exact-hit clock and all its conditioning receipts. -/
def BoundedComposition (source : RootCertificate P A) : Prop :=
  ∀ (X : Endpoint source) i p mode (B : BoundedPrefix X i p mode),
    answer B.E (B.segment.outputSlot i B.regular.1.slots)
      (mode.onClock B.segment.index B.regular.1.strict) → answer X i mode

/-- A calibrated bounded prefix either gives a unit immediately or
reduces the original request to the smaller directional order. -/
theorem BoundedPrefix.answer {i : Fin (X.d+1)} {p : ℕ} {mode : Mode}
    (B : BoundedPrefix X i p mode) (calculus : Packages.FormulaPacketClosure source)
    (high : 1 < p) (askX : asks X i mode)
    (lower : ∀ q < p, atOrder source X.n q) (compose : BoundedComposition source) : answer X i mode := by
  let slot := B.segment.outputSlot i B.regular.1.slots
  let nextMode := mode.onClock B.segment.index B.regular.1.strict
  have ask := asks_onClock B.segment B.regular.1 i mode askX
  by_cases unit : B.E.UnitAt slot
  · cases mode with
    | zeros =>
      exfalso
      exact B.E.no_unit_of_zero slot ask unit
    | visible δ =>
      change VisibleOutput X i
      apply B.I.reached
      apply B.E.reached
      exact ⟨B.segment,B.recordCount,B.layout,B.regular,unit,B.visibleControl ⟨δ,rfl⟩⟩
    | coarse δ =>
      exfalso
      exact (unit_visible_of_leading B.E slot unit B.reading.nonzero (B.coarseLeading δ rfl)).not_negligible ask
  · rcases B.reading.exit high calculus with impossible | ⟨q,hq,small,ord⟩
    · exact (unit impossible).elim
    have act : InductionCases.active B.E slot nextMode q := by
      refine ⟨ask,hq,ord,unit,?_⟩
      intro δ eq nz
      change mode.onClock B.segment.index B.regular.1.strict = .coarse δ at eq
      cases mode with
      | zeros => cases eq
      | visible δ' => cases eq
      | coarse δ' =>
        change Mode.coarse (alongFloor δ' B.segment.index B.regular.1.strict) = .coarse δ at eq
        obtain rfl := Mode.coarse.inj eq
        exact (B.coarseLeading δ' rfl).not_negligible
    exact compose X i p mode B ((lower q small) B.E B.dimension slot nextMode act)


/-- Once the calibrated prefix with its actual Taylor germ is
available, the bounded branch either exits at a unit or invokes the
smaller-order assertion in the same dimension. -/
theorem bounded_of_placement (origin : RootCertificate P A)
    (placement : BoundedPlacement origin) (compose : BoundedComposition origin.prepared) :
    Bounded origin := by
  intro given X i p mode high activeX Z j l s w θ call visible ratio lower
  obtain ⟨B⟩ := placement given X i p mode high activeX Z j l s w θ call visible ratio
  exact B.answer given.1 high activeX.1 lower compose

#print axioms asks_onClock
#print axioms unit_visible_of_leading
#print axioms BoundedPrefix.answer
#print axioms bounded_of_placement

end Hilbert16.CleanRoom.InductionCases
