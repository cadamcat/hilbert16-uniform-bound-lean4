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
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonReplay
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactExport
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityPrefix
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TaylorReplay
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.ExactZeroOfCases
import Hilbert16.CleanRoom.Tools.FirstTermProof
import Hilbert16.CleanRoom.Tools.ProjectProof
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
import Hilbert16.CleanRoom.Tools.RestrictionCofinalReplay
import Hilbert16.CleanRoom.Tools.RestrictionDescent
import Hilbert16.CleanRoom.Tools.RetestPrimitiveSlice
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SimpleExact
import Hilbert16.CleanRoom.Tools.SimpleVisible
import Hilbert16.CleanRoom.Tools.UnitFloorProof
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.ZeroExit
/-! # Simultaneous elimination with a prescribed coarse assertion

The exact and visible assertions are those of the recursion. The
coarse assertion is a parameter, and each case which concludes it is
a hypothesis. A center case may use the whole assertion in smaller
dimension. The exact zero chart reads only the exact assertion at the
initial scalar, and the restriction case only the exact assertion in
smaller dimension.
Source: `05-elimination.tex:618–708,710–1036,1098–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}

/-- The exact assertion in every smaller dimension. -/
def lowerExact (source : RootCertificate P A) (d : ℕ) : Prop :=
  ∀ a < d, ∀ Z : Endpoint source, Z.n = a → ∀ j : Fin (Z.d+1),
    (∀ q, Z.samples j q = 0) → ExactOutput Z j

/-- The zero subsequence of the regular coordinate needs only the
exact assertion in smaller dimension. Source: `05-elimination.tex:710–726`. -/
def RestrictionExact (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → restrictible X i r mode → lowerExact origin.prepared X.n → ExactOutput X i

theorem restriction_exact (origin : RootCertificate P A) : RestrictionExact origin := by
  intro given X i r mode high run restrict low
  obtain ⟨rfl, axisReached⟩ := restrict
  obtain ⟨Tag,m,k,n,d,F,b,slots,anchors,H,z,direction,zeros⟩ := axisReached
  let Y := H.endpoint
  obtain ⟨B,bp,bh,bv,active,structuralB⟩ := axis_segment direction
  obtain ⟨_,dim,norm,last,_⟩ := direction
  obtain ⟨Tag',m',k',n',d',F',b',slots',anchors',H',D,dp,dh,structuralD,smaller⟩ :=
    sectionDescent given.1 Y z r i.val high norm last zeros
  let Z := H'.endpoint
  let C := B.extend D
  have cp : C.Plain := bp
  have ch : C.Hits := bh.extend dh dp
  have struct : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    rcases List.mem_append.mp hc with own | rest
    · exact structuralB c own
    · obtain ⟨c',mem,rfl⟩ := List.mem_map.mp rest
      exact (structuralD c' mem).cast _ _
  have act : 0 < C.shape.length := by
    change 0 < ((B.changes ++ D.changes.map
      (Change.cast B.sameFlag.symm B.sameFree.symm)).filterMap Change.shape).length
    rw [List.filterMap_append,List.length_append]
    exact Nat.add_pos_left active _
  have less : Z.n < X.n := smaller.trans_eq dim
  let j := C.outputSlot i ch.slots
  have vanish (a : ℕ) : Z.samples j a = 0 := by
    change (Z.slots j).value (Z.anchors.point a) = 0
    rw [ch.values i _ (Z.anchors.admissible a),ch.exact_hit]
    exact run.1 (C.index a)
  have lowerOutput := low Z.n less Z rfl j vanish
  obtain ⟨Tag₁,m₁,k₁,n₁,d₁,F₁,b₁,Y₁,A₁,H₁,
    Tag₂,m₂,k₂,n₂,d₂,F₂,b₂,Y₂,A₂,H₂,S,sh,sv,dim',zero,through,literal⟩ := lowerOutput
  exact exact_restriction_of_changes (restrictionChangesReplay origin.prepared) C S cp ch struct act
    sh literal sv less.le dim' i zero through

section

variable (origin) (Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop)

/-- The answer in each mode, with the prescribed coarse assertion. -/
def answerWith (X : Endpoint origin.prepared) (i : Fin (X.d+1)) : Mode → Prop
  | .zeros => ExactOutput X i
  | .visible _ => VisibleOutput X i
  | .coarse δ => Coarse X i δ

/-- The three simultaneous assertions in one dimension.
Source: `05-elimination.tex:618–673`. -/
def assertionWith (dim : ℕ) : Prop :=
  ∀ X : Endpoint origin.prepared, X.n = dim → ∀ i : Fin (X.d+1),
    ((∀ a, X.samples i a = 0) → ExactOutput X i) ∧
    (∀ δ, Visible δ (X.samples i) → VisibleOutput X i) ∧
    (∀ δ, FloorNegligible δ (X.samples i) → Coarse X i δ)

def lowerWith (d : ℕ) : Prop := ∀ a < d, assertionWith origin Coarse a

def atOrderWith (d r : ℕ) : Prop :=
  ∀ X : Endpoint origin.prepared, X.n = d → ∀ i mode, active X i mode r → answerWith origin Coarse X i mode

/-- Order one in the coarse mode. Source: `05-elimination.tex:682–685,723–728`. -/
def SimpleThicknessWith : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i δ,
    active X i (.coarse δ) 1 → Coarse X i δ

/-- A negligible leading monomial needs no new coordinate.
Source: `05-elimination.tex:687–708`. -/
def ImmediateWith : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) (i : Fin (X.d+1)) (δ : NumericalWidth),
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero, FloorNegligible δ (X.leadingSize i nz)) →
    Coarse X i δ

/-- Source: `05-elimination.tex:750–816,1016–1036`. -/
def BoundedWith : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → Visible θ (Z.samples j) →
    boundedRatio Z j l w → lowerWith origin Coarse X.n →
    (∀ p < r, atOrderWith origin Coarse X.n p) → answerWith origin Coarse X i mode

/-- Source: `05-elimination.tex:818–834`. -/
def UnboundedWith : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → Visible θ (Z.samples j) →
    VisibleOutput Z j → ¬ boundedRatio Z j l w → lowerWith origin Coarse X.n → answerWith origin Coarse X i mode

/-- Source: `05-elimination.tex:836–869,984–1015`. -/
def PromoteWith : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → FloorNegligible θ (Z.samples j) →
    Coarse Z j θ → transverse mode s w θ → lowerWith origin Coarse X.n → answerWith origin Coarse X i mode

/-- Source: `05-elimination.tex:870–1036`. -/
def ThicknessWith : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → FloorNegligible θ (Z.samples j) →
    Coarse Z j θ → inherited mode s θ → FloorNegligible θ w → lowerWith origin Coarse X.n →
    answerWith origin Coarse X i mode

variable {origin} {Coarse}

theorem solve_order_with (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (given : available origin)
    (thin : SimpleThicknessWith origin Coarse) (bounded : BoundedWith origin Coarse)
    (large : UnboundedWith origin Coarse) (promote : PromoteWith origin Coarse) (thick : ThicknessWith origin Coarse)
    (replay : ∀ (I J : Endpoint origin.prepared) (p : Retention I.first J), RetestAlong I J p)
    (d : ℕ) (smaller : lowerWith origin Coarse d) (r : ℕ) : atOrderWith origin Coarse d r := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro X dim i mode run
    have low : lowerWith origin Coarse X.n := dim.symm ▸ smaller
    have pos := run.2.1
    by_cases one : r = 1
    · subst r
      cases mode with
      | zeros => exact simple_zero origin given X i run
      | visible δ => exact simple_visible_of_retests record recorded replay given X i δ run
      | coarse δ => exact thin given X i δ run
    have high : 1 < r := by omega
    by_cases restrict : restrictible X i r mode
    · obtain ⟨hm,_⟩ := id restrict
      subst hm
      exact restriction_exact origin given X i r .zeros high run restrict
        (fun a ha Z hZ j hz => (low a ha Z hZ j).1 hz)
    apply Reached.elim (project origin given X i r mode high run restrict)
    rintro Z ⟨j,l,s,w,θ,call⟩
    have previous := low Z.n call.1.1 Z rfl j
    rcases call.2.2 with seen | tiny
    · have output := previous.2.1 θ seen
      by_cases small : boundedRatio Z j l w
      · apply bounded given X i r mode high run Z j l s w θ call seen small low
        intro p hp
        rw [dim]
        exact ih p hp
      exact large given X i r mode high run Z j l s w θ call seen output small low
    · have output := previous.2.2 θ tiny
      rcases call.2.1 with direct | ⟨inherited,small⟩
      · exact promote given X i r mode high run Z j l s w θ call tiny output direct low
      exact thick given X i r mode high run Z j l s w θ call tiny output inherited small low

/-- Both induction parameters, with the prescribed coarse assertion.
Source: `05-elimination.tex:618–708,710–1036`. -/
theorem recursion_with (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (replay : ∀ (I J : Endpoint origin.prepared) (p : Retention I.first J), RetestAlong I J p)
    (thin : SimpleThicknessWith origin Coarse) (immediate : ImmediateWith origin Coarse)
    (bounded : BoundedWith origin Coarse) (large : UnboundedWith origin Coarse)
    (promote : PromoteWith origin Coarse) (thick : ThicknessWith origin Coarse) :
    ∀ d, assertionWith origin Coarse d := by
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
        answerWith origin Coarse X i mode := by
      by_cases zero : X.n = 0
      · exact False.elim (nonunit (X.unit_in_dimension_zero i calculus zero nz))
      obtain ⟨r,pos,order⟩ := firstTerm origin.prepared calculus X i nz nonunit
      exact solve_order_with record recorded given thin bounded large promote thick replay d low r X dim i mode
        ⟨ask,pos,order,nonunit,live⟩
    refine ⟨fun vanish => ?_,fun δ seen => ?_,fun δ tiny => ?_⟩
    · by_cases zero : (X.slots i).core.tree.array.IsZero
      · exact exact_of_zero X i zero
      exact finish .zeros vanish zero (X.no_unit_of_zero i vanish) (by intro δ eq; cases eq)
    · by_cases unit : X.UnitAt i
      · exact visible_of_unit X i unit
      exact finish (.visible δ) seen (X.not_zero_of_visible i seen) unit (by intro δ eq; cases eq)
    · by_cases small : ∀ h, FloorNegligible δ (X.leadingSize i h)
      · exact immediate given X i δ small
      obtain ⟨nz,live⟩ := not_forall.mp small
      refine finish (.coarse δ) tiny nz
        (fun unit => live (unitFloor origin.prepared X i δ unit tiny nz)) ?_
      intro δ' eq h
      cases eq
      exact live

end

/-- The exact zero chart follows from the exact assertion at the
initial scalar, whatever coarse assertion the induction carries.
Source: `05-elimination.tex:618–626,687–705,1098–1125`. -/
theorem exact_zero_with {Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop}
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (zero : ∀ q, P.value (A.point q) = 0)
    (assertion : ∀ d, assertionWith origin Coarse d) : Nonempty (ExactZeroChart P A) := by
  let X := (StageHistory.start (Origin.initial (source := origin.prepared) positive record)).endpoint
  have hits : X.history.Through := StageHistory.through_start origin.prepared positive record
  have hzero : ∀ a, X.samples 0 a = 0 := zero
  have out := (assertion n X rfl 0).1 hzero
  apply Reached.elim out
  intro I hI
  apply Reached.elim hI
  intro E hE
  obtain ⟨C, hC, _, dim, vanished, through, _⟩ := hE
  have slot : C.outputSlot 0 hC.slots = 0 := by
    apply Fin.ext
    change (C.retention.slot 0).val = 0
    exact congrArg Fin.val C.retention.zero
  rw [slot] at vanished
  exact ⟨E.exactChart origin (through hits) dim vanished⟩

/-- The exact zero chart from the open cases, with any coarse
assertion which they share. Source: `05-elimination.tex:618–1125`. -/
theorem exact_zero_of_cases_with
    {Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop}
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (zero : ∀ q, P.value (A.point q) = 0)
    (calculus : Packages.FormulaPacketClosure origin.prepared)
    (replay : ∀ (I J : Endpoint origin.prepared) (p : Retention I.first J), RetestAlong I J p)
    (thin : SimpleThicknessWith origin Coarse) (immediate : ImmediateWith origin Coarse)
    (bounded : BoundedWith origin Coarse) (large : UnboundedWith origin Coarse)
    (promote : PromoteWith origin Coarse) (thick : ThicknessWith origin Coarse) : Nonempty (ExactZeroChart P A) :=
  exact_zero_with positive record zero (recursion_with record recorded calculus replay thin immediate bounded large promote thick)

#print axioms restriction_exact
#print axioms solve_order_with
#print axioms recursion_with
#print axioms exact_zero_with
#print axioms exact_zero_of_cases_with

end Hilbert16.CleanRoom.InductionCases
