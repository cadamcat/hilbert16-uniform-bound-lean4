import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AssembledImplicitGraph
import Hilbert16.CleanRoom.Calculus.CoherentBandAtlas
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PathRoots
import Hilbert16.CleanRoom.Calculus.TerminalImplicitAtlas
/-! # The lifted graph of the recorded sheets

A tested sheet belongs to the graph when each of its values is a recorded root: near the Taylor centre of the
real branch along a far curve in the first band, and along the free path of its mark in the later bands. A
complex input has one recorded root for each mark, so the sheets with one mark are coherent. The first band
carries the real determination and names no path.
Source: `04-calculus.tex:95–109,223–241,675–687,825–855,889–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {X : CentreScheme F n q}

variable (P) in
/-- The recorded roots of one mark. A mark without a path records the central roots.
Source: `04-calculus.tex:95–109,223–231,825–855,889–939`. -/
def Recorded (X : CentreScheme F n q) (sign : Bool) (band : Fin m) (mark : PathLift Tag k)
    (w : ComplexSpace (n + k)) (x : ComplexSpace q) : Prop :=
  match mark.2 with
  | none => FirstBandRoot X (fun i => (P.equation i).central) mark.1 w x
  | some path => PathRoot X (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) mark.1 path sign w x

variable (P) in
/-- Every complex input has at most one recorded root for each mark. -/
def RecordsUnique (X : CentreScheme F n q) : Prop :=
  (∀ t w x x', FirstBandRoot X (fun i => (P.equation i).central) t w x →
    FirstBandRoot X (fun i => (P.equation i).central) t w x' → x = x') ∧
  ∀ sign (band : Fin m) t path w x x',
    PathRoot X (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) t path sign w x →
      PathRoot X (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) t path sign w x' → x = x'

/-- At small heights the recorded roots are unique. Source: `04-calculus.tex:825–855,889–939`. -/
theorem exists_recordsUnique (n k M broad : ℕ) (orders : broad + 2 ≤ M) {power K : ℝ} (power0 : 0 ≤ power) (K1 : 1 ≤ K) :
    ∃ height : ℝ, 0 < height ∧ ∀ {Tag : Type} {m q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
      (P : OrdinaryImplicitProblem Tag F n q b u) (X : CentreScheme F n q),
      X.order = M → X.broad = broad → X.power = power → X.height ≤ height → X.Regular K → RecordsUnique P X := by
  obtain ⟨h₁, pos₁, first⟩ := firstBandRoot_unique n k M broad orders power0 K1
  obtain ⟨h₂, pos₂, later⟩ := pathRoot_unique n k M broad orders power0 K1
  refine ⟨min h₁ h₂, lt_min pos₁ pos₂, fun P X order_ broad_ power_ height_ regular => ⟨fun t w x x' => ?_,
    fun sign band t path w x x' => ?_⟩⟩
  · exact first X order_ broad_ power_ (height_.trans (min_le_left _ _)) regular _ t w x x'
  · exact later X order_ broad_ power_ (height_.trans (min_le_right _ _)) regular _ t path sign w x x'

theorem Recorded.unique (unique : RecordsUnique P X) {sign : Bool} {band : Fin m} {mark : PathLift Tag k}
    {w : ComplexSpace (n + k)} {x x' : ComplexSpace q} (h : Recorded P X sign band mark w x)
    (h' : Recorded P X sign band mark w x') : x = x' := by
  rcases mark with ⟨t, _ | path⟩
  · exact unique.1 t w x x' h h'
  · exact unique.2 sign band t path w x x' h h'

variable (P) in
/-- The equations whose zeros a mark records: the central equations without a path, the band equations with one.
Source: `04-calculus.tex:95–109,223–231,825–855,889–939`. -/
def recordEquations (sign : Bool) (band : Fin m) (mark : PathLift Tag k) : Fin q → LiftedFunction Tag ((n + q) + k) :=
  match mark.2 with
  | none => fun i => (P.equation i).central
  | some _ => fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩

variable (P) in
/-- Two recorded roots at one complex input, both in the first band or both by one path, are equal as soon as each
is a zero of the equations of the other at its determination: the determinations may differ.
Source: `04-calculus.tex:825–855,889–939`. -/
def RecordsCross (X : CentreScheme F n q) : Prop :=
  (∀ t t' w x x', FirstBandRoot X (fun i => (P.equation i).central) t w x →
    FirstBandRoot X (fun i => (P.equation i).central) t' w x' →
    ZeroAt (fun i => (P.equation i).central) t w x' → ZeroAt (fun i => (P.equation i).central) t' w x → x = x') ∧
  ∀ sign (band : Fin m) t t' path w x x',
    PathRoot X (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) t path sign w x →
    PathRoot X (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) t' path sign w x' →
    ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) t w x' →
    ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) t' w x → x = x'

/-- At small heights recorded roots of different determinations are identified by their zeros.
Source: `04-calculus.tex:825–855,889–939`. -/
theorem exists_recordsCross (n k M broad : ℕ) (orders : broad + 2 ≤ M) {power K : ℝ} (power0 : 0 ≤ power)
    (K1 : 1 ≤ K) :
    ∃ height : ℝ, 0 < height ∧ ∀ {Tag : Type} {m q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
      (P : OrdinaryImplicitProblem Tag F n q b u) (X : CentreScheme F n q),
      X.order = M → X.broad = broad → X.power = power → X.height ≤ height → X.Regular K → RecordsCross P X := by
  obtain ⟨h₁, pos₁, first⟩ := firstBandRoot_unique_cross n k M broad orders power0 K1
  obtain ⟨h₂, pos₂, later⟩ := pathRoot_unique_cross n k M broad orders power0 K1
  refine ⟨min h₁ h₂, lt_min pos₁ pos₂, fun P X order_ broad_ power_ height_ regular => ⟨fun t t' w x x' => ?_,
    fun sign band t t' path w x x' => ?_⟩⟩
  · exact first X order_ broad_ power_ (height_.trans (min_le_left _ _)) regular _ _ t t' w x x'
  · exact later X order_ broad_ power_ (height_.trans (min_le_right _ _)) regular _ _ t t' path sign w x x'

/-- Two recorded roots at one complex input with marks of one path, or both without a path, are equal as soon as
each is a zero of the equations of the other mark. Source: `04-calculus.tex:825–855,889–939`. -/
theorem Recorded.unique_cross (cross : RecordsCross P X) {sign : Bool} {band : Fin m} {mark mark' : PathLift Tag k}
    (path : mark.2 = mark'.2) {w : ComplexSpace (n + k)} {x x' : ComplexSpace q}
    (h : Recorded P X sign band mark w x) (h' : Recorded P X sign band mark' w x')
    (zero : ZeroAt (recordEquations P sign band mark) mark.1 w x')
    (zero' : ZeroAt (recordEquations P sign band mark') mark'.1 w x) : x = x' := by
  rcases mark with ⟨t, _ | p⟩ <;> rcases mark' with ⟨t', _ | p'⟩
  · exact cross.1 t t' w x x' h h' zero zero'
  · exact absurd path (by simp)
  · exact absurd path (by simp)
  · obtain rfl : p = p' := Option.some.inj path
    exact cross.2 sign band t t' p w x x' h h' zero zero'

/-- A further condition on the marks, the inputs and the roots of the sheets of one sign and band.
Source: `04-calculus.tex:95–100,223–231,998–1004`. -/
abbrev SheetRule (Tag : Type) (m n k q : ℕ) : Type :=
  Bool → Fin m → PathLift Tag k → ComplexSpace (n + k) → ComplexSpace q → Prop

variable (S) in
/-- A tested sheet all of whose values are recorded at one mark, and obey a further rule.
Source: `04-calculus.tex:223–241,825–855,889–939`. -/
structure RecordedSheet (X : CentreScheme F n q) (K : SheetRule Tag m n k q) (sign : Bool) (band : Fin m) (mark : PathLift Tag k)
    {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign band y) : Prop where
  lift : sheet.lift = mark.1
  first : band = S.context.firstBand → mark.2 = none
  recorded : ∀ w ∈ sheet.domain, Recorded P X sign band mark w (sheet.graph w)
  kept : ∀ w ∈ sheet.domain, K sign band mark w (sheet.graph w)

variable (S) in
/-- All recorded sheets of one sign and band. -/
def RecordedIndex (X : CentreScheme F n q) (K : SheetRule Tag m n k q) (sign : Bool) (band : Fin m) : Type :=
  {a : PathLift Tag k × Σ y : ComplexSpace (n + k), TestedSheet P sign band y //
    RecordedSheet S X K sign band a.1 a.2.2}

namespace RecordedIndex

variable {K : SheetRule Tag m n k q} {sign : Bool} {band : Fin m}

def mark (a : RecordedIndex S X K sign band) : PathLift Tag k := a.val.1
def point (a : RecordedIndex S X K sign band) : ComplexSpace (n + k) := a.val.2.1
def sheet (a : RecordedIndex S X K sign band) : TestedSheet P sign band a.point := a.val.2.2
theorem selected (a : RecordedIndex S X K sign band) : RecordedSheet S X K sign band a.mark a.sheet := a.property

/-- Two recorded sheets with one mark have one germ at every common input.
Source: `04-calculus.tex:913–939`. -/
theorem agree (unique : RecordsUnique P X) (a c : RecordedIndex S X K sign band) (same : a.mark = c.mark) :
    ∀ y ∈ a.sheet.domain ∩ c.sheet.domain, a.sheet.graph =ᶠ[𝓝 y] c.sheet.graph := by
  intro y hy
  filter_upwards [a.sheet.domain_open.mem_nhds hy.1, c.sheet.domain_open.mem_nhds hy.2] with w ha hc
  have right := c.selected.recorded w hc
  rw [← same] at right
  exact (a.selected.recorded w ha).unique unique right

end RecordedIndex

variable (S) in
/-- The recorded first-band sheets of both signs on one central atlas.
Source: `04-calculus.tex:233–241,675–687,905–922`. -/
def recordedCentral (X : CentreScheme F n q) (K : SheetRule Tag m n k q) (unique : RecordsUnique P X) :
    LiftedVectorFunction (PathLift Tag k) (n + k) q where
  Representative := Σ sign : Bool, RecordedIndex S X K sign S.context.firstBand
  tag a := a.2.mark
  domain a := a.2.sheet.domain
  domain_open a := a.2.sheet.domain_open
  value a := a.2.sheet.graph
  smooth a := a.2.sheet.graph_smooth
  overlap := by
    intro a c same w hw
    have left := a.2.selected.recorded w hw.1
    have right := c.2.selected.recorded w hw.2
    have nameless := a.2.selected.first rfl
    change a.2.mark = c.2.mark at same
    rw [← same] at right
    revert left right nameless
    generalize a.2.mark = mark
    rcases mark with ⟨t, _ | path⟩
    · intro left right _
      exact unique.1 t w _ _ left right
    · intro _ _ nameless
      cases nameless

variable (S) in
/-- The real branch is covered by recorded first-band sheets of both signs at the real determination.
Source: `04-calculus.tex:233–241,675–687,905–922`. -/
def RealSheetsRecorded (X : CentreScheme F n q) (K : SheetRule Tag m n k q) (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    {D : Set (Space n)} (products : GraphProductRoom R D) : Prop :=
  ∀ sign, ∀ y : Space (n + k), packetOrdinaryInput y ∈ products.ordinary → packetFreeInput y ∈ products.free →
    ∃ sheet : TestedSheet P sign S.context.firstBand (complexify y),
      RecordedSheet S X K sign S.context.firstBand
        (S.context.realLift (realOrdinaryGraphInput y (B.value y)), none) sheet ∧
      sheet.graph (complexify y) = complexify (B.value y)

/-- The lifted implicit graph of the recorded sheets.
Source: `04-calculus.tex:223–241,675–687,825–855,889–939,998–1004`. -/
def recordedGraph (X : CentreScheme F n q) (K : SheetRule Tag m n k q) (unique : RecordsUnique P X) (R : PacketRealImplicitRoom S)
    (B : RealOrdinaryBranch R.problem) (L : OrdinaryImplicitLimit P)
    (products : GraphProductRoom R L.realDomain) (real : RealSheetsRecorded S X K R B products) :
    LiftedImplicitGraph S R B :=
  liftedImplicitGraphFromSheets R B
    (Index := fun sign band => RecordedIndex S X K sign band)
    (point := fun _ _ a => a.point)
    (fun _ _ a => a.sheet) (fun _ _ a => a.mark) (fun _ _ => RecordedIndex.agree unique) L products
    Prod.fst (fun t => (t, none)) (fun _ => rfl)
    (fun _ _ a => congrArg S.context.primitiveLift a.selected.lift)
    (fun _ a => a.selected.lift) (recordedCentral S X K unique)
    (fun a => a.2.sheet.root_holomorphic S.context.firstBand_zero)
    (fun sign => ⟨fun a y hy => ⟨a.sheet.domain, ⟨sign, a⟩, a.sheet.domain_open, hy, Subset.rfl,
      Subset.rfl, rfl, fun _ _ => rfl⟩⟩)
    (fun sign y hy hw => by
      obtain ⟨sheet, selected, value⟩ := real sign y hy hw
      exact ⟨⟨⟨((_, none), ⟨_, sheet⟩), selected⟩, sheet.contains, rfl⟩, value⟩)

section Graph

variable {K : SheetRule Tag m n k q} {unique : RecordsUnique P X} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {L : OrdinaryImplicitLimit P} {products : GraphProductRoom R L.realDomain}
  {real : RealSheetsRecorded S X K R B products}

/-- The band atlas of the graph consists of the recorded sheets. -/
theorem recordedGraph_atDepth (sign : Bool) (band : Fin m) :
    (recordedGraph X K unique R B L products real).atDepth sign band.castSucc =
      coherentBandAtlas (fun a : RecordedIndex S X K sign band => a.sheet) RecordedIndex.mark
        (RecordedIndex.agree unique) := by
  change Fin.lastCases (motive := fun _ => LiftedVectorFunction (PathLift Tag k) (n + k) q)
    (terminalImplicitAtlas (PathLift Tag k) L)
    (fun band => coherentBandAtlas (fun a : RecordedIndex S X K sign band => a.sheet) RecordedIndex.mark
      (RecordedIndex.agree unique)) band.castSucc = _
  exact Fin.lastCases_castSucc _

/-- A recorded sheet is a representative of the graph at its mark. -/
theorem recordedGraph_representative {sign : Bool} {band : Fin m} {mark : PathLift Tag k}
    {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign band y)
    (selected : RecordedSheet S X K sign band mark sheet) :
    ∃ rep : VectorRepresentativeAt ((recordedGraph X K unique R B L products real).atDepth sign band.castSucc)
      mark y, ((recordedGraph X K unique R B L products real).atDepth sign band.castSucc).value
        rep.representative = sheet.graph := by
  rw [recordedGraph_atDepth]
  exact ⟨⟨⟨(mark, ⟨y, sheet⟩), selected⟩, sheet.contains, rfl⟩, rfl⟩

/-- Every graph representative is a recorded sheet at its input. -/
theorem recordedGraph_selected {sign : Bool} {band : Fin m} {mark : PathLift Tag k}
    {y : ComplexSpace (n + k)}
    (rep : VectorRepresentativeAt ((recordedGraph X K unique R B L products real).atDepth sign band.castSucc)
      mark y) :
    ∃ sheet : TestedSheet P sign band y, RecordedSheet S X K sign band mark sheet ∧
      ((recordedGraph X K unique R B L products real).atDepth sign band.castSucc).value
        rep.representative = sheet.graph := by
  revert rep
  rw [recordedGraph_atDepth]
  rintro ⟨a, hy, rfl⟩
  exact ⟨{ a.sheet with contains := hy }, ⟨a.selected.lift, a.selected.first, a.selected.recorded, a.selected.kept⟩, rfl⟩

end Graph

#print axioms exists_recordsUnique
#print axioms exists_recordsCross
#print axioms Recorded.unique_cross
#print axioms RecordedIndex.agree
#print axioms recordedGraph
#print axioms recordedGraph_representative
#print axioms recordedGraph_selected

end Hilbert16.CleanRoom
