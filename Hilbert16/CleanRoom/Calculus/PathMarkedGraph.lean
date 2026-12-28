import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AssembledImplicitGraph
import Hilbert16.CleanRoom.Calculus.CoherentBandAtlas
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.MarkedOverlap
import Hilbert16.CleanRoom.Calculus.TerminalImplicitAtlas
/-! # The lifted graph with one determination for each free path

The root sheets of a regular square are selected by a centre and a radius which depend only on
the independent input and on the free path that continues the old determination. Inside such a
ball the old equations of one determination have a single root. Sheets with one mark therefore
agree on their common domain, whatever tests, requests or families they come from, and tests on
one free path have one mark. The first band uses the real determination and no path.
Source: `04-calculus.tex:95–109,223–241,675–687,825–855,889–939,998–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- An old determination, together with the free path that continues it in the later bands.
Source: `04-calculus.tex:95–100,223–231,998–1004`. -/
abbrev PathLift (Tag : Type) (k : ℕ) : Type := Tag × Option (ℂ → Fin k → ℂ)

/-- The centre and the radius of the ball in which a root is selected. They read the
independent input and the free path only. Source: `04-calculus.tex:825–855`. -/
structure RootBalls (n k q : ℕ) where
  centre : Option (ℂ → Fin k → ℂ) → ComplexSpace (n + k) → ComplexSpace q
  radius : Option (ℂ → Fin k → ℂ) → ComplexSpace (n + k) → ℝ

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- A common zero of lifted equations at one determination.
Source: `04-calculus.tex:218–221,889–912`. -/
def ZeroAt (E : Fin q → LiftedFunction Tag ((n + q) + k)) (t : Tag) (y : ComplexSpace (n + k))
    (x : ComplexSpace q) : Prop :=
  ∀ i, ∃ e : RepresentativeAt (E i) t (ordinaryGraphInput y x), e.value = 0

/-- The equations have at most one zero in a closed ball of the unknown.
Source: `04-calculus.tex:889–912,927–939`. -/
def SingleZero (E : Fin q → LiftedFunction Tag ((n + q) + k)) (t : Tag) (y : ComplexSpace (n + k))
    (c : ComplexSpace q) (r : ℝ) : Prop :=
  ∀ x x', ‖x - c‖ ≤ r → ‖x' - c‖ ≤ r → ZeroAt E t y x → ZeroAt E t y x' → x = x'

variable (S) in
/-- A tested sheet stays in its balls, where the band equations, and in the first band also the
central equations, have a single zero at its determination.
Source: `04-calculus.tex:825–855,889–939`. -/
structure SelectedSheet (balls : RootBalls n k q) (sign : Bool) (band : Fin m) (mark : PathLift Tag k)
    {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign band y) : Prop where
  lift : sheet.lift = mark.1
  inside : ∀ w ∈ sheet.domain, ‖sheet.graph w - balls.centre mark.2 w‖ ≤ balls.radius mark.2 w
  single : ∀ w ∈ sheet.domain, SingleZero (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩)
    mark.1 w (balls.centre mark.2 w) (balls.radius mark.2 w)
  central : band = S.context.firstBand → ∀ w ∈ sheet.domain,
    SingleZero (fun i => (P.equation i).central) mark.1 w (balls.centre mark.2 w) (balls.radius mark.2 w)

/-- The value of a tested sheet is a zero of its band equations. -/
theorem testedSheet_zeroAt {sign : Bool} {band : Fin m} {y : ComplexSpace (n + k)}
    (sheet : TestedSheet P sign band y) {w : ComplexSpace (n + k)} (hw : w ∈ sheet.domain) :
    ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) sheet.lift w (sheet.graph w) :=
  fun i => ⟨⟨sheet.equationRepresentative i, sheet.equation_room _ _ (sheet.graph_room w hw) i,
    sheet.equation_lift i⟩, sheet.exact_equation w hw i⟩

/-- The zero prefix of the first band is the root label. -/
theorem zeroPrefix_root {j : Fin m} (first : j.val = 0) :
    (⟨j.castSucc, (0 : Space j.val)⟩ : PacketLabel m) = PacketLabel.root m := by
  obtain ⟨v, hv⟩ := j
  subst first
  exact congrArg (Sigma.mk _) (funext fun i => (show Fin 0 from i).elim0)

/-- A zero of the first-band equations is a zero of the central equations.
Source: `04-calculus.tex:95–109,233–241`. -/
theorem ZeroAt.central_of_first {sign : Bool} {band : Fin m} (first : band.val = 0) {t : Tag}
    {y : ComplexSpace (n + k)} {x : ComplexSpace q}
    (h : ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) t y x) :
    ZeroAt (fun i => (P.equation i).central) t y x := by
  intro i
  obtain ⟨e, zero⟩ := h i
  have move {α : PacketLabel m} (eq : α = PacketLabel.root m)
      (e : RepresentativeAt ((P.equation i).raw sign α) t (ordinaryGraphInput y x)) (zero : e.value = 0) :
      ∃ c : RepresentativeAt (P.equation i).central t (ordinaryGraphInput y x), c.value = 0 := by
    subst eq
    obtain ⟨c⟩ := (P.equation i).root_coverage sign e.representative _ e.contains
    let c' : RepresentativeAt (P.equation i).central t (ordinaryGraphInput y x) :=
      ⟨c.representative, c.contains, c.same_lift.trans e.same_lift⟩
    exact ⟨c', ((P.equation i).root_identity sign t _ e c').symm.trans zero⟩
  exact move (zeroPrefix_root first) e zero

variable (S) in
/-- All selected sheets of one sign and band, at every mark and every input. -/
def SheetIndex (balls : RootBalls n k q) (sign : Bool) (band : Fin m) : Type :=
  {a : PathLift Tag k × Σ y : ComplexSpace (n + k), TestedSheet P sign band y //
    SelectedSheet S balls sign band a.1 a.2.2}

namespace SheetIndex

variable {balls : RootBalls n k q} {sign : Bool} {band : Fin m}

def mark (a : SheetIndex S balls sign band) : PathLift Tag k := a.val.1
def point (a : SheetIndex S balls sign band) : ComplexSpace (n + k) := a.val.2.1
def sheet (a : SheetIndex S balls sign band) : TestedSheet P sign band a.point := a.val.2.2
theorem selected (a : SheetIndex S balls sign band) : SelectedSheet S balls sign band a.mark a.sheet := a.property

/-- Two selected sheets with one mark have one germ at every common input.
Source: `04-calculus.tex:913–939`. -/
theorem agree (a c : SheetIndex S balls sign band) (same : a.mark = c.mark) :
    ∀ y ∈ a.sheet.domain ∩ c.sheet.domain, a.sheet.graph =ᶠ[𝓝 y] c.sheet.graph := by
  intro y hy
  filter_upwards [a.sheet.domain_open.mem_nhds hy.1, c.sheet.domain_open.mem_nhds hy.2] with w ha hc
  have left := testedSheet_zeroAt a.sheet ha
  have right := testedSheet_zeroAt c.sheet hc
  rw [a.selected.lift] at left
  rw [c.selected.lift, ← same] at right
  have ball := c.selected.inside w hc
  rw [← same] at ball
  exact a.selected.single w ha _ _ (a.selected.inside w ha) ball left right

end SheetIndex

variable (S) in
/-- The first-band sheets of both signs on one central atlas.
Source: `04-calculus.tex:233–241,675–687,905–922`. -/
def centralSheets (balls : RootBalls n k q) : LiftedVectorFunction (PathLift Tag k) (n + k) q where
  Representative := Σ sign : Bool, SheetIndex S balls sign S.context.firstBand
  tag a := a.2.mark
  domain a := a.2.sheet.domain
  domain_open a := a.2.sheet.domain_open
  value a := a.2.sheet.graph
  smooth a := a.2.sheet.graph_smooth
  overlap := by
    intro a c same w hw
    have left := (testedSheet_zeroAt a.2.sheet hw.1).central_of_first S.context.firstBand_zero
    have right := (testedSheet_zeroAt c.2.sheet hw.2).central_of_first S.context.firstBand_zero
    rw [a.2.selected.lift] at left
    rw [c.2.selected.lift, ← same] at right
    have ball := c.2.selected.inside w hw.2
    rw [← same] at ball
    exact a.2.selected.central rfl w hw.1 _ _ (a.2.selected.inside w hw.1) ball left right

/-- The real branch is covered by selected first-band sheets of both signs at the real
determination. Source: `04-calculus.tex:233–241,675–687,905–922`. -/
def RealSheetsSelected (balls : RootBalls n k q) (R : PacketRealImplicitRoom S)
    (B : RealOrdinaryBranch R.problem) : Prop :=
  ∀ sign, ∀ y ∈ R.problem.sourceDomain,
    ∃ sheet : TestedSheet P sign S.context.firstBand (complexify y),
      SelectedSheet S balls sign S.context.firstBand
        (S.context.realLift (realOrdinaryGraphInput y (B.value y)), none) sheet ∧
      sheet.graph (complexify y) = complexify (B.value y)

/-- The lifted implicit graph whose determinations are an old determination and a free path.
Source: `04-calculus.tex:223–241,675–687,825–855,889–939,998–1004`. -/
def pathMarkedGraph (balls : RootBalls n k q) (R : PacketRealImplicitRoom S)
    (B : RealOrdinaryBranch R.problem) (L : OrdinaryImplicitLimit P)
    (products : GraphProductRoom R L.realDomain)
    (real : RealSheetsSelected balls R B) : LiftedImplicitGraph S R B :=
  liftedImplicitGraphFromSheets R B
    (Index := fun sign band => SheetIndex S balls sign band)
    (point := fun _ _ a => a.point)
    (fun _ _ a => a.sheet) (fun _ _ a => a.mark) (fun _ _ => SheetIndex.agree) L products
    Prod.fst (fun t => (t, none)) (fun _ => rfl)
    (fun _ _ a => congrArg S.context.primitiveLift a.selected.lift)
    (fun _ a => a.selected.lift) (centralSheets S balls)
    (fun a => a.2.sheet.root_holomorphic S.context.firstBand_zero)
    (fun sign => ⟨fun a y hy => ⟨a.sheet.domain, ⟨sign, a⟩, a.sheet.domain_open, hy, Subset.rfl,
      Subset.rfl, rfl, fun _ _ => rfl⟩⟩)
    (fun sign y hy hw => by
      obtain ⟨sheet, selected, value⟩ := real sign y (products.source y hy hw)
      exact ⟨⟨⟨((_, none), ⟨_, sheet⟩), selected⟩, sheet.contains, rfl⟩, value⟩)

section Graph

variable {balls : RootBalls n k q} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {L : OrdinaryImplicitLimit P} {products : GraphProductRoom R L.realDomain}
  {real : RealSheetsSelected balls R B}

/-- The band atlas of the graph consists of the selected sheets. -/
theorem pathMarkedGraph_atDepth (sign : Bool) (band : Fin m) :
    (pathMarkedGraph balls R B L products real).atDepth sign band.castSucc =
      coherentBandAtlas (fun a : SheetIndex S balls sign band => a.sheet) SheetIndex.mark SheetIndex.agree := by
  change Fin.lastCases (motive := fun _ => LiftedVectorFunction (PathLift Tag k) (n + k) q)
    (terminalImplicitAtlas (PathLift Tag k) L)
    (fun band => coherentBandAtlas (fun a : SheetIndex S balls sign band => a.sheet) SheetIndex.mark
      SheetIndex.agree) band.castSucc = _
  exact Fin.lastCases_castSucc _

/-- A selected sheet is a representative of the graph at its mark. -/
theorem pathMarkedGraph_representative {sign : Bool} {band : Fin m} {mark : PathLift Tag k}
    {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign band y)
    (selected : SelectedSheet S balls sign band mark sheet) :
    ∃ rep : VectorRepresentativeAt ((pathMarkedGraph balls R B L products real).atDepth sign band.castSucc)
      mark y, ((pathMarkedGraph balls R B L products real).atDepth sign band.castSucc).value
        rep.representative = sheet.graph := by
  rw [pathMarkedGraph_atDepth]
  exact ⟨⟨⟨(mark, ⟨y, sheet⟩), selected⟩, sheet.contains, rfl⟩, rfl⟩

/-- Every graph representative is a selected sheet at its input. -/
theorem pathMarkedGraph_selected {sign : Bool} {band : Fin m} {mark : PathLift Tag k}
    {y : ComplexSpace (n + k)}
    (rep : VectorRepresentativeAt ((pathMarkedGraph balls R B L products real).atDepth sign band.castSucc)
      mark y) :
    ∃ sheet : TestedSheet P sign band y, SelectedSheet S balls sign band mark sheet ∧
      ((pathMarkedGraph balls R B L products real).atDepth sign band.castSucc).value
        rep.representative = sheet.graph := by
  revert rep
  rw [pathMarkedGraph_atDepth]
  rintro ⟨a, hy, rfl⟩
  exact ⟨{ a.sheet with contains := hy }, ⟨a.selected.lift, a.selected.inside, a.selected.single,
    a.selected.central⟩, rfl⟩

end Graph

/-- The mark of a test is the old determination of its free path, with the path itself in the
later bands. Source: `04-calculus.tex:95–100,223–231,927–939,998–1004`. -/
def pathMarking (F : FlagSignature m k) (b : Space n) (first : Fin m)
    (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (last : (ℂ → Fin k → ℂ) → Bool → Tag) :
    ComparisonMarking F b (PathLift Tag k) where
  band T sign j := by
    classical
    exact (old T.path.freeLog sign j, if j = first then none else some T.path.freeLog)
  terminal T sign := (last T.path.freeLog sign, some T.path.freeLog)

/-- Jet-equivalent tests share their free path, so any two servings at the path marks agree on
their overlap. Source: `04-calculus.tex:223–231,927–939`. -/
theorem pathMarking_overlap {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
    (graph : LiftedImplicitGraph S R B) (lifts : graph.Lift = PathLift Tag k) (identify : ℕ)
    (first : Fin m) (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (last : (ℂ → Fin k → ℂ) → Bool → Tag)
    {W W' : PacketRequest m n k b} {ι ι' : Type}
    {A A₀ : ControlledPacketTests F b W ι} {A' A₀' : ControlledPacketTests F b W' ι'}
    {far far' : RateThreshold m}
    (free : ∀ i, (A.test i).path.freeLog = (A₀.test i).path.freeLog)
    (free' : ∀ i, (A'.test i).path.freeLog = (A₀'.test i).path.freeLog) :
    ComparisonOverlap graph identify A A' far far'
      (fun i sign j => cast lifts.symm ((pathMarking F b first old last).band (A₀.test i) sign j))
      (fun i sign j => cast lifts.symm ((pathMarking F b first old last).band (A₀'.test i) sign j)) := by
  refine ComparisonOverlap.of_marks_eq graph identify ?_
  intro i i' sign j z _ _ _ _ jets
  have same : (A₀.test i).path.freeLog = (A₀'.test i').path.freeLog :=
    (free i).symm.trans (jets.1.trans (free' i'))
  unfold pathMarking
  simp only [same]

#print axioms SheetIndex.agree
#print axioms pathMarkedGraph
#print axioms pathMarkedGraph_representative
#print axioms pathMarkedGraph_selected
#print axioms pathMarking_overlap

end Hilbert16.CleanRoom
