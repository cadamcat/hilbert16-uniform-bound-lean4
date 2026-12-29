import Hilbert16.CleanRoom.Calculus.AssembledImplicitGraph
import Hilbert16.CleanRoom.Calculus.MarkedOverlap
/-! # The lifted graph with one determination for each free path

The root sheets of a regular square are selected by a centre and a radius which depend only on
the independent input and on the free path that continues the old determination. Inside such a
ball the old equations of one determination have a single root. Sheets with one mark therefore
agree on their common domain, whatever tests, requests or families they come from, and tests on
one free path have one mark. The first band uses the real determination and no path.
Source: `04-calculus.tex:95–109,223–241,675–687,825–855,889–939,998–1004`.
-/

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

namespace SheetIndex

variable {balls : RootBalls n k q} {sign : Bool} {band : Fin m}

end SheetIndex

/-- The real branch is covered by selected first-band sheets of both signs at the real
determination. Source: `04-calculus.tex:233–241,675–687,905–922`. -/
def RealSheetsSelected (balls : RootBalls n k q) (R : PacketRealImplicitRoom S)
    (B : RealOrdinaryBranch R.problem) : Prop :=
  ∀ sign, ∀ y ∈ R.problem.sourceDomain,
    ∃ sheet : TestedSheet P sign S.context.firstBand (complexify y),
      SelectedSheet S balls sign S.context.firstBand
        (S.context.realLift (realOrdinaryGraphInput y (B.value y)), none) sheet ∧
      sheet.graph (complexify y) = complexify (B.value y)

section Graph

variable {balls : RootBalls n k q} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {L : OrdinaryImplicitLimit P} {products : GraphProductRoom R L.realDomain}
  {real : RealSheetsSelected balls R B}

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

end Hilbert16.CleanRoom
