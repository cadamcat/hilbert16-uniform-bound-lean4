import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitPrimitiveLift
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitPrimitiveLift2
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.JointTrialAccess
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Original scalar sources in an implicit tail library

An original scalar retains its whole raw tree, including negative
prefix exponents. Its basis entry records the actual old tail and the
original primitive and cutoff dictionaries before graph substitution.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

/-- A literal one-entry original scalar basis. Its tail data belong to
the common old context, and its primitive map is the scalar's own map. -/
def OldImplicitTailBasis.scalar (S : RealSquarePacketSystem P)
    (Q : PacketCore Tag F (n + q) (Fin.append b root))
    (tail : LaterTailData S.context Q.toPacketAtlas.asLaterTail) : OldImplicitTailBasis S where
  Index := Unit
  start := fun _ => 0
  atlas := fun _ => Q.toPacketAtlas.asLaterTail
  data := fun _ => tail
  PrimitiveLift := fun _ => Q.PrimitiveLift
  primitiveLift := fun _ => Q.primitiveLift

/-- Exact original scalar input on the common old chart. The old real
graph room, actual raw basis entry and primitive map are explicit source data.
The supplied data use the cutoffs of each selected test.
Source: 04-calculus.tex:90–127,141–158,1068–1105. -/
structure OldScalarGraphPresentation (S : RealSquarePacketSystem P)
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    (basis : OldImplicitTailBasis S)
    (Q : PacketCore Tag F (n + q) (Fin.append b root)) where
  data : PacketData Q
  planned : PlannedPacketEstimates data
  complex : PacketComplexPathSupply Q data
  index : basis.Index
  start : basis.start index = 0
  tree : (basis.atlas index).tree = Q.tree
  raw : (basis.atlas index).raw = Q.raw
  backgroundAtlas : Q.backgroundAtlas = S.context.backgroundAtlas
  background : Q.background = S.context.background
  logarithm : Q.logarithm = S.context.logarithm
  lift : Q.realLift = S.context.realLift
  primitive : basis.PrimitiveLift index → Q.PrimitiveLift
  primitive_lift : ∀ lift, primitive (basis.primitiveLift index lift) = Q.primitiveLift lift
  real_room : ∀ y ∈ R.problem.sourceDomain,
    realOrdinaryGraphInput y (B.value y) ∈ Q.realDomain

/-- The literal scalar basis supplies every raw and primitive
identification of the presentation without a new existence assumption. -/
def OldScalarGraphPresentation.ofScalarBasis
    (Q : PacketCore Tag F (n + q) (Fin.append b root)) (data : PacketData Q)
    (planned : PlannedPacketEstimates data) (complex : PacketComplexPathSupply Q data)
    (tail : LaterTailData S.context Q.toPacketAtlas.asLaterTail)
    (hA : Q.backgroundAtlas = S.context.backgroundAtlas)
    (hB : Q.background = S.context.background) (hL : Q.logarithm = S.context.logarithm)
    (hLift : Q.realLift = S.context.realLift)
    (room : ∀ y ∈ R.problem.sourceDomain,
      realOrdinaryGraphInput y (B.value y) ∈ Q.realDomain) :
    OldScalarGraphPresentation S R B (OldImplicitTailBasis.scalar S Q tail) Q where
  data := data
  planned := planned
  complex := complex
  index := ()
  start := rfl
  tree := rfl
  raw := rfl
  backgroundAtlas := hA
  background := hB
  logarithm := hL
  lift := hLift
  primitive := id
  primitive_lift := fun _ => rfl
  real_room := room

theorem LaterTailAtlas.tree_of_heq {d : ℕ} {c : Space d} {a a' : Fin (m + 1)}
    {V : LaterTailAtlas Tag F d c a} {W : LaterTailAtlas Tag F d c a'} (ha : a = a') (h : HEq V W) :
    V.tree = W.tree := by
  cases ha
  exact congrArg LaterTailAtlas.tree (eq_of_heq h)

theorem LaterTailAtlas.raw_of_heq {d : ℕ} {c : Space d} {a a' : Fin (m + 1)}
    {V : LaterTailAtlas Tag F d c a} {W : LaterTailAtlas Tag F d c a'} (ha : a = a') (h : HEq V W) :
    V.raw = W.raw := by
  cases ha
  exact congrArg LaterTailAtlas.raw (eq_of_heq h)

namespace OldScalarGraphPresentation

variable {basis : OldImplicitTailBasis S} {Q : PacketCore Tag F (n + q) (Fin.append b root)}
  (I : OldScalarGraphPresentation S R B basis Q)
  {tails : AmbientCoefficientTails S} (L : OldImplicitTailLibrary S tails basis)

theorem library_start : L.start (L.basisIndex I.index) = 0 :=
  (L.basis_start I.index).trans I.start

theorem library_tree : (L.atlas (L.basisIndex I.index)).tree = Q.tree :=
  (LaterTailAtlas.tree_of_heq (L.basis_start I.index) (L.basis_atlas I.index)).trans I.tree

theorem library_raw : (L.atlas (L.basisIndex I.index)).raw = Q.raw :=
  (LaterTailAtlas.raw_of_heq (L.basis_start I.index) (L.basis_atlas I.index)).trans I.raw

/-- The combined context key retains the original scalar key through
its identified basis component. -/
def contextPrimitive : ImplicitPrimitiveLift S basis → Q.PrimitiveLift :=
  fun lift => I.primitive (lift.2.2 I.index)

theorem contextPrimitive_lift (lift : Tag) :
    I.contextPrimitive (implicitPrimitiveLift S basis lift) = Q.primitiveLift lift :=
  I.primitive_lift lift

include I in
/-- The cofinal new real graph remains in the original scalar domain. -/
theorem graph_room (G : LiftedImplicitGraph S R B) (y : Space (n + k))
    (hy : y ∈ G.realDomain) : realOrdinaryGraphInput y (B.value y) ∈ Q.realDomain :=
  I.real_room y (G.source_room y hy.1 hy.2)

end OldScalarGraphPresentation

/-- The real independent graph map is analytic wherever its original
real branch is analytic, with every retained free input unchanged. -/
theorem analyticAt_realOrdinaryGraphInput {f : Space (n + k) → Space q}
    {y : Space (n + k)} (hf : AnalyticAt ℝ f y) :
    AnalyticAt ℝ (fun z => realOrdinaryGraphInput z (f z)) y := by
  apply analyticAt_pi_iff.mpr
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]
      exact (ContinuousLinearMap.proj (Fin.castAdd k i) : Space (n + k) →L[ℝ] ℝ).analyticAt y
    · simp only [realOrdinaryGraphInput, Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).analyticAt (f y)).comp hf
  · simp only [realOrdinaryGraphInput, Fin.append_right, packetFreeInput]
    exact (ContinuousLinearMap.proj (Fin.natAdd n l) : Space (n + k) →L[ℝ] ℝ).analyticAt y

#print axioms OldImplicitTailBasis.scalar
#print axioms OldScalarGraphPresentation.ofScalarBasis
#print axioms LaterTailAtlas.tree_of_heq
#print axioms LaterTailAtlas.raw_of_heq
#print axioms OldScalarGraphPresentation.library_start
#print axioms OldScalarGraphPresentation.library_tree
#print axioms OldScalarGraphPresentation.library_raw
#print axioms OldScalarGraphPresentation.contextPrimitive
#print axioms OldScalarGraphPresentation.contextPrimitive_lift
#print axioms OldScalarGraphPresentation.graph_room
#print axioms analyticAt_realOrdinaryGraphInput

end Hilbert16.Blueprint
