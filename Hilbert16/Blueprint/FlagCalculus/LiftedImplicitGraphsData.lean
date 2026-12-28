import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.ActualPacketComplexTrial
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.PacketComplexTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.ActualZero
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.FormalArray
/-!
# Fixed actual implicit graphs on cofinal real rooms

The lifted graph functions precede all later finite requests. Numerical
inner and outer roots represent those functions on their genuine rooms.
Their ordinary terminal graph is the regular limiting analytic branch.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- The actual limiting analytic graph in ordinary variables, with both
real and complex representatives of the original zero equations.
Source: 04-calculus.tex:210–220,675–687,1080–1087. -/
structure OrdinaryImplicitLimit (P : OrdinaryImplicitProblem Tag F n q b root) where
  realDomain : Set (Space n)
  real_open : IsOpen realDomain
  real_contains : b ∈ realDomain
  realInput : Space n → Space (n + q)
  real_analytic : AnalyticAt ℝ realInput b
  real_source : ∀ t j, realInput t (Fin.castAdd q j) = t j
  real_base : realInput b = Fin.append b root
  real_equation : ∀ t ∈ realDomain, P.limitingEquation (realInput t) = 0
  complexDomain : Set (ComplexSpace n)
  complex_open : IsOpen complexDomain
  complex_contains : (fun j => (b j : ℂ)) ∈ complexDomain
  complexInput : ComplexSpace n → ComplexSpace (n + q)
  complex_analytic : AnalyticOnNhd ℂ complexInput complexDomain
  complex_source : ∀ t j, complexInput t (Fin.castAdd q j) = t j
  real_complex_room : ∀ t ∈ realDomain, (fun j => (t j : ℂ)) ∈ complexDomain
  reality : ∀ t ∈ realDomain,
    complexInput (fun j => (t j : ℂ)) = fun j => (realInput t j : ℂ)
  equation_room : ∀ sign i t, t ∈ complexDomain →
    complexInput t ∈ ((P.equation i).coefficient sign 0).domain
  equation : ∀ sign i t, t ∈ complexDomain →
    ((P.equation i).coefficient sign 0).value (complexInput t) = 0

/-- Pull back the original ordinary analytic germs on the unique
limiting graph. This is a ring map on germs, with exact old coordinates. -/
def OrdinaryImplicitLimit.pullback (L : OrdinaryImplicitLimit P) :
    ComplexOrdinaryGerm (Fin.append b root) →+* ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.pullback L.realInput L.real_analytic L.real_base

@[simp] theorem OrdinaryImplicitLimit.pullback_zero (L : OrdinaryImplicitLimit P) :
    L.pullback 0 = 0 := L.pullback.map_zero

/-- Ordinary differentiation after pullback is the exact chain rule on
the original ordinary germs, with its variable independent direction. -/
theorem OrdinaryImplicitLimit.derivative_pullback (L : OrdinaryImplicitLimit P)
    (v : Space n) (f : ComplexOrdinaryGerm (Fin.append b root)) :
    (ComplexOrdinaryGerm.directionalDerivative v (L.pullback f)).val =
      ((fun t => fderiv ℝ (ComplexOrdinaryGerm.representative f) (L.realInput t)
        (fderiv ℝ L.realInput t v)) : Germ (𝓝 b) ℂ) :=
  ComplexOrdinaryGerm.directionalDerivative_pullback v L.realInput L.real_analytic L.real_base f

/-- Fixed lifted graph functions with a common cofinal real product room.
Additional continuation information belongs to Lift; erasure retains the
original determination used by the old equations. The determinations are
taken separately in the two signs: each first-band determination is a
determination of the central graph, and the two signs meet only on the
actual real branch, so a point of one sign's first band is not asked in the
other sign's. At chart depth at least one the old equations are known by
their sheets: the tested sheet at a point reads them with an old tag having
the primitive determination of the erased tag, and the first band keeps the
erased tag itself.
Source: 04-calculus.tex:223–241,662–694,816–817,839–846,889–939,998–1004. -/
structure LiftedImplicitGraph (S : RealSquarePacketSystem P)
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem) where
  Lift : Type
  erase : Lift → Tag
  ordinary : OrdinaryImplicitLimit P
  central : LiftedVectorFunction Lift (n + k) q
  central_holomorphic : ∀ r, AnalyticOnNhd ℂ (central.value r) (central.domain r)
  atDepth : Bool → Fin (m + 1) → LiftedVectorFunction Lift (n + k) q
  firstToCentral : ∀ sign, LocalLiftedVectorInclusion
    (atDepth sign S.context.firstBand.castSucc) central
  retained : ∀ sign p r x y, x ∈ (atDepth sign p).domain r →
    y ∈ (atDepth sign p).domain r →
    (∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j)) →
    (∀ j : Fin k, p.val ≤ (F.freeNode j).val → x (Fin.natAdd n j) = y (Fin.natAdd n j)) →
      (atDepth sign p).value r x = (atDepth sign p).value r y
  sheet : ∀ sign (j : Fin m) r y, y ∈ (atDepth sign j.castSucc).domain r →
    ∃ sheet : TestedSheet P sign j y,
      S.context.primitiveLift sheet.lift =
          S.context.primitiveLift (erase ((atDepth sign j.castSucc).tag r)) ∧
        (j = S.context.firstBand → sheet.lift = erase ((atDepth sign j.castSucc).tag r)) ∧
        sheet.graph =ᶠ[𝓝 y] (atDepth sign j.castSucc).value r
  terminal_room : ∀ sign r y, y ∈ (atDepth sign (Fin.last m)).domain r →
    (fun j => y (Fin.castAdd k j)) ∈ ordinary.complexDomain
  terminal_value : ∀ sign r y, y ∈ (atDepth sign (Fin.last m)).domain r →
    (atDepth sign (Fin.last m)).value r y =
      fun j => ordinary.complexInput (fun i => y (Fin.castAdd k i)) (Fin.natAdd n j)
  ordinaryDomain : Set (Space n)
  ordinary_open : IsOpen ordinaryDomain
  ordinary_contains : b ∈ ordinaryDomain
  ordinary_inside : ordinaryDomain ⊆ ordinary.realDomain
  freeDomain : Set (Space k)
  free_open : IsOpen freeDomain
  source_room : ∀ y : Space (n + k),
    packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain →
      y ∈ R.problem.sourceDomain
  realLift : Space (n + k) → Lift
  realLift_fixed : ∀ y : Space (n + k),
    packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain →
    ∃ W : Set (Space (n + k)), IsOpen W ∧ y ∈ W ∧
      ∀ z ∈ W, realLift z = realLift y
  real_lift : ∀ y : Space (n + k),
    packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain →
      erase (realLift y) = S.context.realLift (realOrdinaryGraphInput y (B.value y))
  real_central : ∀ y : Space (n + k),
    packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain →
      ∃ r : VectorRepresentativeAt central (realLift y) (fun j => (y j : ℂ)),
        r.value = fun j => (B.value y j : ℂ)
  /-- Both first-band signs contain the actual original real branch at the real
  points of the room: the real branch is the one actual root of the real
  equation, which the first-band root of each sign continues; away from it the
  first-band roots are solved and continued in each sign separately.
  Source: 04-calculus.tex:233–241,675–687,905–922. -/
  realFirstBand : ∀ sign (y : Space (n + k)),
    packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain →
      ∃ r : VectorRepresentativeAt (atDepth sign S.context.firstBand.castSucc) (realLift y)
        (fun j => (y j : ℂ)), r.value = fun j => (B.value y j : ℂ)
  cofinal : ∀ O : PacketRequest m (n + q) k (Fin.append b root),
    ∃ O' : PacketRequest m (n + q) k (Fin.append b root), O.Refines O' ∧
      ∀ targets : PacketTargets S.context O', ∀ᶠ a in atTop,
        packetOrdinaryInput (eraseGraphState (targets.point a)) ∈ ordinaryDomain ∧
          packetFreeInput (eraseGraphState (targets.point a)) ∈ freeDomain

namespace LiftedImplicitGraph

variable {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} (G : LiftedImplicitGraph S R B)

def realDomain : Set (Space (n + k)) :=
  {y | packetOrdinaryInput y ∈ G.ordinaryDomain ∧ packetFreeInput y ∈ G.freeDomain}

/-- The original primitive determination is preserved exactly. -/
def primitiveLift : G.Lift → S.context.PrimitiveLift := S.context.primitiveLift ∘ G.erase

theorem realDomain_open : IsOpen G.realDomain := by
  change IsOpen {y : Space (n + k) |
    packetOrdinaryInput y ∈ G.ordinaryDomain ∧ packetFreeInput y ∈ G.freeDomain}
  exact (G.ordinary_open.preimage (by unfold packetOrdinaryInput; fun_prop)).inter
    (G.free_open.preimage (by unfold packetFreeInput; fun_prop))

/-- Genuine old real targets prove the new real room is nonempty. -/
theorem realDomain_nonempty (O : PacketRequest m (n + q) k (Fin.append b root)) :
    G.realDomain.Nonempty := by
  obtain ⟨O', _, htargets⟩ := G.cofinal O
  obtain ⟨targets⟩ := S.contextData.regime.targets_nonempty O'
  obtain ⟨a, ha⟩ := Filter.Eventually.exists (htargets targets)
  exact ⟨eraseGraphState (targets.point a), ha⟩

/-- Real central representatives solve the original central equations
at the actual substituted graph inputs. -/
theorem real_equation (y : Space (n + k)) (hy : y ∈ G.realDomain) (i : Fin q) :
    ((S.tuple.core i).realCentral (realOrdinaryGraphInput y (B.value y))
      (R.equation_room y (G.source_room y hy.1 hy.2) (B.value y)
        (R.root_room B (G.source_room y hy.1 hy.2)) i)).value = 0 :=
  R.actual_zero B (G.source_room y hy.1 hy.2) i

/-- Both first-band signs contain the actual original real branch. -/
theorem real_first_band (sign : Bool) (y : Space (n + k)) (hy : y ∈ G.realDomain) :
    ∃ r : VectorRepresentativeAt (G.atDepth sign S.context.firstBand.castSucc)
        (G.realLift y) (fun j => (y j : ℂ)), r.value = fun j => (B.value y j : ℂ) :=
  G.realFirstBand sign y hy.1 hy.2

/-- The actual real central graph supplies the scalar representatives
needed for each solved-coordinate packet. -/
theorem real_coordinate (y : Space (n + k)) (hy : y ∈ G.realDomain) (i : Fin q) :
    ∃ r : RepresentativeAt (G.central.coordinate i) (G.realLift y)
        (fun j => (y j : ℂ)), r.value = (B.value y i : ℂ) := by
  obtain ⟨r, hr⟩ := G.real_central y hy.1 hy.2
  exact ⟨r.coordinate i, congrFun hr i⟩

/-- The new real determination retains the old primitive determination
at the actual original graph input. -/
theorem real_primitive_lift (y : Space (n + k)) (hy : y ∈ G.realDomain) :
    G.primitiveLift (G.realLift y) =
      S.context.primitiveLift (S.context.realLift (realOrdinaryGraphInput y (B.value y))) := by
  change S.context.primitiveLift (G.erase (G.realLift y)) = _
  rw [G.real_lift y hy.1 hy.2]

/-- The tag reading of the tested sheets: at each of its points every graph representative is
read by a tested sheet whose lift is the erased tag itself. It is not part of the graph; it is
the hypothesis of a transfer that keeps the erased tag. -/
def TagSheets : Prop :=
  ∀ sign (j : Fin m) r y, y ∈ (G.atDepth sign j.castSucc).domain r →
    ∃ sheet : TestedSheet P sign j y, sheet.lift = G.erase ((G.atDepth sign j.castSucc).tag r) ∧
      sheet.graph =ᶠ[𝓝 y] (G.atDepth sign j.castSucc).value r

/-- The tag reading of the tested sheets gives their reading by any primitive determination,
with the erased tag itself in any chosen first band. -/
theorem TagSheets.sheet {G : LiftedImplicitGraph S R B} (h : G.TagSheets) {Prim : Type}
    (prim : Tag → Prim) (first : Fin m) :
    ∀ sign (j : Fin m) r y, y ∈ (G.atDepth sign j.castSucc).domain r →
      ∃ sheet : TestedSheet P sign j y,
        prim sheet.lift = prim (G.erase ((G.atDepth sign j.castSucc).tag r)) ∧
          (j = first → sheet.lift = G.erase ((G.atDepth sign j.castSucc).tag r)) ∧
          sheet.graph =ᶠ[𝓝 y] (G.atDepth sign j.castSucc).value r := by
  intro sign j r y hy
  obtain ⟨sheet, lift, graph⟩ := h sign j r y hy
  exact ⟨sheet, congrArg prim lift, fun _ => lift, graph⟩

end LiftedImplicitGraph

variable {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {O : PacketRequest m n k b} {U : PacketTest F n b O}
  {sign : Bool} {band : Fin m} {z : ℂ} {budget : ℝ}
  {selected : FiniteOwningTruncations P sign band budget}
  {N r broadOrder : ℕ} {M L broadConstant C precision : ℝ}

/-- The numerical inner and outer roots are representatives of the
fixed graph functions, including when the outer root is terminal. Their
graph tags carry the primitive determinations of the numerical charts, and
the first band carries the chart's tag itself.
Source: 04-calculus.tex:816–817,839–846,889–939,1006–1087. -/
structure ActualGraphRoomRepresentation (G : LiftedImplicitGraph S R B)
    (V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
      M L broadConstant C precision) where
  inner : (G.atDepth sign band.castSucc).Representative
  inner_contains : U.input z ∈ (G.atDepth sign band.castSucc).domain inner
  inner_lift : G.primitiveLift ((G.atDepth sign band.castSucc).tag inner) =
      S.context.primitiveLift V.inner.chart.lift ∧
    (band = S.context.firstBand →
      G.erase ((G.atDepth sign band.castSucc).tag inner) = V.inner.chart.lift)
  inner_germ : (G.atDepth sign band.castSucc).value inner =ᶠ[𝓝 (U.input z)] V.innerRoot.value
  outer : (G.atDepth sign (owningTailStart band)).Representative
  outer_contains : U.input z ∈ (G.atDepth sign (owningTailStart band)).domain outer
  outer_lift : G.primitiveLift ((G.atDepth sign (owningTailStart band)).tag outer) =
      S.context.primitiveLift V.outer.lift
  outer_germ : (G.atDepth sign (owningTailStart band)).value outer =ᶠ[𝓝 (U.input z)]
    V.outer.outerRoot.value

/-- Numerical room identification preserves every independent inner
root jet, not only the value at the selected scalar sample. -/
theorem ActualGraphRoomRepresentation.inner_jet {G : LiftedImplicitGraph S R B}
    {V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
      M L broadConstant C precision} (D : ActualGraphRoomRepresentation G V)
    (word : List (ComplexDerivativeSlot (n + k))) (i : Fin q) :
    complexIndependentJet word (fun y => (G.atDepth sign band.castSucc).value D.inner y i)
        (U.input z) = complexIndependentJet word (fun y => V.innerRoot.value y i) (U.input z) := by
  have h := D.inner_germ.mono (fun _ h => congrFun h i)
  exact (complexIndependentJet_eventuallyEq h word).self_of_nhds

/-- The outer root has the same full independent jet, including at the
terminal ordinary level. -/
theorem ActualGraphRoomRepresentation.outer_jet {G : LiftedImplicitGraph S R B}
    {V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
      M L broadConstant C precision} (D : ActualGraphRoomRepresentation G V)
    (word : List (ComplexDerivativeSlot (n + k))) (i : Fin q) :
    complexIndependentJet word
        (fun y => (G.atDepth sign (owningTailStart band)).value D.outer y i) (U.input z) =
      complexIndependentJet word (fun y => V.outer.outerRoot.value y i) (U.input z) := by
  have h := D.outer_germ.mono (fun _ h => congrFun h i)
  exact (complexIndependentJet_eventuallyEq h word).self_of_nhds

/-- The original finite source preparation supplies actual graph rooms
with common constants before the member and its sample are selected.
Source: 04-calculus.tex:795–855,889–939,1006–1087. -/
structure ImplicitGraphRoomConstruction (G : LiftedImplicitGraph S R B)
    {K : SheetComparisonTubeConstruction P B.value}
    {T : PacketComplexTrialConstruction S R B K}
    (rooms : FiniteOwningRoomConstruction S R B K T) where
  realize : ∀ (O : PacketRequest m n k b) (budget : ℝ) (N : ℕ), K.order < N →
    ∀ (ι : Type) (A : ControlledPacketTests F b
      (K.plan (T.prepare (rooms.prepare O budget) N)).working ι),
    A.Covers (K.plan (T.prepare (rooms.prepare O budget) N)).comparisons →
    ∀ reference : RealImplicitReferenceFamily S R.problem B A,
    ∀ broadConstant : ℝ, 0 < broadConstant →
      ∃ (H : RateThreshold m) (M L C precision : ℝ) (start : ι → ℝ),
        1 ≤ M ∧ 1 ≤ L ∧ 0 < C ∧ 0 < precision ∧
        (∀ i, max (reference.start i) (A.test i).workingAnchor ≤ start i) ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ i sign band z, z ∈ ((A.test i).geometry.room sign band).fringe →
          start i < z.re → 0 < signedHeight sign z →
          A.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
          ∃ V : ActualFiniteOwningPair S R B (A.test i) sign band z budget
              (rooms.selected O budget sign band) N O.jetOrder K.tubeOrder M L broadConstant C precision,
            Nonempty (ActualGraphRoomRepresentation G V)

end Hilbert16.Blueprint
