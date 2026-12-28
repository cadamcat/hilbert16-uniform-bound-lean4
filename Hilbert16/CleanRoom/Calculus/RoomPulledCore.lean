import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A pulled core on a real room of its own

The sheets of a graph and its central germ do not depend on the room of the graph. A core pulled back along them can
therefore take any open product room on which a real analytic branch is read by the first-band sheets and the central
germ at a locally fixed mark; its raws, backgrounds, logarithms and tree are those of the pulled core, its real data are
the old ones at the real graph input of that branch. The room of the graph with its own branch is one such room.
Source: `04-calculus.tex:90–158,210–241,905–953,998–1004,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- An open product room with a real analytic branch, read by the first-band sheets and the central germ of a graph
at a locally fixed mark. Source: `04-calculus.tex:93–109,233–241,675–687,905–922`. -/
structure PullRoom (G : LiftedImplicitGraph S R B) where
  ordinaryDomain : Set (Space n)
  ordinary_open : IsOpen ordinaryDomain
  ordinary_contains : b ∈ ordinaryDomain
  freeDomain : Set (Space k)
  free_open : IsOpen freeDomain
  value : Space (n + k) → Space q
  analytic : ∀ y, packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain → AnalyticAt ℝ value y
  realLift : Space (n + k) → G.Lift
  realLift_fixed : ∀ y, packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain →
    ∃ W : Set (Space (n + k)), IsOpen W ∧ y ∈ W ∧ ∀ z ∈ W, realLift z = realLift y
  real_central : ∀ y, packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain →
    ∃ r : VectorRepresentativeAt G.central (realLift y) (complexify y), r.value = complexify (value y)
  realFirstBand : ∀ sign y, packetOrdinaryInput y ∈ ordinaryDomain → packetFreeInput y ∈ freeDomain →
    ∃ r : VectorRepresentativeAt (G.atDepth sign S.context.firstBand.castSucc) (realLift y) (complexify y),
      r.value = complexify (value y)

namespace PullRoom

variable {G : LiftedImplicitGraph S R B} (D : PullRoom G)

def realDomain : Set (Space (n + k)) :=
  {y | packetOrdinaryInput y ∈ D.ordinaryDomain ∧ packetFreeInput y ∈ D.freeDomain}

theorem realDomain_open : IsOpen D.realDomain :=
  (D.ordinary_open.preimage (by unfold packetOrdinaryInput; fun_prop)).inter
    (D.free_open.preimage (by unfold packetFreeInput; fun_prop))

end PullRoom

/-- The room of a graph with its own branch. -/
def graphPullRoom (G : LiftedImplicitGraph S R B) : PullRoom G where
  ordinaryDomain := G.ordinaryDomain
  ordinary_open := G.ordinary_open
  ordinary_contains := G.ordinary_contains
  freeDomain := G.freeDomain
  free_open := G.free_open
  value := B.value
  analytic y h₁ h₂ := B.analytic y (G.source_room y h₁ h₂)
  realLift := G.realLift
  realLift_fixed := G.realLift_fixed
  real_central := G.real_central
  realFirstBand := G.realFirstBand

variable (G : LiftedImplicitGraph S R B) (D : PullRoom G)

/-- The first-band sheet of either sign reads the branch at every point of the room. -/
theorem roomFirstSheet (C : PacketCore Tag F (n + q) (Fin.append b u)) (sign : Bool) {y : Space (n + k)}
    (hy : y ∈ D.realDomain) :
    ∃ r : VectorRepresentativeAt (G.atDepth sign C.firstBand.castSucc) (D.realLift y) (complexify y),
      r.value = complexify (D.value y) := by
  have e : C.firstBand.castSucc = S.context.firstBand.castSucc :=
    Fin.ext (by simp [C.firstBand_zero, S.context.firstBand_zero])
  rw [e]
  exact D.realFirstBand sign y hy.1 hy.2

/-- The root sheet of either sign reads the branch at every point of the room. -/
theorem roomRootSheet (sign : Bool) {y : Space (n + k)} (hy : y ∈ D.realDomain) :
    ∃ r : VectorRepresentativeAt (G.atDepth sign (PacketLabel.root m).1) (D.realLift y) (complexify y),
      r.value = complexify (D.value y) := by
  rw [root_depth]
  exact D.realFirstBand sign y hy.1 hy.2

/-- An old representative at the real graph input of the branch, read on a sheet through the branch. -/
def roomPull {V : LiftedVectorFunction G.Lift (n + k) q} {f : LiftedFunction Tag ((n + q) + k)} {old : Tag}
    {y : Space (n + k)} (g : VectorRepresentativeAt V (D.realLift y) (complexify y))
    (hg : g.value = complexify (D.value y))
    (s : RepresentativeAt f old (complexify (realOrdinaryGraphInput y (D.value y))))
    (hl : old = G.erase (D.realLift y)) : RepresentativeAt (V.pullback G.erase f) (D.realLift y) (complexify y) :=
  g.pullback (recastAt s (by rw [hg, graphInput_complexify]) hl)

theorem roomPull_value {V : LiftedVectorFunction G.Lift (n + k) q} {f : LiftedFunction Tag ((n + q) + k)}
    {old : Tag} {y : Space (n + k)} (g : VectorRepresentativeAt V (D.realLift y) (complexify y))
    (hg : g.value = complexify (D.value y))
    (s : RepresentativeAt f old (complexify (realOrdinaryGraphInput y (D.value y))))
    (hl : old = G.erase (D.realLift y)) : (roomPull G D g hg s hl).value = s.value := by
  unfold roomPull
  rw [VectorRepresentativeAt.pullback_value, recastAt_value]

/-- An old core pulled back along the sheets of a graph, on a real room with its branch.
Source: `04-calculus.tex:90–158,210–241,905–953,998–1004,1068–1105`. -/
def pulledCoreOn {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u))
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)) :
    PacketCore G.Lift F n b where
  toPacketAtlas := pulledAtlas G C.toPacketAtlas
  PrimitiveLift := C.PrimitiveLift × Mark
  primitiveLift t := (C.primitiveLift (G.erase t), path t)
  backgroundAtlas l := pulledAtlas G (C.backgroundAtlas l)
  background_positive l sign ν hν := by
    change G.ordinary.pullback (((C.backgroundAtlas l).tree.array sign).coeff ν) = 0
    rw [C.background_positive l sign ν hν, map_zero]
  background_nonnegative_children := C.background_nonnegative_children
  background sign j l := (G.atDepth sign j.castSucc).pullback G.erase (C.background sign j l)
  background_raw_identity sign j l := by
    have e : (pulledAtlas G (C.backgroundAtlas l)).raw sign ⟨j.castSucc, 0⟩ =
        (G.atDepth sign j.castSucc).pullback G.erase ((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩) :=
      pulledAtlas_raw_of_ne G _ sign (Fin.castSucc_lt_last j).ne
    rw [e, C.background_raw_identity]
  background_independent sign j l := LiftedVectorFunction.pullback_independent _ _ _ _ _
    (C.background_independent sign j l) fun r x y hx hy hord hfree =>
      G.retained sign j.castSucc r x y hx hy hord hfree
  logarithm sign j l := (G.atDepth sign j.castSucc).pullback G.erase (C.logarithm sign j l)
  flag_identity := by
    intro sign j lift x L Bk
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
    · exact ⟨fun l => (hm.false (F.freeNode l)).elim, fun i => (hm.false i).elim⟩
    obtain ⟨Pt, hPt⟩ : ∃ Pt, ordinaryGraphInput x
        ((G.atDepth sign j.castSucc).value (L i₀).representative.graph x) = Pt := ⟨_, rfl⟩
    have imgL (i : Fin m) :
        ordinaryGraphInput x ((G.atDepth sign j.castSucc).value (L i).representative.graph x) = Pt := by
      rw [← hPt, (G.atDepth sign j.castSucc).overlap _ _ ((L i).same_lift.trans (L i₀).same_lift.symm)
        ⟨(L i).contains.1, (L i₀).contains.1⟩]
    have imgB (i : Fin m) :
        ordinaryGraphInput x ((G.atDepth sign j.castSucc).value (Bk i).representative.graph x) = Pt := by
      rw [← hPt, (G.atDepth sign j.castSucc).overlap _ _ ((Bk i).same_lift.trans (L i₀).same_lift.symm)
        ⟨(Bk i).contains.1, (L i₀).contains.1⟩]
    let L' (i : Fin m) : RepresentativeAt (C.logarithm sign j i) (G.erase lift) Pt :=
      ⟨(L i).representative.scalar, by rw [← imgL i]; exact (L i).contains.2,
        (L i).representative.same_lift.trans (congrArg G.erase (L i).same_lift)⟩
    let B' (i : Fin m) : RepresentativeAt (C.background sign j i) (G.erase lift) Pt :=
      ⟨(Bk i).representative.scalar, by rw [← imgB i]; exact (Bk i).contains.2,
        (Bk i).representative.same_lift.trans (congrArg G.erase (Bk i).same_lift)⟩
    have vL (i : Fin m) : (L i).value = (L' i).value := by
      change (C.logarithm sign j i).value (L i).representative.scalar
          (ordinaryGraphInput x ((G.atDepth sign j.castSucc).value (L i).representative.graph x)) =
        (C.logarithm sign j i).value (L i).representative.scalar Pt
      rw [imgL i]
    have vB (i : Fin m) : (Bk i).value = (B' i).value := by
      change (C.background sign j i).value (Bk i).representative.scalar
          (ordinaryGraphInput x ((G.atDepth sign j.castSucc).value (Bk i).representative.graph x)) =
        (C.background sign j i).value (Bk i).representative.scalar Pt
      rw [imgB i]
    obtain ⟨h1, h2⟩ := C.flag_identity sign j (G.erase lift) Pt L' B'
    refine ⟨fun l => ?_, fun i hi => ?_⟩
    · rw [vL, h1 l, ← hPt, graphInput_free]
    · rw [vL, h2 i hi]
      simp only [vL, vB]
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := D.realDomain
  realDomain_open := D.realDomain_open
  ordinaryDomain := D.ordinaryDomain
  ordinaryDomain_open := D.ordinary_open
  ordinary_contains := D.ordinary_contains
  freeDomain := D.freeDomain
  freeDomain_open := D.free_open
  real_domain_product _ := Iff.rfl
  realLift := D.realLift
  realLift_locally_fixed x hx := by
    obtain ⟨W, hW, xW, fixed⟩ := D.realLift_fixed x hx.1 hx.2
    exact ⟨W ∩ D.realDomain, hW.inter D.realDomain_open, ⟨xW, hx⟩, fun y hy => ⟨hy.2, fixed y hy.1⟩⟩
  realCentral x hx := roomPull G D (D.real_central x hx.1 hx.2).choose (D.real_central x hx.1 hx.2).choose_spec
    (C.realCentral _ (inside x hx)) (marks x hx)
  realRawRoot sign x hx := by
    obtain ⟨g, hg⟩ := roomRootSheet G D sign hx
    obtain ⟨s⟩ := C.realRawRoot sign _ (inside x hx)
    have e : (pulledAtlas G C.toPacketAtlas).raw sign (PacketLabel.root m) =
        (G.atDepth sign (PacketLabel.root m).1).pullback G.erase (C.raw sign (PacketLabel.root m)) :=
      pulledAtlas_raw_of_ne G _ sign (root_ne_last S)
    rw [e]
    exact ⟨roomPull G D g hg s (marks x hx)⟩
  realFunction y := C.realFunction (realOrdinaryGraphInput y (D.value y))
  realFunction_analytic y hy := (C.realFunction_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (D.value z))
    (analyticAt_realOrdinaryGraphInput (D.analytic y hy.1 hy.2))
  realFunction_identity x hx := (roomPull_value G D _ _ _ _).trans (C.realFunction_identity _ _)
  realLogarithm x hx i := roomPull G D (roomFirstSheet G D C true hx).choose (roomFirstSheet G D C true hx).choose_spec
    (C.realLogarithm _ (inside x hx) i) (marks x hx)
  realBackground x hx i := roomPull G D (roomFirstSheet G D C true hx).choose
    (roomFirstSheet G D C true hx).choose_spec (C.realBackground _ (inside x hx) i) (marks x hx)
  realScaleFunction y := C.realScaleFunction (realOrdinaryGraphInput y (D.value y))
  realScale_analytic y hy := (C.realScale_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (D.value z))
    (analyticAt_realOrdinaryGraphInput (D.analytic y hy.1 hy.2))
  realScale_identity x hx i := by
    refine (C.realScale_identity _ (inside x hx) i).trans ?_
    exact congrArg (fun v : ℂ => Real.exp v.re) (roomPull_value G D _ _ _ _).symm
  realBackgroundFunction y := C.realBackgroundFunction (realOrdinaryGraphInput y (D.value y))
  realBackground_analytic y hy := (C.realBackground_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (D.value z))
    (analyticAt_realOrdinaryGraphInput (D.analytic y hy.1 hy.2))
  realBackground_identity x hx i := (roomPull_value G D _ _ _ _).trans (C.realBackground_identity _ _ i)
  real_logarithm_values x hx i :=
    (congrArg Complex.im (roomPull_value G D _ _ _ _)).trans (C.real_logarithm_values _ _ i)
  real_background_values x hx i :=
    (congrArg Complex.im (roomPull_value G D _ _ _ _)).trans (C.real_background_values _ _ i)
  real_background_bounded := by
    obtain ⟨M, M0, hM⟩ := C.real_background_bounded
    exact ⟨M, M0, fun x hx i => (congrArg (‖·‖) (roomPull_value G D _ _ _ _)).trans_le (hM _ _ i)⟩
  Cutoff := C.Cutoff
  cutoff c := G.central.pullback G.erase (C.cutoff c)
  cutoff_real c := LiftedVectorFunction.pullback_cutoff _ _ _ (C.cutoff_real c)


/-- The pullbacks of the backgrounds and logarithms of an old core are those of the core pulled on any room. -/
theorem pulledCoreOn_background {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u))
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)) :
    (pulledCoreOn G D path C inside marks).background =
      fun sign j l => (G.atDepth sign j.castSucc).pullback G.erase (C.background sign j l) := rfl

theorem pulledCoreOn_logarithm {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u))
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)) :
    (pulledCoreOn G D path C inside marks).logarithm =
      fun sign j l => (G.atDepth sign j.castSucc).pullback G.erase (C.logarithm sign j l) := rfl

/-- On the room of the graph with its own branch the core is the pulled core. -/
theorem pulledCoreOn_graph {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u))
    (inside : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ G.realDomain, C.realLift (realOrdinaryGraphInput y (B.value y)) = G.erase (G.realLift y)) :
    pulledCoreOn G (graphPullRoom G) path C inside marks = pulledCore G path C inside marks := rfl

#print axioms pulledCoreOn
#print axioms pulledCoreOn_graph

end Hilbert16.CleanRoom.Stage
