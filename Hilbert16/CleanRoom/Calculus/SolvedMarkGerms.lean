import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The solved cores at the marks of the free paths

A flag evaluation of a carried family of a solved chart can carry other marks than those of the free paths of its
tests: in a band past the first, a recorded sheet of the graph belongs to a nearby free path, which agrees with the
path of the test only in the free nodes from the band on. Far out, the sheet of the band has the same germ at the
mark of the evaluation and at the mark of the free path, and the old scalars are read at the two erased marks. So
every core pulled by label from an old scalar which is read at the old marks is read at the marks of the solved
chart. This file states the property; the graph pays it.
Source: `02-flags.tex:659–697`; `03-separation.tex:91–112,1211–1218`;
`04-calculus.tex:90–109,141–158,223–241,663–713,905–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

/-- Every representative of a vector function at the first mark has one with the same germ at the second mark. -/
def SameVectorGermAt {Lift : Type} {d e : ℕ} (g : LiftedVectorFunction Lift d e) (t t' : Lift)
    (y : ComplexSpace d) : Prop :=
  ∀ r : VectorRepresentativeAt g t y, ∃ r' : VectorRepresentativeAt g t' y,
    g.value r.representative =ᶠ[𝓝 y] g.value r'.representative

/-- Germs pass through the pullback along a graph: when the graph has the same germ at two lifts and the scalar has
the same germ at the erased lifts at the graph input, the pullback has the same germ at the two lifts. -/
theorem SameGermAt.pullback {Lift Tag : Type} {n k q : ℕ} (Gv : LiftedVectorFunction Lift (n + k) q)
    (erase : Lift → Tag) (f : LiftedFunction Tag ((n + q) + k)) {t t' : Lift} {y : ComplexSpace (n + k)}
    (graph : SameVectorGermAt Gv t t' y)
    (scalar : ∀ r : VectorRepresentativeAt Gv t y,
      SameGermAt f (erase t) (erase t') (ordinaryGraphInput y (Gv.value r.representative y))) :
    SameGermAt (Gv.pullback erase f) t t' y := by
  intro r
  let rg : VectorRepresentativeAt Gv t y := ⟨r.representative.graph, r.contains.1, r.same_lift⟩
  obtain ⟨rg', germG⟩ := graph rg
  let rs : RepresentativeAt f (erase t) (ordinaryGraphInput y (Gv.value rg.representative y)) :=
    ⟨r.representative.scalar, r.contains.2, r.representative.same_lift.trans (congrArg erase r.same_lift)⟩
  obtain ⟨rs', germS⟩ := scalar rg rs
  have atY : Gv.value rg.representative y = Gv.value rg'.representative y := germG.eq_of_nhds
  have inDomain : ordinaryGraphInput y (Gv.value rg'.representative y) ∈ f.domain rs'.representative := by
    rw [← atY]
    exact rs'.contains
  refine ⟨⟨⟨rg'.representative, rs'.representative, rs'.same_lift.trans (congrArg erase rg'.same_lift.symm)⟩,
    ⟨rg'.contains, inDomain⟩, rg'.same_lift⟩, ?_⟩
  have cont : ContinuousAt (Gv.graphInput rg.representative) y :=
    (Gv.graphInput_smooth rg.representative).continuousOn.continuousAt
      ((Gv.domain_open rg.representative).mem_nhds rg.contains)
  have h1 : ∀ᶠ w in 𝓝 y, f.value rs.representative (Gv.graphInput rg.representative w) =
      f.value rs'.representative (Gv.graphInput rg.representative w) := cont.tendsto.eventually germS
  have h2 : ∀ᶠ w in 𝓝 y, Gv.graphInput rg.representative w = Gv.graphInput rg'.representative w :=
    germG.mono fun w hw => by simp only [LiftedVectorFunction.graphInput, hw]
  filter_upwards [h1, h2] with w hw1 hw2
  show f.value rs.representative (Gv.graphInput rg.representative w) =
    f.value rs'.representative (Gv.graphInput rg'.representative w)
  rw [hw1, hw2]

section Bands

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Functions of the bands read at the marks of the free paths: on every angular family which the chart carries, with
any flag evaluations, far out in the room of each band every function of the band has the same germ at the lift of the
evaluation and at the mark of the free path. Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:90–109,223–241`. -/
def FunctionsReadAtMarks {C : PacketCore Tag F n b} {κ : Fin m → Type} (chart : Hilbert16.Blueprint.FamilyCarrier C)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (f : Bool → (j : Fin m) → κ j → LiftedFunction Tag (n + k)) : Prop :=
  ∀ (W : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b W ι), A.InAngularRooms → chart.Carries A →
    ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i), ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → far.Ready (A.test i).path z.re →
        ∀ x : κ j, SameGermAt (f sign j x) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j)
          ((A.test i).input z)

/-- The functions of a scalar in one band: its raw functions and those of its backgrounds in the depth of the band, its
backgrounds and its logarithms. -/
inductive BandFunction (m : ℕ) (j : Fin m) : Type
  | raw (α : PacketLabel m) (depth : α.1.val = j.val)
  | backgroundRaw (l : Fin m) (α : PacketLabel m) (depth : α.1.val = j.val)
  | background (l : Fin m)
  | logarithm (l : Fin m)

/-- The functions of a scalar in one band, by index. -/
def bandFunctions (K : PacketCore Tag F n b) (sign : Bool) (j : Fin m) : BandFunction m j → LiftedFunction Tag (n + k)
  | .raw α _ => K.raw sign α
  | .backgroundRaw l α _ => (K.backgroundAtlas l).raw sign α
  | .background l => K.background sign j l
  | .logarithm l => K.logarithm sign j l

/-- Same germs of a scalar in a band are same germs of each function of the band. -/
theorem sameGerms_bands {K : PacketCore Tag F n b} {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)}
    (same : SameGerms K sign j t t' y) : ∀ x, SameGermAt (bandFunctions K sign j x) t t' y
  | .raw α depth => same.raw α depth
  | .backgroundRaw l α depth => same.backgroundRaw l α depth
  | .background l => same.background l
  | .logarithm l => same.logarithm l

/-- Same germs of each function of a band are same germs of the scalar in the band. -/
theorem sameGerms_of_bands {K : PacketCore Tag F n b} {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)}
    (same : ∀ x, SameGermAt (bandFunctions K sign j x) t t' y) : SameGerms K sign j t t' y :=
  ⟨fun α depth => same (.raw α depth), fun l α depth => same (.backgroundRaw l α depth), fun l => same (.background l),
    fun l => same (.logarithm l)⟩

/-- A scalar read at the marks has the functions of its bands read at the marks. -/
theorem readsAtMarks_bands {C K : PacketCore Tag F n b} {chart : Hilbert16.Blueprint.FamilyCarrier C}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} (reads : ReadsAtMarks chart mark K) :
    FunctionsReadAtMarks chart mark (bandFunctions K) := by
  intro W ι A angular carried seed
  obtain ⟨far, common, same⟩ := reads A angular carried seed
  exact ⟨far, common, fun i sign j z here ready => sameGerms_bands (same i sign j z here ready)⟩

end Bands

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- A core pulled by label has the same germs in a band at two lifts when the sheet of the band has, and when the
labels and the old scalar have the same germs at the erased lifts at the graph input of each sheet value. -/
theorem labelCore_sameGerms (G : LiftedImplicitGraph S R B) (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark)
    (C : PacketCore Tag F (n + q) (Fin.append b u)) (Φ : LabelFunctions G C.toPacketAtlas)
    (Ψ : ∀ l, LabelFunctions G (C.backgroundAtlas l))
    (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
    (positive : ∀ l, (Ψ l).tree.array.IsPositive)
    (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
    {sign : Bool} {j : Fin m} {t t' : G.Lift} {y : ComplexSpace (n + k)}
    (graph : SameVectorGermAt (G.atDepth sign j.castSucc) t t' y)
    (scalars : ∀ r : VectorRepresentativeAt (G.atDepth sign j.castSucc) t y,
      (∀ α : PacketLabel m, α.1.val = j.val → SameGermAt (Φ.raw sign α) (G.erase t) (G.erase t')
          (ordinaryGraphInput y ((G.atDepth sign j.castSucc).value r.representative y))) ∧
        (∀ l (α : PacketLabel m), α.1.val = j.val → SameGermAt ((Ψ l).raw sign α) (G.erase t) (G.erase t')
          (ordinaryGraphInput y ((G.atDepth sign j.castSucc).value r.representative y))) ∧
        SameGerms C sign j (G.erase t) (G.erase t')
          (ordinaryGraphInput y ((G.atDepth sign j.castSucc).value r.representative y))) :
    SameGerms (labelCore G D path C Φ Ψ zero positive nonnegative inside marks) sign j t t' y := by
  have depth (α : PacketLabel m) (hα : α.1.val = j.val) : α.1 = j.castSucc := Fin.ext (by simpa using hα)
  refine ⟨fun α hα => ?_, fun l α hα => ?_, fun l => ?_, fun l => ?_⟩
  · change SameGermAt ((labelAtlas G Φ).raw sign α) t t' y
    rw [labelAtlas_raw_of_ne G Φ sign (by rw [depth α hα]; exact (Fin.castSucc_lt_last j).ne), depth α hα]
    exact SameGermAt.pullback _ _ _ graph fun r => (scalars r).1 α hα
  · change SameGermAt ((labelAtlas G (Ψ l)).raw sign α) t t' y
    rw [labelAtlas_raw_of_ne G (Ψ l) sign (by rw [depth α hα]; exact (Fin.castSucc_lt_last j).ne), depth α hα]
    exact SameGermAt.pullback _ _ _ graph fun r => (scalars r).2.1 l α hα
  · exact SameGermAt.pullback _ _ _ graph fun r => (scalars r).2.2.background l
  · exact SameGermAt.pullback _ _ _ graph fun r => (scalars r).2.2.logarithm l

/-- The owning derivative symbols of the context in the unknowns of the nodes before a band, by index: a node before
the band, an unknown, its part and a label of the depth of the band. -/
abbrev SymbolIndex (m q : ℕ) (j : Fin m) : Type :=
  {i : Fin m // i.val < j.val} × Fin q × Bool × {α : PacketLabel m // α.1.val = j.val}

open Hilbert16.RetestCompatibility.DerivativePassive in
/-- The raw functions of the owning derivative symbols of the context in the unknowns, in the depth of a band.
Source: `04-calculus.tex:356–402`. -/
def symbolRaws (S : RealSquarePacketSystem P) (sign : Bool) (j : Fin m) (s : SymbolIndex m q j) :
    LiftedFunction Tag ((n + q) + k) :=
  (retainedSymbols S.context S.contextData s.1.val (unknownDerivativeSlot n k s.2.1 s.2.2.1)).atlas.raw sign s.2.2.2.val

/-- The labels of an old scalar are read at two marks wherever the context, the equations, the owning symbols and the
scalar are: the raw functions of the scalar and of its backgrounds given by label, in the depth of a band, have the same
germs at the two marks. -/
def LabelsReadAt (G : LiftedImplicitGraph S R B) (C : PacketCore Tag F (n + q) (Fin.append b u))
    (Φ : LabelFunctions G C.toPacketAtlas) (Ψ : ∀ l, LabelFunctions G (C.backgroundAtlas l)) : Prop :=
  ∀ sign (j : Fin m) (t t' : Tag) (x : ComplexSpace ((n + q) + k)),
    SameGerms S.context sign j t t' x → (∀ r : Fin q, SameGerms (P.equation r) sign j t t' x) →
      (∀ s : SymbolIndex m q j, SameGermAt (symbolRaws S sign j s) t t' x) → SameGerms C sign j t t' x →
      (∀ α : PacketLabel m, α.1.val = j.val → SameGermAt (Φ.raw sign α) t t' x) ∧
        ∀ l (α : PacketLabel m), α.1.val = j.val → SameGermAt ((Ψ l).raw sign α) t t' x

/-- **SameGerms** for a graph and a served chart of a solved core. When the context, the equations and the owning
symbols are read at the marks of the old chart, every core pulled by label over a real room of the graph from an old
scalar which is read at the old marks, with labels read where the context, the equations, the owning symbols and the
scalar are, is read at the marks of the solved chart: on every angular
family which the solved chart carries, with any flag evaluations, far out in the room of each band, its functions
have the same germs at the lift of the evaluation and at the mark of the free path.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:90–109,141–158,223–241,663–713,905–1004`. -/
def SolvedReadsAtMarks (G : LiftedImplicitGraph S R B) (V : ServedChart S.context) {C' : PacketCore G.Lift F n b}
    (V' : ServedChart C') : Prop :=
  ReadsAtMarks V.carrier V.mark S.context → (∀ r : Fin q, ReadsAtMarks V.carrier V.mark (P.equation r)) →
    FunctionsReadAtMarks V.carrier V.mark (symbolRaws S) →
    ∀ (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u))
      (Φ : LabelFunctions G C.toPacketAtlas) (Ψ : ∀ l, LabelFunctions G (C.backgroundAtlas l))
      (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
      (positive : ∀ l, (Ψ l).tree.array.IsPositive)
      (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
      (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
      (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)),
      ReadsAtMarks V.carrier V.mark C → LabelsReadAt G C Φ Ψ →
        ReadsAtMarks V'.carrier V'.mark (labelCore G D path C Φ Ψ zero positive nonnegative inside marks)

/-- **The sheets at the marks**, the part of SameGerms which reads the graph alone: on every angular family which the
solved chart carries, with any flag evaluations, far out in the room of each band, the sheet of the depth of the band
has the same germ at the lift of the evaluation and at the mark of the free path, and every function of the bands read
at the old marks has the same germ at the two erased lifts, at the graph input of every sheet value there.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:90–109,223–241,663–713,905–1004`. -/
def SheetsAtMarks (G : LiftedImplicitGraph S R B) (V : ServedChart S.context) {C' : PacketCore G.Lift F n b}
    (V' : ServedChart C') : Prop :=
  ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι), A.InAngularRooms → V'.carrier.Carries A →
    ∀ seed : ∀ i, PacketFlagEvaluation C' (A.test i), ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → far.Ready (A.test i).path z.re →
        SameVectorGermAt (G.atDepth sign j.castSucc) ((seed i).lift sign j) (V'.mark (A.test i).path.freeLog sign j)
            ((A.test i).input z) ∧
          ∀ (κ : Fin m → Type) (f : Bool → (j : Fin m) → κ j → LiftedFunction Tag ((n + q) + k)),
            FunctionsReadAtMarks V.carrier V.mark f →
            ∀ r : VectorRepresentativeAt (G.atDepth sign j.castSucc) ((seed i).lift sign j) ((A.test i).input z),
              ∀ s : κ j, SameGermAt (f sign j s) (G.erase ((seed i).lift sign j))
                (G.erase (V'.mark (A.test i).path.freeLog sign j))
                (ordinaryGraphInput ((A.test i).input z)
                  ((G.atDepth sign j.castSucc).value r.representative ((A.test i).input z)))

/-- SameGerms follows from the sheets at the marks: the germs of a core pulled by label are composed of those of the
sheet and those of the labels and the scalar at the erased lifts.
Source: `04-calculus.tex:90–109,223–241,998–1004`. -/
theorem SolvedReadsAtMarks.of_sheets {G : LiftedImplicitGraph S R B} {V : ServedChart S.context}
    {C' : PacketCore G.Lift F n b} {V' : ServedChart C'} (h : SheetsAtMarks G V V') : SolvedReadsAtMarks G V V' := by
  intro ctxReads eqReads symReads D Mark path C Φ Ψ zero positive nonnegative inside marks CReads labels W ι A angular
    carried seed
  obtain ⟨far, common, sheets⟩ := h A angular carried seed
  refine ⟨far, common, fun i sign j z here ready => ?_⟩
  obtain ⟨graph, old⟩ := sheets i sign j z here ready
  refine labelCore_sameGerms G D path C Φ Ψ zero positive nonnegative inside marks graph fun r => ?_
  obtain ⟨raws, backgroundRaws⟩ := labels sign j _ _ _
    (sameGerms_of_bands fun x => old _ _ (readsAtMarks_bands ctxReads) r x)
    (fun c => sameGerms_of_bands fun x => old _ _ (readsAtMarks_bands (eqReads c)) r x)
    (fun s => old _ _ symReads r s)
    (sameGerms_of_bands fun x => old _ _ (readsAtMarks_bands CReads) r x)
  exact ⟨raws, backgroundRaws, sameGerms_of_bands fun x => old _ _ (readsAtMarks_bands CReads) r x⟩

#print axioms SameGermAt.pullback
#print axioms sameGerms_bands
#print axioms sameGerms_of_bands
#print axioms readsAtMarks_bands
#print axioms labelCore_sameGerms
#print axioms SolvedReadsAtMarks.of_sheets

end Hilbert16.CleanRoom
