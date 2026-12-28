import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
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
import Hilbert16.CleanRoom.Calculus.GraphSampleGerms
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
import Hilbert16.CleanRoom.Calculus.RecursiveRawGraft
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Flag germs of any seed on the pulled-back frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

private theorem seed_atom {Lift : Type} {new : LiftedFunction Lift (n + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)} (eval : LiftedEvaluation new D input)
    {z : ℂ} (inside : z ∈ D) {lift : Lift} (mark : eval.lift = lift) :
    ∃ r : RepresentativeAt new lift (input z),
      ∀ word, eval.jet word z = complexIndependentJet word (new.value r.representative) (input z) := by
  obtain ⟨r, jets⟩ := eval.sample_representative inside
  exact ⟨⟨r.representative, r.contains, r.same_lift.trans mark⟩, jets⟩

/-- Equal graph germs and a common erased determination identify the old raw compositions.
The output marks may carry different continuation records.
Source: `04-calculus.tex:95–109,223–241,998–1004,1068–1087`. -/
theorem RawGermOnGraph.agrees_of_graph_germ {Lift : Type} {levels : LiftedVectorFunction Lift (n + k) q}
    {erase : Lift → Tag} {old : LiftedFunction Tag ((n + q) + k)}
    {new : LiftedFunction Lift (n + k)} {a b : Lift} {y : ComplexSpace (n + k)}
    {s : VectorRepresentativeAt levels a y} {t : VectorRepresentativeAt levels b y}
    {r : RepresentativeAt new a y} {r' : RepresentativeAt new b y}
    (first : RawGermOnGraph erase old new s r) (second : RawGermOnGraph erase old new t r')
    (mark : erase a = erase b)
    (sheet : levels.value s.representative =ᶠ[𝓝 y] levels.value t.representative) :
    new.value r.representative =ᶠ[𝓝 y] new.value r'.representative := by
  obtain ⟨u, hu⟩ := first
  obtain ⟨v, hv⟩ := second
  let input := levels.graphInput s.representative
  have cont : ContinuousAt input y :=
    (levels.graphInput_smooth _).continuousOn.continuousAt
      ((levels.domain_open _).mem_nhds s.contains)
  have h₁ : input y ∈ old.domain u.representative := u.contains
  have h₂ : input y ∈ old.domain v.representative := by
    change ordinaryGraphInput y (levels.value s.representative y) ∈ old.domain v.representative
    rw [sheet.eq_of_nhds]
    exact v.contains
  refine hu.trans (Filter.EventuallyEq.trans ?_ hv.symm)
  filter_upwards [sheet, cont.eventually ((old.domain_open _).mem_nhds h₁),
    cont.eventually ((old.domain_open _).mem_nhds h₂)] with x hx hx₁ hx₂
  have equal := old.overlap u.representative v.representative
    (u.same_lift.trans (mark.trans v.same_lift.symm)) ⟨hx₁, hx₂⟩
  exact equal.trans (congrArg (fun z => old.value v.representative (ordinaryGraphInput x z)) hx)

/-- Local germ agreement on the entire tested domain transports the evaluation to the
requested mark with exactly the original independent jets.
Source: `04-calculus.tex:95–109,223–241,927–939`. -/
theorem evaluation_at_seed_mark {g : LiftedFunction Tag (n + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)} (E : LiftedEvaluation g D input)
    (openD : IsOpen D) (continuous : ContinuousOn input D) (mark : Tag)
    (germs : ∀ z ∈ D, ∃ (r : RepresentativeAt g E.lift (input z))
      (r' : RepresentativeAt g mark (input z)),
      g.value r.representative =ᶠ[𝓝 (input z)] g.value r'.representative) :
    ∃ E' : LiftedEvaluation g D input, E'.lift = mark ∧ E'.jet = E.jet := by
  have cover : ∀ z ∈ D, Nonempty (RepresentativeAt g mark (input z)) := by
    intro z hz
    obtain ⟨_, r', _⟩ := germs z hz
    exact ⟨r'⟩
  let base := g.evaluationOfPointCoverage D openD input continuous mark cover
  have jets (z : ℂ) (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k))) :
      E.jet word z = base.jet word z := by
    obtain ⟨r, r', germ⟩ := germs z hz
    exact (Hilbert16.PacketCalculus.evaluation_jet_at_representative E hz r word).trans
      ((complexIndependentJet_eventuallyEq germ word).eq_of_nhds.trans
        (g.evaluationOfPointCoverage_jet D openD input continuous mark cover hz r' word).symm)
  refine ⟨⟨mark, E.jet, ?_⟩, rfl, rfl⟩
  intro z hz
  obtain ⟨W, r, hW, hzW, lift, localReads⟩ := base.locally_represented z hz
  refine ⟨W, r, hW, hzW, lift, fun w hw => ⟨(localReads w hw).1, fun word => ?_⟩⟩
  exact (jets w hw.2 word).trans ((localReads w hw).2 word)

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph S room branch} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {library : OldImplicitTailLibrary S tails basis}
  {atlas : ImplicitTailAtlases library graph} {packet : ImplicitGraphPacketAtlases atlas}
  {Q : RealPacketField Tag F (n + q) (Fin.append b u)} {Z : PacketCore graph.Lift F n b}

/-- At any seed mark, all its band backgrounds and logarithms read the same local graph
representative and their old germs. Every identity is at the seed's own input and mark.
Source: `04-calculus.tex:95–109,141–158,223–241,998–1004,1068–1087`. -/
theorem Stage.graphSlot.seed_germs (slot : Stage.graphSlot packet Q Z)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (seed : PacketFlagEvaluation Z T)
    (sign : Bool) (j : Fin m) {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain) :
    ∃ rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (seed.lift sign j) (T.input z),
      (∀ l, ∃ r : RepresentativeAt (Z.background sign j l) (seed.lift sign j) (T.input z),
        RawGermOnGraph graph.erase (S.context.background sign j l) (Z.background sign j l) rep r ∧
        ∀ word, (seed.background sign j l).jet word z =
          complexIndependentJet word ((Z.background sign j l).value r.representative) (T.input z)) ∧
      ∀ l, ∃ r : RepresentativeAt (Z.logarithm sign j l) (seed.lift sign j) (T.input z),
        RawGermOnGraph graph.erase (S.context.logarithm sign j l) (Z.logarithm sign j l) rep r ∧
        ∀ word, (seed.logarithm sign j l).jet word z =
          complexIndependentJet word ((Z.logarithm sign j l).value r.representative) (T.input z) := by
  have logs (l : Fin m) : LocalLiftedInclusion (Z.logarithm sign j l)
      ((graph.atDepth sign j.castSucc).pullback graph.erase (S.context.logarithm sign j l)) := by
    rw [slot.2.2.2.1]
    exact packet.logarithm_to sign j l
  have background (l : Fin m) : LocalLiftedInclusion (Z.background sign j l)
      ((graph.atDepth sign j.castSucc).pullback graph.erase (S.context.background sign j l)) := by
    have same : Z.background = packet.context.background := by
      funext a f l
      rw [Z.background_raw_identity, packet.context.background_raw_identity, slot.2.2.1]
    rw [same]
    exact packet.background_to sign j l
  obtain ⟨r, _⟩ := seed_atom (seed.logarithm sign j j) inside (seed.logarithm_lift sign j j)
  obtain ⟨hit, _, _⟩ := (logs j).sample r
  let pair : GraphPullbackRepresentative graph.erase (graph.atDepth sign j.castSucc)
      (S.context.logarithm sign j j) := hit.representative
  let rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (seed.lift sign j) (T.input z) :=
    ⟨pair.graph, hit.contains.1, hit.same_lift⟩
  refine ⟨rep, ?_, ?_⟩
  · intro l
    obtain ⟨r, jets⟩ := seed_atom (seed.background sign j l)
      inside (seed.background_lift sign j l)
    exact ⟨r, RawGermOnGraph.of_localInclusion (background l) rep r, jets⟩
  · intro l
    obtain ⟨r, jets⟩ := seed_atom (seed.logarithm sign j l)
      inside (seed.logarithm_lift sign j l)
    exact ⟨r, RawGermOnGraph.of_localInclusion (logs l) rep r, jets⟩

/-- The slot fixes its old entry before a raw representative is read. Every such read
uses the finite coefficient selected by its prefix at the representative's own mark.
Source: `04-calculus.tex:95–109,998–1004,1012–1048,1068–1105`. -/
theorem Stage.graphSlot.raw_germs (slot : Stage.graphSlot packet Q Z) :
    ∃ (entry : basis.Index) (start : basis.start entry = 0),
      (basis.atlas entry).tree = Q.core.tree ∧ (basis.atlas entry).raw = Q.core.raw ∧
      ∀ (sign : Bool) (label : PacketLabel m) {lift : graph.Lift} {y : ComplexSpace (n + k)}
        (actual : RepresentativeAt (Z.raw sign label) lift y),
        ∃ (sheet : VectorRepresentativeAt (graph.atDepth sign label.1) lift y) (old : Tag),
          OldSheetAt graph label.1 lift old ∧
          RawGermOnGraph (fun _ => old)
            (pulledOldRaw library ⟨library.basisIndex entry, (library.basis_start entry).trans start⟩
              sign label) (Z.raw sign label) sheet actual := by
  obtain ⟨entry, start, tree, raws, _, included⟩ := slot.1
  refine ⟨entry, start, tree, raws, ?_⟩
  intro sign label lift y actual
  exact ImplicitTailAtlases.selectedRaw_with_sheet atlas
    ⟨library.basisIndex entry, (library.basis_start entry).trans start⟩ Z sign label
    (included sign label) actual

#print axioms Stage.graphSlot.seed_germs
#print axioms Stage.graphSlot.raw_germs
#print axioms RawGermOnGraph.agrees_of_graph_germ
#print axioms evaluation_at_seed_mark

end Hilbert16.CleanRoom
