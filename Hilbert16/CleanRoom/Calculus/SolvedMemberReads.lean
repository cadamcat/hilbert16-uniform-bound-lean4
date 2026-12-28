import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListOfMembers
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The readings and the terminal marks of the solved members

A flag evaluation over a core is one over every core with its frame, so a scalar read at the marks over a served chart
of a frame is read at the marks over the chart of every core with this frame; a global cutoff and other domains of the
items do not change the germs. So the solved members are read at the marks of the solved chart when the graph reads the
cores pulled by label there, the context, the equations and the old members are read at the old marks, and the labels
of the old members are read where the context, the equations and the scalars are.

The terminal raw functions of a solved member are its leaf labels pulled back along the terminal sheet. When the
terminal sheet and the leaf labels have a copy of each representative at every mark, with the same domain and value,
the terminal raw functions do not depend on the mark. With these two inputs the solved members give their solved list
without the marks and the readings as premises.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:90–109,141–158,223–241,663–713,905–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth

section Frame

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C D : PacketCore T F n b}

/-- An evaluation of a lifted function is one of every equal lifted function, with the same lift and jets. -/
private def evaluationCast {d : ℕ} {g g' : LiftedFunction T d} (same : g = g') {U : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g U input) : LiftedEvaluation g' U input :=
  ⟨E.lift, E.jet, by subst same; exact E.locally_represented⟩

/-- A flag evaluation over a core is one over every core with its frame, with the same lifts, backgrounds and
logarithms; the cutoffs are evaluated nowhere. -/
def SameFrame.flagEvaluation (h : SameFrame C D) {R : PacketRequest m n k b} {Q : PacketTest F n b R}
    (E : PacketFlagEvaluation D Q) : PacketFlagEvaluation C Q where
  lift := E.lift
  root_lifts := by
    have band : C.firstBand = D.firstBand := Fin.ext (C.firstBand_zero.trans D.firstBand_zero.symm)
    rw [band]
    exact E.root_lifts
  background sign j l := evaluationCast (congrFun (congrFun (congrFun h.background sign) j) l).symm
    (E.background sign j l)
  logarithm sign j l := evaluationCast (congrFun (congrFun (congrFun h.logarithm sign) j) l).symm
    (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain _ := ∅
  cutoff _ := ⟨E.lift true C.firstBand, fun _ _ => 0, fun _ hz => hz.elim⟩

/-- A scalar read at the marks over a served chart of a frame is read at the marks over the chart of every core with
this frame. Source: `03-separation.tex:91–112`; `04-calculus.tex:223–241`. -/
theorem SameFrame.readsAtMarks (h : SameFrame C D) {V : ServedChart C} {K : PacketCore T F n b}
    (reads : ReadsAtMarks V.carrier V.mark K) : ReadsAtMarks (h.chart V).carrier (h.chart V).mark K :=
  fun A angular carried seed => reads A angular
    ((ServedChart.carrier_carries V).mpr (h.carries ((ServedChart.carrier_carries (h.chart V)).mp carried)))
    fun i => h.flagEvaluation (seed i)

/-- A core with a global cutoff and other domains of its items is read at the marks when the core is.
Source: `03-separation.tex:91–112,174–205`; `04-calculus.tex:46–77,223–241`. -/
theorem readsAtMarks_listedCore {chart : FamilyCarrier C} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → T}
    {K : PacketCore T F n b} (reads : ReadsAtMarks chart mark K) (tag : T) (direction : Fin (n + k))
    (lists : ItemDomainLists m n b) : ReadsAtMarks chart mark (listedCore K tag direction lists) := by
  intro W ι A angular carried seed
  obtain ⟨far, common, same⟩ := reads A angular carried seed
  refine ⟨far, common, fun i sign j z here ready => ?_⟩
  obtain ⟨raw, backgroundRaw, background, logarithm⟩ := same i sign j z here ready
  exact ⟨raw, backgroundRaw, background, logarithm⟩

end Frame

section Copies

/-- A vector function of lifts has a copy of each representative at every lift, with the same domain and value. -/
def CopiesAtMarks {L : Type} {d q : ℕ} (g : LiftedVectorFunction L d q) : Prop :=
  ∀ (r : g.Representative) (t : L), ∃ r' : g.Representative,
    g.tag r' = t ∧ g.domain r' = g.domain r ∧ g.value r' = g.value r

/-- A function of lifts has a copy of each representative at every lift, with the same domain and value. -/
def ScalarCopiesAtMarks {L : Type} {d : ℕ} (f : LiftedFunction L d) : Prop :=
  ∀ (r : f.Representative) (t : L), ∃ r' : f.Representative,
    f.tag r' = t ∧ f.domain r' = f.domain r ∧ f.value r' = f.value r

/-- A function pulled back along a sheet and cut to an open set has a copy of each representative at every lift when
the sheet has one at every lift and the function at every erased lift. -/
theorem pullback_cut_copies {L Tg : Type} {n k q : ℕ} {g : LiftedVectorFunction L (n + k) q} {erase : L → Tg}
    {f : LiftedFunction Tg ((n + q) + k)} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U) (sheet : CopiesAtMarks g)
    (scalar : ScalarCopiesAtMarks f) : ScalarCopiesAtMarks (liftedCut (g.pullback erase f) U hU) := by
  rintro ⟨r, s, _⟩ t
  obtain ⟨r', tr, dr, vr⟩ := sheet r t
  obtain ⟨s', ts, ds, vs⟩ := scalar s (erase t)
  have input : g.graphInput r' = g.graphInput r := by
    funext y
    simp only [LiftedVectorFunction.graphInput, vr]
  refine ⟨⟨r', s', ts.trans (congrArg erase tr.symm)⟩, tr, ?_, ?_⟩
  · show (g.domain r' ∩ g.graphInput r' ⁻¹' f.domain s') ∩ U = (g.domain r ∩ g.graphInput r ⁻¹' f.domain s) ∩ U
    rw [dr, ds, input]
  · show (fun y => f.value s' (g.graphInput r' y)) = fun y => f.value s (g.graphInput r y)
    rw [vs, input]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- The terminal raw functions of an atlas pulled by label do not depend on the mark when the terminal sheet and the
leaf labels have a copy of each representative at every mark. Source: `04-calculus.tex:90–109,923–925,1068–1076`. -/
theorem labelAtlas_marksFree {G : LiftedImplicitGraph S R B} {A : PacketAtlas Tag F (n + q) (Fin.append b u)}
    (Φ : LabelFunctions G A) (terminal : ∀ sign, CopiesAtMarks (G.atDepth sign (Fin.last m)))
    (leaves : ∀ sign ν, ScalarCopiesAtMarks (Φ.raw sign (PacketLabel.leaf m ν))) :
    TerminalMarksFree (labelAtlas G Φ) := by
  intro sign ν r t
  exact pullback_cut_copies (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign (PacketLabel.leaf m ν))
    (terminal sign) (leaves sign ν) r t

end Copies

section Members

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

/-- The solved members are read at the marks of the solved chart when the graph reads the cores pulled by label there,
the context, the equations and the old members are read at the old marks, and the labels of the old members are read
where the context, the equations and the scalars are. Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:90–109,223–241,905–1004`. -/
theorem SolvedMembers.readsAtMarks (solved : SolvedReadsAtMarks G V V')
    (context : ReadsAtMarks V.carrier V.mark S.context) (equations : ∀ r, ReadsAtMarks V.carrier V.mark (P.equation r))
    (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)) (oldReads : ∀ e, ReadsAtMarks V.carrier V.mark (old e).core)
    (labels : ∀ e, LabelsReadAt G (old e).core (scalarLabels G (old e).core.toPacketAtlas (X.clean e) (X.positive e))
      (backgroundLabels G (old e).core))
    (lists : Fin v → ItemDomainLists m n b) (e : Fin v) : ReadsAtMarks V'.carrier V'.mark (X.atom lists e).core := by
  have h : ReadsAtMarks V'.carrier V'.mark (X.core e) :=
    solved context equations symbols X.room X.path (old e).core (scalarLabels G (old e).core.toPacketAtlas (X.clean e) (X.positive e))
      (backgroundLabels G (old e).core)
      (fun sign j l => seriesLabels_zero _ _ G ((old e).core.background_positive l) sign j)
      (fun l => solvedArray_positive _ _ G.ordinary ((old e).core.background_positive l))
      (fun l sign j a h => seriesChildren_nonneg _ _ G.ordinary ((old e).core.background_positive l) sign j a h)
      (X.inside e) (X.marks e) (oldReads e) (labels e)
  intro W ι A angular carried seed
  obtain ⟨far, common, same⟩ := h A angular carried seed
  refine ⟨far, common, fun i sign j z here ready => ?_⟩
  obtain ⟨raw, backgroundRaw, background, logarithm⟩ := same i sign j z here ready
  exact ⟨raw, backgroundRaw, background, logarithm⟩

/-- The terminal raw functions of the solved members do not depend on the mark when the terminal sheet of the graph and
the leaf labels of the old members have a copy of each representative at every mark.
Source: `04-calculus.tex:90–109,141–158,923–925,1068–1076`. -/
theorem SolvedMembers.marksFree (terminal : ∀ sign, CopiesAtMarks (G.atDepth sign (Fin.last m)))
    (leaves : ∀ e sign ν, ScalarCopiesAtMarks
      ((scalarLabels G (old e).core.toPacketAtlas (X.clean e) (X.positive e)).raw sign (PacketLabel.leaf m ν)))
    (lists : Fin v → ItemDomainLists m n b) (e : Fin v) : TerminalMarksFree (X.atom lists e).core.toPacketAtlas :=
  labelAtlas_marksFree _ terminal (leaves e)

/-- A solved member has its tree pruned at its zero prefixes: every zero prefix has its zero child, with its own
re-expanded raw function. Source: `04-calculus.tex:494–499,571–573`. -/
theorem SolvedMembers.pruned (lists : Fin v → ItemDomainLists m n b) (e : Fin v) :
    ZeroPrefixPruned (X.atom lists e).core :=
  fun _ _ _ _ _ => Or.inr ⟨rfl, rfl⟩

/-- The solved list of an old list from its solved members, with the marks and the readings of the members paid: by
copies at every mark of the terminal sheet and of the leaf labels, and by the readings of the graph, of the context, of
the equations, of the old members and of their labels. The service of the solved chart, where the lead of the old laws enters, and one
ceiling stay premises, with the coherence, the regime and the cofinal room of the members; their trees are pruned at
their zero prefixes.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,663–673,795–1105`. -/
theorem SolvedMembers.solvedList_ofReads [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near)
    (contains : (fun j => (b j : ℂ)) ∈ near) {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept) (columns : SolvedColumns A₀ V' branch)
    (shape : ∀ e P Q, P.SameGrowthShape Q → g' e P = g' e Q)
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    (slots : ∀ e, PulledSlot G (raw e) (X.core e))
    (arrays : ∀ e, (raw e).Positive → CalculatedScalar G (raw e) (X.core e))
    (backgrounds : CalculatedBackgrounds G (X.core 0))
    (service : RoomService V' near) (one : OneCeilingRooms V' near) (order : ℕ)
    (background_marks : ∀ l, TerminalMarksFree (C'.backgroundAtlas l))
    (domain : ∀ lists : Fin v → ItemDomainLists m n b, (X.atom lists 0).core.realDomain ⊆ C'.realDomain)
    (terminal : ∀ sign, CopiesAtMarks (G.atDepth sign (Fin.last m)))
    (leaves : ∀ e sign ν, ScalarCopiesAtMarks
      ((scalarLabels G (old e).core.toPacketAtlas (X.clean e) (X.positive e)).raw sign (PacketLabel.leaf m ν)))
    (solved : SolvedReadsAtMarks G V V')
    (context : ReadsAtMarks V.carrier V.mark S.context) (equations : ∀ r, ReadsAtMarks V.carrier V.mark (P.equation r))
    (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)) (oldReads : ∀ e, ReadsAtMarks V.carrier V.mark (old e).core)
    (labels : ∀ e, LabelsReadAt G (old e).core (scalarLabels G (old e).core.toPacketAtlas (X.clean e) (X.positive e))
      (backgroundLabels G (old e).core))
    (coherent : ∀ (lists : Fin v → ItemDomainLists m n b) e,
      ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (X.atom lists e).core R,
        PacketCoherence (X.atom lists e).core order plan)
    (regime : ∀ lists : Fin v → ItemDomainLists m n b, Nonempty (PacketRegimeWitness (X.atom lists 0).core))
    (cofinal : ∀ lists : Fin v → ItemDomainLists m n b, RoomCofinal S.context (X.atom lists 0).core) :
    Nonempty (SolvedList G raw) :=
  SolvedMembers.solvedList A₀ X V' branch opened contains estimates columns shape slots arrays backgrounds service one
    order background_marks domain (X.marksFree terminal leaves)
    (fun lists => ⟨(X.sameFrame lists (domain lists)).readsAtMarks (X.readsAtMarks V' solved context equations symbols oldReads labels lists 0),
      fun e => (X.sameFrame lists (domain lists)).readsAtMarks (X.readsAtMarks V' solved context equations symbols oldReads labels lists e)⟩)
    coherent X.pruned regime cofinal

end Members

#print axioms SameFrame.flagEvaluation
#print axioms SameFrame.readsAtMarks
#print axioms readsAtMarks_listedCore
#print axioms pullback_cut_copies
#print axioms labelAtlas_marksFree
#print axioms SolvedMembers.readsAtMarks
#print axioms SolvedMembers.marksFree
#print axioms SolvedMembers.pruned
#print axioms SolvedMembers.solvedList_ofReads

end Hilbert16.CleanRoom.Series
