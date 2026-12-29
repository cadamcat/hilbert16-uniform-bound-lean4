import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Calculus.SolvedListOfMembers
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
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

/-- A solved member has its tree pruned at its zero prefixes: every zero prefix has its zero child, with its own
re-expanded raw function. Source: `04-calculus.tex:494–499,571–573`. -/
theorem SolvedMembers.pruned (lists : Fin v → ItemDomainLists m n b) (e : Fin v) :
    ZeroPrefixPruned (X.atom lists e).core :=
  fun _ _ _ _ _ => Or.inr ⟨rfl, rfl⟩

end Members

end Hilbert16.CleanRoom.Series
