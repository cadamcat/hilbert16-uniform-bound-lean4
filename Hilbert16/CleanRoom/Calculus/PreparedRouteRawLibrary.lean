import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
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
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawReadyGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared raw library on a selected regular graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint

/-- Later authorization is evaluated in the independent coordinates of
the corresponding chart. -/
abbrev LaterWordsFamily :=
  ∀ {m n k : ℕ} {b : Space n}, PacketRequest m n k b → PacketRequest m n k b → Prop

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section PreparedRawPayload

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q d w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)

/-- The evaluated list has a prepared record on the actual graph slots.
Source: `04-calculus.tex:210–241,663–673,1068–1105`. -/
def PreparedRawLibrary (graph : LiftedImplicitGraph S R₀ branch)
    (raw : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ Z : Fin (d + 1 + w) → PacketCore graph.Lift F n b,
    PreparedRecorded LaterWords (Z 0) Z ∧ SharedFrame Z ∧ (∀ i, PulledSlot graph (raw i) (Z i)) ∧ WideFrame (Z 0)

/-- The stored slots keep the fitted graph's prepared record, calculated
arrays, wide chart and cofinal room.
Source: `04-calculus.tex:223–241,663–673,943–953,1018–1049,1068–1105`. -/
def PreparedStoredOn (graph : LiftedImplicitGraph S R₀ branch)
    (raw : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ Z : Fin (d + 1) → PacketCore graph.Lift F n b,
    PreparedRecorded LaterWords (Z 0) Z ∧ SharedFrame Z ∧ (∀ i, PulledSlot graph (raw i) (Z i)) ∧
      (∀ i, (raw i).Positive → CalculatedScalar graph (raw i) (Z i)) ∧
      CalculatedBackgrounds graph (Z 0) ∧ WideFrame (Z 0) ∧ RoomCofinal (raw 0).core (Z 0)

end PreparedRawPayload

section PreparedRawLibraryReader

open Filter Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.EliminationCharts Hilbert16.LocalElimination

variable {q d w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {Gx : LiftedImplicitGraph S R₀ branch}
  {old : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

namespace PreparedRawLibrary

variable (h : PreparedRawLibrary LaterWords Gx old)

def cores : Fin (d + 1 + w) → PacketCore Gx.Lift F n b := h.choose

theorem recorded : PreparedRecorded LaterWords (h.cores 0) h.cores :=
  h.choose_spec.1

theorem complex (i : Fin (d + 1 + w)) : ComplexDatumLaw (h.cores i) :=
  h.recorded.complex i

/-- The selected context retains the wide frame of the evaluated cut. -/
theorem frame : WideFrame (h.cores 0) := h.choose_spec.2.2.2

theorem pulled (i : Fin (d + 1 + w)) : Stage.PulledSlot Gx (old i) (h.cores i) :=
  h.choose_spec.2.2.1 i

/-- The selected cores realize the pulled fields of the evaluated list.
Source: `04-calculus.tex:197–241,943–953,1068–1105`. -/
def slots (i : Fin (d + w + 1)) : RealPacketField Gx.Lift F n b :=
  let j := (Stage.RawLibrary.index d w).symm i
  realize (h.cores j) (h.complex j) (fun x hx => by
    rw [((h.pulled j).real x hx).2.1, Complex.ofReal_im])

theorem read (i : Fin (d + 1 + w)) (x : Space (n + k))
    (hx : x ∈ (h.slots (Stage.RawLibrary.index d w i)).core.realDomain) :
    (h.slots (Stage.RawLibrary.index d w i)).value x =
      (old i).value (realOrdinaryGraphInput x (branch.value x)) := by
  unfold slots at hx ⊢
  simp only [Equiv.symm_apply_apply] at hx ⊢
  exact (congrArg Complex.re ((h.pulled i).real x hx).2.1).trans (Complex.ofReal_re _)

theorem domain_tail (W : PacketRegimeWitness S.context) (i : Fin (d + w + 1)) :
    ∀ᶠ a in atTop, eraseGraphState (W.point a) ∈ (h.slots i).core.realDomain := by
  let j := (Stage.RawLibrary.index d w).symm i
  obtain ⟨O, _, targets⟩ :=
    (h.pulled j).cofinal (PacketRequest.nonempty m (n + q) k _).some
  exact packetRegime_eventually_of_targets W O
    (fun x => eraseGraphState x ∈ (h.slots i).core.realDomain) targets

/-- Read the projected real regime on the first realized core of the
same selected library. Source: `04-calculus.tex:675–687,943–953,1068–1087`. -/
theorem selected_regime (W : PacketRegimeWitness S.context) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ RegimeAt (h.slots 0).core
      (fun a => eraseGraphState (W.point (sub a))) := by
  refine regimeAt_of_free_tail W (h.slots 0).core (fun a => eraseGraphState (W.point a))
    (h.domain_tail W 0) ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [eraseGraphState, Fin.append_left] using
      tendsto_pi_nhds.mp W.ordinary_converges (Fin.castAdd q i)
  · intro a i
    exact Fin.append_right _ _ _

#print axioms PreparedRawLibrary.read
#print axioms PreparedRawLibrary.selected_regime

end PreparedRawLibrary

end PreparedRawLibraryReader

section PreparedRawReady

open Filter Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.EliminationCharts Hilbert16.LocalElimination

variable {d : ℕ} (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)

/-- The realized context is positive and the raw slots share its
prepared record, determinations and real domain.
Source: `04-calculus.tex:95–109,223–241,1068–1105`. -/
def PreparedRawReady (Y : Fin (d + 1) → RealPacketField Tag F n b) : Prop :=
  PreparedRecorded LaterWords (Y 0).core (fun i => (Y i).core) ∧ (Y 0).Positive ∧
    Compatible (Y 0).core (fun i => (Y i).core) ∧
    ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain

section Context

variable {q w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {Gx : LiftedImplicitGraph S R₀ branch}

variable {old : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}

/-- The prepared library's realized raw slots retain their joint list
and the positive context on the selected graph.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem PreparedRawLibrary.ready_of_context
    (h : PreparedRawLibrary LaterWords Gx old)
    (positive : (old 0).Positive) : PreparedRawReady LaterWords h.slots := by
  let index := (Stage.RawLibrary.index d w).symm
  have first : index 0 = 0 := Fin.ext rfl
  have frame (i : Fin (d + w + 1)) := h.choose_spec.2.1 (index i)
  have domain (i : Fin (d + w + 1)) :
      (h.slots i).core.realDomain = (h.slots 0).core.realDomain := (frame i).2.2
  refine ⟨?_, ?_, ?_, domain⟩
  · change PreparedRecorded LaterWords (h.cores (index 0)) (fun i => h.cores (index i))
    rw [first]
    exact h.recorded.select index
  · have atHead : (old (index 0)).Positive := by simpa only [first] using positive
    intro sign
    exact ((h.pulled (index 0)).leading sign 0 (atHead sign)).1
  · intro i
    have same : (h.slots i).core.backgroundAtlas = (h.slots 0).core.backgroundAtlas := (frame i).1
    refine ⟨same, ?_, (frame i).2.1, (h.pulled (index i)).lift.trans (h.pulled (index 0)).lift.symm,
      (domain i).subset, fun r => ⟨r, r.refines_refl, fun t => ?_⟩⟩
    · funext sign j l
      rw [(h.slots i).core.background_raw_identity, (h.slots 0).core.background_raw_identity, same]
    · exact Eventually.of_forall fun a => (domain i).symm.subset (t.point_admissible a)

end Context

variable {q w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {Gx : LiftedImplicitGraph S R₀ branch}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
  {fs : Fin w → PacketFormula (d + 1) (n + q) m k}
  {formed : (Stage.evaluateList Y B fs).isSome}

/-- The legacy evaluation has the positive original context at slot zero. -/
theorem PreparedRawLibrary.ready
    (h : PreparedRawLibrary LaterWords Gx (Stage.oldList Y B fs formed))
    (positive : (Y 0).Positive) : PreparedRawReady LaterWords h.slots :=
  PreparedRawLibrary.ready_of_context LaterWords h (Stage.evaluatedList_context_positive positive _)

#print axioms PreparedRawLibrary.ready_of_context
#print axioms PreparedRawLibrary.ready

end PreparedRawReady

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
