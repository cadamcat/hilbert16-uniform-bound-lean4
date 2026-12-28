import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LegacyFamilyAdmission
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMarkGerms
import Hilbert16.CleanRoom.Tools.JointLawPolynomialMember
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.CleanRoom.Tools.JointLawTerminalMarks
import Hilbert16.CleanRoom.Tools.PassiveAnsweredDatum
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedPolynomialSeams
/-! # Identity transitions of an answered polynomial member

An answer for a polynomial pays a prepared source demand in the common
ordinary room. Thus the raw identity of its operands at an unused node gives
the identity on the polynomial's own histories and planned replies.
Source: `04-calculus.tex:46–77,95–109,245–313,1109–1113,1133–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.CleanRoom.Refinement

variable {m₀ m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore (FlagLift F) F n b} {V : ServedChart C} {Ctx : PacketData C}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {reg : FlagChartRegular E} {ρ : ℝ}

/-- The polynomial's answered scalar uses the polynomial source room. In
particular its idle transitions are identities for every evaluation of a
working answer, including in smaller ordinary rooms. -/
theorem polynomialAnswer_unused (S : ListAnswers V Y G) (X : PacketTuple C s) (p : PacketPolynomial s)
    (c₀ : Fin v) (isContext : (Y c₀).core = C)
    (input : Fin s → Fin v) (isInput : ∀ i, (Y (input i)).core = X.core i)
    (node : Fin m₀ ↪o Fin m) (frame : RootFrame D (framePolyAtom X p).core)
    (atlas : HEq (framePolyAtom X p).core.backgroundAtlas (flagFrameBackgroundAtlas E reg))
    (chart : E.domain ⊆ Metric.ball (complexify b) ρ)
    (operands : ∀ i, RawUnused node (X.core i).coefficientFamily (Metric.ball (complexify b) ρ))
    (a : LongAnswer S 1)
    (paid : (polynomialRule X p c₀ isContext input isInput G).Paid S a.inner (a.items 0) none)
    (O : OrdinaryRoom n b) (small : O.larger ⊆ (S.working a.inner).controls.ordinary.larger)
    {T : PacketTest F n b (((S.working a.inner).controls.withItems (a.items 0)).withRoom O)}
    (ev : PacketEvaluation (framePolyAtom X p).core T) :
    Unused node ev := by
  have source : (inputSource X p (a.items 0)).Refines ((S.working a.inner).member c₀) :=
    (inputSource_refines_need (G := G) (c₀ := c₀) (input := input) c₀ (a.items 0)).trans
      (paid (none : Option (Fin s)))
  exact polySource_unused X p node (K := (framePolyAtom X p).core) rfl frame operands
    (S := a.items 0) (W := ((S.working a.inner).controls.withItems (a.items 0)).withRoom O) (T := T) rfl
    (small.trans source.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun sign j z hz => chart (test_ordinary_in_frame atlas ev sign j z hz)) ev

set_option maxHeartbeats 800000 in
/-- The selected histories and planned replies at an answered polynomial have
identity transitions at the unused nodes of its operands. -/
theorem ListAnswers.polynomial_matchedRooms (S : ListAnswers V Y G) (context : FrameDatum V Ctx)
    (admissions : Ctx.WorkingAdmissions)
    (shapes : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (X : PacketTuple C s) (p : PacketPolynomial s) (c₀ : Fin v) (isContext : (Y c₀).core = C)
    (input : Fin s → Fin v) (isInput : ∀ i, (Y (input i)).core = X.core i)
    (B : PacketRegimeWitness (framePolyAtom X p).core)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (atMarks : ReadsAtMarks V.carrier V.mark (framePolyAtom X p).core)
    (node : Fin m₀ ↪o Fin m) (frame : RootFrame D (framePolyAtom X p).core)
    (atlas : HEq (framePolyAtom X p).core.backgroundAtlas (flagFrameBackgroundAtlas E reg))
    (chart : E.domain ⊆ Metric.ball (complexify b) ρ)
    (operands : ∀ i, RawUnused node (X.core i).coefficientFamily (Metric.ball (complexify b) ρ)) :
    MatchedRooms node B := by
  let rule := polynomialRule (V := V) X p c₀ isContext input isInput G
  let place : Fin 1 → Option (Fin v) := fun _ => none
  let A := rule.extend S place (fun x y _ => Subsingleton.elim x y)
  have shape (e : Fin 1) (R Q : PacketRequest m n k b) (h : R.SameGrowthShape Q) :
      extendedGrowth G (framePolyGrowthBound X p (G ∘ input) (G c₀)) (place e) R =
        extendedGrowth G (framePolyGrowthBound X p (G ∘ input) (G c₀)) (place e) Q :=
    framePolyGrowthBound_sameShape X p (G ∘ input) (fun i => shapes (input i)) (G c₀) (shapes c₀) h
  refine A.matchedRooms_of_unused context admissions shape 0 B node backgrounds (framePoly_terminalMarksFree X p)
    atMarks (coherence_of_injective_lift _ Function.injective_id) ?_
  intro a on O small T ev
  exact polynomialAnswer_unused S X p c₀ isContext input isInput node frame atlas chart operands
    a (on.2 0 rfl).1 O small ev

set_option maxHeartbeats 1000000 in
/-- Over a listed frame the polynomial's selected matched rooms follow
from the raw identities of its operands on the ordinary chart. -/
theorem ListedLaw.polynomial_matchedRooms (law : ListedLaw C Y)
    (X : PacketTuple C s) (p : PacketPolynomial s) (c₀ : Fin v) (isContext : (Y c₀).core = C)
    (input : Fin s → Fin v) (isInput : ∀ i, (Y (input i)).core = X.core i)
    (B : PacketRegimeWitness (framePolyAtom X p).core)
    (node : Fin m₀ ↪o Fin m) (frame : RootFrame D (framePolyAtom X p).core)
    (atlas : HEq (framePolyAtom X p).core.backgroundAtlas (flagFrameBackgroundAtlas E reg))
    (chart : E.domain ⊆ Metric.ball (complexify b) ρ)
    (operands : ∀ i, RawUnused node (X.core i).coefficientFamily (Metric.ball (complexify b) ρ)) :
    MatchedRooms node B := by
  obtain ⟨V, near, order, finite, one, ⟨regime⟩, c, atContext⟩ := law
  obtain ⟨G, shapes, ⟨S⟩⟩ := finite.answered
  have coherence : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R, PacketCoherence C order plan := by
    rw [← atContext]
    exact finite.coherent c
  have marks : TerminalMarksFree C.toPacketAtlas := atContext ▸ finite.marks c
  obtain ⟨Ctx, context, _, _, _, admissions⟩ := S.frameDatum_exists_one_withWorkingAdmissions shapes c atContext regime order coherence finite.service one
    (roomServicePaths_of_marks finite.reads.1 marks finite.background_marks)
  have read : ReadsAtMarks V.carrier V.mark (framePolyAtom X p).core :=
    ReadsAtMarks.of_members finite.reads.2 fun _ _ _ _ _ _ h =>
      framePoly_sameGerms X p (isContext ▸ h c₀) fun i => isInput i ▸ h (input i)
  exact S.polynomial_matchedRooms context admissions shapes X p c₀ isContext input isInput B
    finite.background_marks read node frame atlas chart operands

#print axioms polynomialAnswer_unused
#print axioms ListAnswers.polynomial_matchedRooms
#print axioms ListedLaw.polynomial_matchedRooms

end Hilbert16.CleanRoom.JointGrowth
