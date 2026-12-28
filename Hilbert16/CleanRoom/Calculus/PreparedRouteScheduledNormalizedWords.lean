import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInsertedWord
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReadLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWordCoefficients
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Signed retesting before and after a monomial division -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

/-- Retest a finite differentiation followed by division by a
specified monomial. The denominator uses only the old nodes.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–281`. -/
theorem raise_divided_jet (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (w : List (Fin (E.n + E.k))) (ν : FlagExponent E.m) :
    p.raise (.mul (f.jet w) (.monomial (-exponentCoordinates E.m ν))) =
      .mul ((p.raise f).jet (w.map p.position))
        (.monomial (-exponentCoordinates D.m (raiseExponent p.node ν))) := by
  have neg : extendScaleCoefficient p.node (-exponentCoordinates E.m ν) =
      -exponentCoordinates D.m (raiseExponent p.node ν) := by
    rw [raiseExponent, exponentCoordinates_ofCoordinates]
    funext j
    rw [Pi.neg_apply]
    by_cases hj : j ∈ range p.node
    · obtain ⟨l, rfl⟩ := hj
      simp only [extendScaleCoefficient_old, Pi.neg_apply]
    · rw [extendScaleCoefficient_new _ _ _ hj, extendScaleCoefficient_new _ _ _ hj, neg_zero]
  rw [← p.raise_jet, ← neg]
  rfl

/-- The selected calculus serves arbitrary derivative words on both
charts. Both signed zero germs and the first paired terms agree at
retained words. The full array vanishes for an inserted direction. -/
structure SignedWords (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (g : PacketFormula (D.d + 1) D.n D.m D.k) : Prop where
  old : ∀ w, Nonempty (ScheduledPreparedState.Reading E.slots E.anchors (value E.slots (f.jet w)))
  new : ∀ w, Nonempty (ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (g.jet w)))
  retained : ∀ w (U : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots (f.jet w)))
    (W : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (g.jet (w.map p.position)))),
      (U.next.fields U.slot).Positive ∧ p.ReadComparison (U.next.fields U.slot) (W.next.fields W.slot)
  inserted : ∀ w, (∃ i ∈ w, i ∉ range p.position) →
    ∀ W : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (g.jet w)),
      (W.next.fields W.slot).core.tree.array.IsZero

variable {p}

/-- Revalidate all signed independent words of any positive operand
at a matched pair of stages. Source: `04-calculus.tex:1121–1133`. -/
theorem SameStage.signed_words (same : p.SameStage sub compare)
    (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (ok : Stage.wellFormed E.slots E.anchors f)
    (read : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (positive : (read.next.fields read.slot).Positive) :
    p.SignedWords f (p.raise f) := by
  refine ⟨fun w => formation (ScheduledPreparedRawStack.start E.chain) _
    (wellFormed_jet (E := E) f w ok), fun w => formation (ScheduledPreparedRawStack.start D.chain) _
    (wellFormed_jet (E := D) _ w (same.admissible f ok)), ?_, same.inserted_word_zero f⟩
  intro w U W
  have pos := positive_jet (E := E) f read positive w U
  exact ⟨pos, same.read_leading formation _ _ (p.raise_jet f w)
    (wellFormed_jet (E := E) f w ok) U W pos⟩

/-- Differentiate first, divide by the retained monomial, and then
differentiate again. Only the intermediate normalization needs a
positivity test. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:264–281,750–767`. -/
theorem SameStage.divided_words (same : p.SameStage sub compare)
    (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (ok : Stage.wellFormed E.slots E.anchors f)
    (w : List (Fin (E.n + E.k))) (ν : FlagExponent E.m)
    (read : ScheduledPreparedState.Reading E.slots E.anchors
      (value E.slots (.mul (f.jet w) (.monomial (-exponentCoordinates E.m ν)))))
    (positive : (read.next.fields read.slot).Positive) :
    p.SignedWords (.mul (f.jet w) (.monomial (-exponentCoordinates E.m ν)))
      (.mul ((p.raise f).jet (w.map p.position))
        (.monomial (-exponentCoordinates D.m (raiseExponent p.node ν)))) := by
  rw [← p.raise_divided_jet]
  exact same.signed_words formation _ ⟨wellFormed_jet (E := E) f w ok, trivial⟩ read positive

#print axioms raise_divided_jet
#print axioms SameStage.signed_words
#print axioms SameStage.divided_words

end Hilbert16.CleanRoom.ScheduledPreparedRetention
