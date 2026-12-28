import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestWords
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Signed limiting germs of independent words after retesting -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

theorem raise_jet (f : PacketFormula (E.d + 1) E.n E.m E.k) (w : List (Fin (E.n + E.k))) :
    p.raise (f.jet w) = (p.raise f).jet (w.map p.position) := by
  induction w with
  | nil => rfl
  | cons i rest ih =>
    induction i using Fin.addCases with
    | left j =>
      simp only [jet, List.map_cons, position, Fin.addCases_left]
      exact congrArg (PacketFormula.deriv (p.ordinary j)) ih
    | right j =>
      simp only [jet, List.map_cons, position, Fin.addCases_right]
      exact congrArg (PacketFormula.freeDeriv (p.free j)) ih

/-- Independent differentiation has no further analytic admission conditions. -/
theorem wellFormed_jet (f : PacketFormula (E.d + 1) E.n E.m E.k) (w : List (Fin (E.n + E.k)))
    (ok : Stage.wellFormed E.slots E.anchors f) : Stage.wellFormed E.slots E.anchors (f.jet w) := by
  induction w with
  | nil => exact ok
  | cons i rest ih =>
    induction i using Fin.addCases <;> simp only [jet, Fin.addCases_left, Fin.addCases_right] <;> exact ih

variable {p}

/-- Recompute a word on an arbitrary further restriction. Positivity
comes from the derivative of the originally selected field.
Source: `04-calculus.tex:197–205,356–402,561–586,1121–1133`. -/
theorem positive_jet (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (old : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (positive : (old.next.fields old.slot).Positive) (w : List (Fin (E.n + E.k)))
    (read : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots (f.jet w))) :
    (read.next.fields read.slot).Positive := by
  obtain ⟨Q, law, cut, eq, pos, _⟩ :=
    Route.exists_selected_independent_jet (old.next.ready.1.complex old.slot) old.restriction
      old.value_on_result positive w
  have formula : value E.slots (f.jet w) = ambientJet w (value E.slots f) := f.jet_eval w _ _
  rw [← formula] at eq
  exact read.positive_of_bound (boundedNear_of_restriction (A := E.anchors) cut eq law pos)

/-- Choose the two restrictions separately at an arbitrary independent
word. The operand may already have undergone a monomial division.
Source: `04-calculus.tex:197–209,561–586,1121–1133`. -/
theorem SameStage.word_coefficients (same : p.SameStage sub compare)
    (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (valid : Stage.wellFormed E.slots E.anchors f)
    (old : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (positive : (old.next.fields old.slot).Positive) (w : List (Fin (E.n + E.k))) :
    ∃ (U : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots (f.jet w)))
      (W : ScheduledPreparedState.Reading D.slots D.anchors
        (value D.slots ((p.raise f).jet (w.map p.position)))),
      (U.next.fields U.slot).Positive ∧ (W.next.fields W.slot).Positive ∧
        ∀ side, ((W.next.fields W.slot).core.tree.array side).coeff 0 =
          p.coefficientPullback (((U.next.fields U.slot).core.tree.array side).coeff 0) := by
  have ok := wellFormed_jet (E := E) f w valid
  obtain ⟨U⟩ := formation (ScheduledPreparedRawStack.start E.chain) (f.jet w) ok
  have validNew := same.admissible (f.jet w) ok
  rw [p.raise_jet] at validNew
  obtain ⟨W⟩ := formation (ScheduledPreparedRawStack.start D.chain) _ validNew
  have pos := positive_jet (E := E) f old positive w U
  exact ⟨U, W, pos, same.normalized_coefficients _ _ (p.raise_jet f w) U W pos⟩

#print axioms raise_jet
#print axioms wellFormed_jet
#print axioms positive_jet
#print axioms SameStage.word_coefficients

end Hilbert16.CleanRoom.ScheduledPreparedRetention
