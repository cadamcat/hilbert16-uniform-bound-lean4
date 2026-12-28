import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The common primitive library before any added substitution

The certificate selects one presentation together with its tests.
Its charts, operands and primitive occurrences are fixed throughout.
Source: `04-calculus.tex:1107–1144`, `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RootCertificate

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.CleanRoom.Joint

open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}

/-- The eligible refinements of an explicit presentation can be tested
using recorded packets. Source: `04-calculus.tex:185–241,1107–1144`. -/
def _root_.Hilbert16.CleanRoom.Joint.RecordedEligible
    {C : RealFlagCoordinates F n b} (flag : Tag = FlagLift F) (e : Presented Tag C) : Prop :=
  ∀ (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount),
    P.Positive → FloorPlan.eligible S free →
      Nonempty {t : Joint.Tested (P := P) (A := A) flag e S free //
        JointGrowth.Recorded t.2.2.val (fun _ : Fin 1 => t.2.2.val)}

/-- The recorded tests of an explicit presentation give its acceptance. -/
theorem _root_.Hilbert16.CleanRoom.Joint.accepts_of_recordedEligible
    {C : RealFlagCoordinates F n b} {flag : Tag = FlagLift F} {e : Presented Tag C}
    (realizes : RealizesAt e.1 e.2 P.core) (value : Set.EqOn P.value e.1.eval P.core.realDomain)
    (ready : Joint.RecordedEligible (P := P) (A := A) flag e) :
    Accepts P A flag e := by
  refine ⟨realizes, value, fun positive S free eligible => ?_⟩
  obtain ⟨refined⟩ := ready S free positive eligible
  exact ⟨refined.val⟩

/-- The chart, reference clock, assembled expression and acceptance are
one witness for the initial scalar.
Source: `04-calculus.tex:1107–1144`, `11-counting.tex:838–894`. -/
structure Recipe (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) where
  chart : RealFlagCoordinates F n b
  clock : ℕ → ℕ
  identity : FieldFlagIdentity P chart
  clock_strict : StrictMono clock
  reference : ∀ q, A.point q = chart.reference (clock q)
  frame : RootFrame chart P.core
  count : ℕ
  terms : Fin count → RootExpression chart
  shifts : Fin count → Option (Space m)
  occurrences : Occurrences Tag (RootExpression.assemble terms shifts)
  accepts : Accepts P A frame.1 ⟨RootExpression.assemble terms shifts, occurrences⟩

namespace Recipe

/-- The presented expression of this recipe, including its exact operand tree. -/
def expression (w : Recipe P A) : Presented Tag w.chart :=
  ⟨RootExpression.assemble w.terms w.shifts, w.occurrences⟩

/-- The recorded retests of the presentation stored in this recipe. -/
def RecordedEligible (w : Recipe P A) : Prop :=
  Joint.RecordedEligible (P := P) (A := A) w.frame.1 w.expression

/-- Installing a uniform datum leaves the recipe, anchors and tests intact. -/
def prepare (w : Recipe P A) (law : UniformDatumLaw P.core) : Recipe (prepareUniform P law) A where
  chart := w.chart
  clock := w.clock
  identity := ⟨w.identity.domain, w.identity.scales, w.identity.backgrounds, w.identity.covered⟩
  clock_strict := w.clock_strict
  reference := w.reference
  frame := w.frame
  count := w.count
  terms := w.terms
  shifts := w.shifts
  occurrences := w.occurrences
  accepts := w.accepts

theorem recordedEligible_prepare (w : Recipe P A) (law : UniformDatumLaw P.core)
    (recorded : w.RecordedEligible) : (w.prepare law).RecordedEligible := recorded

/-- A recipe with its accepted tests supplies the root certificate on a
field with the uniform root laws. -/
theorem certificate (w : Recipe P A) (uniform : UniformRootLaws P.core) : RootCertificate P A :=
  ⟨uniform, w.chart, w.clock, w.identity, w.clock_strict, w.reference,
    w.frame, w.count, w.terms, w.shifts, w.occurrences, w.accepts⟩

end Recipe

variable (h : RootCertificate P A)

/-- Read the chart and its acceptance directly from the selected witnesses
of the certificate. -/
def weakSelection : Recipe (prepareUniform P h.1.uniform) A :=
  let hc := h.prepared.2.choose_spec
  let hs := hc.choose_spec
  let frame := hs.2.2.2.choose
  let recipe := hs.2.2.2.choose_spec.choose_spec
  { chart := h.prepared.2.choose
    clock := hc.choose
    identity := hs.1
    clock_strict := hs.2.1
    reference := hs.2.2.1
    frame := frame
    count := hs.2.2.2.choose_spec.choose
    terms := recipe.choose
    shifts := recipe.choose_spec.choose
    occurrences := recipe.choose_spec.choose_spec.choose
    accepts := recipe.choose_spec.choose_spec.choose_spec }

open Classical in
/-- Select the whole initial recipe before refining its flag. If the
eligible retests of a recipe are recorded, use a recipe with that property.
Every selection still satisfies the acceptance of the root certificate.
Source: `04-calculus.tex:185–241,1107–1144`, `11-counting.tex:838–894`. -/
def selection : Recipe (prepareUniform P h.1.uniform) A :=
  if recorded : ∃ w : Recipe (prepareUniform P h.1.uniform) A, w.RecordedEligible then
    recorded.choose
  else h.weakSelection

/-- In the absence of a witness with recorded retests, use the direct
selection from the root certificate. -/
theorem selection_eq_weak
    (none : ¬∃ w : Recipe (prepareUniform P h.1.uniform) A, w.RecordedEligible) :
    h.selection = h.weakSelection := by
  classical
  exact dite_eq_right none

/-- The selected recipe has recorded retests as soon as one recipe does. -/
theorem selection_recorded
    (ready : ∃ w : Recipe (prepareUniform P h.1.uniform) A, w.RecordedEligible) :
    h.selection.RecordedEligible := by
  classical
  rw [selection, dite_eq_left ready]
  exact ready.choose_spec

def chart : RealFlagCoordinates F n b := h.selection.chart

theorem frame : RootFrame h.chart P.core := h.selection.frame

def expression : Presented Tag h.chart := h.selection.expression

theorem accepts : Accepts P A h.frame.1 h.expression := h.selection.accepts

/-- The reference clock belongs to the chart of the selected expression. -/
theorem expression_references :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ q, A.point q = h.chart.reference (s q) :=
  ⟨h.selection.clock, h.selection.clock_strict, h.selection.reference⟩

theorem assembled : h.expression.1.realizes (prepareUniform P h.1.uniform) :=
  ⟨h.accepts.1.built,h.accepts.2.1⟩

include h in
theorem flag_tag : Tag = FlagLift F := h.frame.1

#print axioms Joint.accepts_of_recordedEligible
#print axioms Recipe.recordedEligible_prepare
#print axioms Recipe.certificate
#print axioms selection_eq_weak
#print axioms selection_recorded
#print axioms expression_references
#print axioms accepts
#print axioms assembled
#print axioms flag_tag

end Hilbert16.CleanRoom.RootCertificate
