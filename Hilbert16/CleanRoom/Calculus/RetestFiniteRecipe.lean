import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestStartingExpression
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # Retesting the actual finite chart recipe on a refined flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The exact starting expressions and their common erasure are retained
at the real inputs of the replay.
Source: `04-calculus.tex:1107–1117,1121–1136`. -/
def Retention.PrimitiveRetestReceipt {E J : Endpoint source} (p : Retention E J) : Prop :=
  E.history.chain.retainedStartingExpression ∧ J.history.chain.retainedStartingExpression ∧
  ∃ erase : Fin (E.m + 1) → J.Tag → E.Tag,
    p.pair erase ∧
      ∀ x ∈ J.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
        erase 0 (J.field.core.realLift x) = E.field.core.realLift (p.project x)

theorem Retention.Primitive.receipt {E J : Endpoint source} {p : Retention E J} {sub : ℕ → ℕ}
    (test : p.Primitive sub) : p.PrimitiveRetestReceipt :=
  ⟨E.history.chain.has_retainedStartingExpression, J.history.chain.has_retainedStartingExpression,
    test.erased⟩

/-- Retest from the chosen primitive history on the matched old
anchors. Retain the same enlarged flag and keep each operation in
order. The completed recipe preserves its real scalar germs,
exponent-zero limits and signed arrays at every retained step.
Source: `04-calculus.tex:1089–1144`, `05-elimination.tex:35–58,254–269`. -/
def RetestFiniteRecipe (E J : Endpoint source) (primitive : Retention E.first J)
    (sub : ℕ → ℕ) : Prop :=
  Retention.Matched (E := E) primitive sub →
    primitive.PrimitiveRetestReceipt ∧ Reached source fun D => D.first = J ∧
      ∃ (retained : Retention E D) (anchors : ℕ → ℕ),
        retained.sameInsertion primitive ∧ retained.chronological anchors

/-- Before the first chart change, the primitive retest already has
the required chronology and the retained anchor values.
Source: `04-calculus.tex:1107–1124`. -/
theorem retest_starting_chart {E J : Endpoint source} (retained : Retention E J)
    {anchors : ℕ → ℕ} (initial : retained.Primitive anchors) :
    J.first = J ∧ retained.chronological anchors := by
  refine ⟨?_, initial.2.2.2.1, initial.2.2.1, ?_⟩
  · simp [Endpoint.first, initial.2.1]
  · refine ⟨0, by decide, by simp, ?_⟩
    rw [List.drop_zero, initial.1, initial.2.1]
    exact List.Forall₂.nil

#print axioms Retention.Primitive.receipt
#print axioms RetestFiniteRecipe
#print axioms retest_starting_chart

end Hilbert16.CleanRoom
