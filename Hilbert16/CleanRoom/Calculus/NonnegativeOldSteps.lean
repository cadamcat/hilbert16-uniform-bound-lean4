import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Trimming an old transition with nonnegative children

When every child of a prefix is nonnegative, the ordinary and cleaned
truncations read the same finite terms. The original representatives
and differentiated bound then serve both transitions.
Source: `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {mark next : ι → Bool → Fin m → Tag} {log : Bool → Fin m → LiftedFunction Tag (n + k)}
  {V : PacketAtlas Tag F n b} {Z : List (TransitionRequest m)} {d : ℕ} {H : RateThreshold m} {K : ℝ}

theorem StepsPaid.keeps_nonnegative (h : StepsPaid A mark next log V false Z d H K) (trim : Bool)
    (children : ∀ t ∈ Z, trim = true → ∀ a ∈ V.tree.children t.sign t.band t.prefixValues, 0 ≤ a) :
    StepsPaid A mark next log V trim Z d H K := by
  classical
  intro i t ht z clear high paid
  obtain ⟨parts, cutoff, read⟩ := h i t ht z clear high paid
  have terms : keptTerms trim parts.terms = keptTerms false parts.terms := by
    cases trim with
    | false => rfl
    | true =>
      simp only [keptTerms, Bool.true_eq, if_true, Bool.false_eq_true, if_false]
      exact Finset.filter_true_of_mem fun a ha => children t ht rfl a ((parts.exact_terms a).mp ha).1
  refine ⟨parts, cutoff, ?_⟩
  simpa only [terms] using read

#print axioms StepsPaid.keeps_nonnegative

end Hilbert16.CleanRoom.Series
