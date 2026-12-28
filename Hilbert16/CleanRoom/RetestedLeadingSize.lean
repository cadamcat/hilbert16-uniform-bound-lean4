import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The initial leading monomial on a retested chart

Retesting inserts zero components into the exponent vector. Evaluation
uses the current scales at the retested anchors, which agree with the
old scales on the retained indices.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J : Endpoint source}
  {p : Retention X J} {s : ℕ → ℕ} {i : Fin (X.d + 1)}

theorem Starts.formal_zero (h : p.Starts s) (zero : (X.slots i).core.tree.array.IsZero) :
    (J.slots (p.slot i)).core.tree.array.IsZero := by
  rcases h with ⟨rfl, ep, _⟩ | ⟨step, _⟩
  · obtain rfl := eq_of_heq ep
    exact zero
  have arrays := step.1.2.2.2.2 i
  intro sign μ
  by_contra active
  obtain ⟨ν, rfl⟩ := arrays.supported sign μ active
  exact active ((arrays.zero sign ν).mpr (zero sign ν))

theorem Starts.leading_size (h : p.Starts s) (nz : ¬ (X.slots i).core.tree.array.IsZero) :
    ∃ nz' : ¬ (J.slots (p.slot i)).core.tree.array.IsZero,
      J.leadingSize (p.slot i) nz' =ᶠ[atTop] X.leadingSize i nz ∘ s := by
  rcases h with ⟨rfl, ep, rfl⟩ | ⟨step, _⟩
  · obtain rfl := eq_of_heq ep
    exact ⟨nz, EventuallyEq.rfl⟩
  have arrays := step.1.2.2.2.2 i
  have nz' := arrays.nonzero nz
  refine ⟨nz', ?_⟩
  let γ := exponentCoordinates X.m (X.firstExponent i nz)
  have read := step.1.values (.monomial γ)
  filter_upwards [read, step.1.2.1] with a ha hit
  have eq := ha.self_of_nhds
  rw [hit] at eq
  simp only [Endpoint.leadingSize, Function.comp_apply, arrays.first nz nz',
    RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates]
  simpa only [raise, PacketFormula.map, StageHistory.value, PacketFormula.value,
    PacketFormula.eval, Endpoint.field, γ] using eq

#print axioms Starts.formal_zero
#print axioms Starts.leading_size

end Hilbert16.CleanRoom.Retention
