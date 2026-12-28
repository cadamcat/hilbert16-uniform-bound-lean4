import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ThicknessSelectedEstimate
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.Retest.FormalArray
/-! # The thickness case for the coarse family

In the visible mode the selected physical estimate contradicts the
inherited floor. In the coarse mode the leading monomial is either
visible along the selection, and the geometric thickness family is
built, or negligible along a further selection, and the immediate
coarse family applies.
Source: `05-elimination.tex:687–708,870–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The immediate coarse family after a selection along which the
leading monomial is negligible. Source: `05-elimination.tex:687–708`. -/
def SelectedLeadingFamily (source : RootCertificate P A) : Prop :=
  Packages.FormulaPacketClosure source → ∀ (X : Endpoint source) (i : Fin (X.d+1))
    (δ : NumericalWidth) (s : ℕ → ℕ) (hs : StrictMono s), 0 < s 0 →
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      FloorNegligible (alongFloor δ s hs) (X.leadingSize i nz ∘ s)) →
    CoarseFamily X i δ

/-- The coarse assertion of the family in every smaller dimension: the only
part of the lower assertion which the thickness case reads.
Source: `05-elimination.tex:618–673,870–1036`. -/
def CoarseBelow (source : RootCertificate P A) (d : ℕ) : Prop :=
  ∀ a < d, ∀ Y : Endpoint source, Y.n = a → ∀ (i : Fin (Y.d+1)) (δ : NumericalWidth),
    FloorNegligible δ (Y.samples i) → CoarseFamily Y i δ

theorem coarseBelow_of_lowerWith {origin : RootCertificate P A} {d : ℕ}
    (low : lowerWith origin (fun Y j θ => CoarseFamily Y j θ) d) : CoarseBelow origin.prepared d :=
  fun a ha Y hY i δ h => (low a ha Y hY i).2.2 δ h

/-- The geometric thickness family at a leading monomial which stays
visible along the selection. Source: `05-elimination.tex:870–1036`. -/
def ThicknessFamilyVisibleLeading (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i p δ, 1 < p →
    active X i (.coarse δ) p → ∀ Z j l s w θ,
    centerCall X i p (.coarse δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseFamily Z j θ → inherited (.coarse δ) s θ → FloorNegligible θ w →
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero, Visible θ (X.leadingSize i nz ∘ s)) →
    CoarseBelow origin.prepared X.n →
    CoarseFamily X i δ

/-- The thickness case for the coarse family. -/
theorem thickness_family_of_visible_leading (origin : RootCertificate P A)
    (immediate : SelectedLeadingFamily origin.prepared)
    (geometry : ThicknessFamilyVisibleLeading origin) :
    ThicknessWith origin (fun Y j θ => CoarseFamily Y j θ) := by
  intro given X i p mode high act Z j l s w θ call small output floor tiny low
  obtain ⟨δ, hm | hm, hθ⟩ := floor
  · subst mode
    have seen : Visible θ (X.samples i ∘ s) := by
      obtain ⟨N,hN,bound⟩ := Visible.reindex act.1 s call.1.2.1
      refine ⟨N,hN,?_⟩
      rw [hθ]
      exact bound
    exact (seen.not_negligible (thickness_selected_estimate origin given X i p (.visible δ)
      high act Z j l s w θ call small tiny)).elim
  · subst mode
    obtain ⟨nz,_,_,_,_,_⟩ := act.2.2.1
    rcases visible_or_negligible_selection θ (X.leadingSize i nz ∘ s) with
      visible | ⟨u,hu,positive,negligible⟩
    · exact geometry given X i p δ high act Z j l s w θ call small output
        ⟨δ,Or.inr rfl,hθ⟩ tiny (fun _ => visible) (coarseBelow_of_lowerWith low)
    · have strict := call.1.2.1.comp hu
      have pos : 0 < (s ∘ u) 0 := (Nat.zero_le (s 0)).trans_lt (call.1.2.1 positive)
      apply immediate given.1 X i δ (s ∘ u) strict pos
      intro nz' N
      filter_upwards [negligible N] with a ha
      change ‖X.leadingSize i nz' (s (u a))‖ ≤ δ.value (s (u a)) ^ N
      change ‖X.leadingSize i nz (s (u a))‖ ≤ θ.value (u a) ^ N at ha
      rwa [hθ] at ha

#print axioms coarseBelow_of_lowerWith
#print axioms thickness_family_of_visible_leading

end Hilbert16.CleanRoom.InductionCases
