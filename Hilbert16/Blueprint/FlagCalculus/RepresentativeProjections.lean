import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Recovering original functions from retained representatives -/

noncomputable section

namespace Hilbert16.Blueprint

open Set
open scoped Topology

/-- Every new representative retains an original representative, its
determination and its admitted domain. The two value functions may differ;
recovery evaluates the ORIGINAL function on the retained representative.
Source: 04-calculus.tex:90–109,245–313,1006–1105. -/
structure LiftedRepresentativeProjection {Tag : Type} {d : ℕ}
    (original current : LiftedFunction Tag d) where
  representative : current.Representative → original.Representative
  tag : ∀ r, original.tag (representative r) = current.tag r
  domain : ∀ r, current.domain r ⊆ original.domain (representative r)

namespace LiftedRepresentativeProjection

variable {Tag : Type} {d : ℕ} {g h k : LiftedFunction Tag d}

def identity (g : LiftedFunction Tag d) : LiftedRepresentativeProjection g g where
  representative := id
  tag := fun _ => rfl
  domain := fun _ => Subset.rfl

def comp (M : LiftedRepresentativeProjection g h) (N : LiftedRepresentativeProjection h k) :
    LiftedRepresentativeProjection g k where
  representative := fun r => M.representative (N.representative r)
  tag := fun r => (M.tag _).trans (N.tag r)
  domain := fun r => (N.domain r).trans (M.domain (N.representative r))

/-- Local coverage of the retained old representatives constructs all OLD
ambient jets. No equality with the new function's values is assumed. -/
def recover (M : LiftedRepresentativeProjection g h) {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation h D input) :
    LiftedEvaluation g D input :=
  Hilbert16.PacketCalculus.evaluationOfLocalCoverage g D input E.lift (by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hlocal⟩ := E.locally_represented z hz
    exact ⟨W, M.representative r, hW, hzW, (M.tag r).trans htag,
      fun w hw => M.domain r (hlocal w hw).1⟩)

theorem recover_lift (M : LiftedRepresentativeProjection g h) {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation h D input) :
    (M.recover E).lift = E.lift := rfl

/-- When the retained old and new values agree on the new domain, all
independent jets agree there too. -/
theorem recover_jet_eq (M : LiftedRepresentativeProjection g h)
    (hvalue : ∀ r x, x ∈ h.domain r → g.value (M.representative r) x = h.value r x)
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation h D input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) (hz : z ∈ D) :
    (M.recover E).jet word z = E.jet word z := by
  obtain ⟨W, r, _, hzW, htag, hlocal⟩ := E.locally_represented z hz
  have hr := (hlocal z ⟨hzW, hz⟩).1
  let old : RepresentativeAt g (M.recover E).lift (input z) :=
    ⟨M.representative r, M.domain r hr, (M.tag r).trans htag⟩
  have heq : g.value (M.representative r) =ᶠ[𝓝 (input z)] h.value r := by
    filter_upwards [(h.domain_open r).mem_nhds hr] with x hx
    exact hvalue r x hx
  calc
    (M.recover E).jet word z =
        complexIndependentJet word (g.value (M.representative r)) (input z) :=
      Hilbert16.PacketCalculus.evaluation_jet_at_representative (M.recover E) hz old word
    _ = complexIndependentJet word (h.value r) (input z) :=
      (complexIndependentJet_eventuallyEq heq word).self_of_nhds
    _ = E.jet word z := ((hlocal z ⟨hzW, hz⟩).2 word).symm

end LiftedRepresentativeProjection

#print axioms LiftedRepresentativeProjection.recover
#print axioms LiftedRepresentativeProjection.recover_jet_eq

end Hilbert16.Blueprint
