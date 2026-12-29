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

end LiftedRepresentativeProjection

end Hilbert16.Blueprint
