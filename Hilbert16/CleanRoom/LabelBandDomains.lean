import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The ordinary domains of the main band use of a label

A nonterminal label is read on its own band. Include the domains of
that use when choosing the ordinary room for the label.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:46–77,95–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n : ℕ} (uses : PacketDomainUse m → List (Set (ComplexSpace n)))

def labelBandDomains (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  if h : x.2.1.val < m then uses ⟨x.1, x.2, none, ⟨x.2.1.val, h⟩, .band⟩ else []

theorem labelBandDomains_mem (x : Bool × PacketLabel m) (h : x.2.1.val < m)
    (U : Set (ComplexSpace n)) (used : U ∈ uses ⟨x.1, x.2, none, ⟨x.2.1.val, h⟩, .band⟩) :
    U ∈ labelBandDomains uses x := by
  rwa [labelBandDomains, dite_eq_left h]

theorem labelBandDomains_valid {P : Set (ComplexSpace n) → Prop}
    (valid : ∀ u U, U ∈ uses u → P U) (x : Bool × PacketLabel m)
    (U : Set (ComplexSpace n)) (listed : U ∈ labelBandDomains uses x) : P U := by
  unfold labelBandDomains at listed
  split at listed
  · exact valid _ _ listed
  · exact (List.not_mem_nil listed).elim

#print axioms labelBandDomains_mem
#print axioms labelBandDomains_valid

end Hilbert16.CleanRoom
