import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Finite joins retaining old derivative demands -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Combine a base state request `Q` with a prepared later source request `S'`
by unioning `labels`, `domainUses`, `transitions` and the ordinary domain requirements,
shrinking the ordinary room inside `Q.ordinary.smaller ∩ S'.ordinary.smaller`, and taking all
numerical/order controls from `S'`. -/
def laterRequestJoin {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) : PacketRequest m n k b :=
  { S' with
    labels := Q.labels ∪ S'.labels
    domainUses := Q.domainUses ++ S'.domainUses
    transitions := Q.transitions ++ S'.transitions
    ordinaryDomainRequirements := Q.ordinaryDomainRequirements ++ S'.ordinaryDomainRequirements
    ordinary := (Q.ordinary.bounded_refinement_within
      S'.ordinary.smaller S'.ordinary.smaller_open S'.ordinary.contains_germ).choose }

theorem laterRequestJoin_ordinary_larger_subset_left {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) :
    (laterRequestJoin Q S').ordinary.larger ⊆ Q.ordinary.smaller :=
  (Q.ordinary.bounded_refinement_within
    S'.ordinary.smaller S'.ordinary.smaller_open S'.ordinary.contains_germ).choose_spec.1

theorem laterRequestJoin_ordinary_larger_subset_right {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) :
    (laterRequestJoin Q S').ordinary.larger ⊆ S'.ordinary.smaller :=
  (Q.ordinary.bounded_refinement_within
    S'.ordinary.smaller S'.ordinary.smaller_open S'.ordinary.contains_germ).choose_spec.2.1

theorem laterRequestJoin_refines_right {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) :
    S'.Refines (laterRequestJoin Q S') := by
  have hsmall : (laterRequestJoin Q S').ordinary.smaller ⊆
      (laterRequestJoin Q S').ordinary.larger :=
    subset_closure.trans (laterRequestJoin Q S').ordinary.closure_inside
  have hSsmall : S'.ordinary.smaller ⊆ S'.ordinary.larger :=
    subset_closure.trans S'.ordinary.closure_inside
  refine ⟨Finset.subset_union_right, Subset.rfl, Subset.rfl,
    fun _ hu => List.mem_append_right _ hu, le_rfl, fun _ => le_rfl,
    fun _ ht => List.mem_append_right _ ht, Subset.rfl, le_rfl, le_rfl, le_rfl,
    hsmall.trans (laterRequestJoin_ordinary_larger_subset_right Q S'),
    (laterRequestJoin_ordinary_larger_subset_right Q S').trans hSsmall,
    fun _ hU => List.mem_append_right _ hU⟩

@[simp] theorem laterRequestJoin_retainedJoins {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) :
    (laterRequestJoin Q S').retainedJoins = S'.retainedJoins := rfl

/-- Retain old derivative words when selecting an old successor for a new
output request. The numerical controls are those of the prepared new request.
Source: 03-separation.tex:106–112; 04-calculus.tex:34–39,101–109. -/
def laterWordRequestJoin {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) : PacketRequest m n k b :=
  { laterRequestJoin Q S' with
    derivatives := Q.derivatives ∪ S'.derivatives
    derivatives_sublist := Q.derivatives_sublist.union S'.derivatives_sublist }

/-- Retaining old words does not add retained joins.
Source: 03-separation.tex:197–204; 04-calculus.tex:101–109. -/
@[simp] theorem laterWordRequestJoin_retainedJoins {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) :
    (laterWordRequestJoin Q S').retainedJoins = S'.retainedJoins := rfl

end Hilbert16.Blueprint
