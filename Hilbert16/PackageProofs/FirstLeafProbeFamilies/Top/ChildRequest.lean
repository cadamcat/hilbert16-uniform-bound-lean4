import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.RootTargets.RootRequest
/-!
# Finite demands for one selected or earlier child

A single request adds both lateral child labels and collars, a transition
above the chosen exponent, the new join and its fixed normalization. The
old inner joins and their numerical parameters remain available.
Source: 03-separation.tex:91–112,1065–1116,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The new multiplier is confined to bands at or below the new join. -/
def probeChildNormalization (p : Fin m) (a : ℝ) (j : Fin m) : NormalizationRequest m where
  band := j
  exponent := fun l => if j ≤ l ∧ l = p then a else 0
  no_earlier := fun _ hi => ite_eq_right (fun h => absurd h.1 (not_le.mpr hi))

/-- The common finite child demand, before a successor family is chosen. -/
def probeChildRequest (C : PacketCore Tag F n b) (ell : Space m)
    (R : PacketRequest m n k b) (p : Fin m) (a ε : ℝ) (hε : 0 < ε) :
    PacketRequest m n k b := by
  classical
  exact { R with
    labels := R.labels ∪ probeChildLabels C ell p a
    retainedJoins := insert p R.retainedJoins
    domainUses := R.domainUses ++
      [⟨true, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩,
       ⟨false, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩]
    minimumSideWeight := max R.minimumSideWeight
      (max (Hilbert16.RootTargets.leadingSideWeight F) (2 + ∑ j, |Function.update ell p a j|))
    minimumSideWeight_positive := lt_max_of_lt_left R.minimumSideWeight_positive
    maximumJoinEpsilon := fun j => if j = p then min (R.maximumJoinEpsilon p) ε
      else R.maximumJoinEpsilon j
    maximumJoinEpsilon_positive := fun j => by
      split_ifs
      · exact lt_min (R.maximumJoinEpsilon_positive p) hε
      · exact R.maximumJoinEpsilon_positive j
    transitions := R.transitions ++ [probeChildTransition ell true p a, probeChildTransition ell false p a]
    normalizations := R.normalizations ∪
      (Finset.univ.filter (fun j : Fin m => j ≤ p)).image (probeChildNormalization p a)
    taylorOrder := max R.taylorOrder 2
    collarWindowConstant := max R.collarWindowConstant 2
    collarWindowConstant_positive := lt_max_of_lt_right two_pos }

/-- Only the new join's ceiling changes; every old join and multiplier
meets the original later-request compatibility conditions. -/
theorem probeChildRequest_extension (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b)
    (p : Fin m) (a ε : ℝ) (hε : 0 < ε)
    (joins : ∀ j ∈ R.retainedJoins, j < p) :
    LaterRequestExtension R (probeChildRequest C ell R p a ε hε) := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, le_rfl, le_max_left _ _, ?_, ?_⟩
  · exact Finset.subset_union_left
  · intro j hj
    exact Finset.mem_insert_of_mem hj
  · exact subset_rfl
  · intro u hu
    exact List.mem_append_left _ hu
  · exact le_max_left _ _
  · intro j
    simp only [probeChildRequest]
    split_ifs with h
    · subst h
      exact min_le_left _ _
    · exact le_rfl
  · intro t ht
    exact List.mem_append_left _ ht
  · exact Finset.subset_union_left
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_rfl
  · exact subset_rfl
  · exact subset_rfl
  · intro U hU
    exact hU
  · intro j hj
    have hjp : j ≠ p := ne_of_lt (joins j hj)
    simp only [probeChildRequest, ite_eq_right hjp]
    exact le_rfl
  · intro q hq
    exact hq
  · intro r hr hnot j0 hj0 l hl
    simp only [probeChildRequest, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h | ⟨j', -, rfl⟩
    · exact absurd h hnot
    · have hlt : l < p := lt_of_le_of_lt hl (joins j0 hj0)
      have hcond : ¬(j' ≤ l ∧ l = p) := fun hc => (ne_of_lt hlt) hc.2
      simp only [probeChildNormalization, ite_eq_right hcond]
  · intro t ht hj
    simp only [probeChildRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (lt_irrefl p (joins p hj)).elim
    · exact (lt_irrefl p (joins p hj)).elim

/-- The requested child and collar occur on each lateral side. -/
theorem probeChildRequest_contains (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b)
    (p : Fin m) (a ε : ℝ) (hε : 0 < ε) (sign : Bool) :
    (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈
        (probeChildRequest C ell R p a ε hε).labels ∧
      (⟨sign, PacketLabel.child p (prefixCoefficients ell p) a,
        none, p, .collar⟩ : PacketDomainUse m) ∈
        (probeChildRequest C ell R p a ε hε).domainUses ∧
      probeChildTransition ell sign p a ∈ (probeChildRequest C ell R p a ε hε).transitions := by
  classical
  cases sign <;> simp [probeChildRequest, probeChildLabels]

/-- Every original and background child of either finite transition
window is requested before the successor family is chosen. -/
theorem probeChildRequest_window_labels (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b)
    (p : Fin m) (a ε : ℝ) (hε : 0 < ε) (sign : Bool) :
    probeTransitionLabels C (probeChildTransition ell sign p a) ⊆
      (probeChildRequest C ell R p a ε hε).labels := by
  classical
  intro x hx
  exact Finset.mem_union_right _ (probeChildLabels_transition C ell p a sign hx)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
