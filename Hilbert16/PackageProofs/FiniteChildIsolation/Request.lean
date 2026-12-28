import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SelectedEntryPrefixes
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.LeadingBuffer
/-!
# The request of a child coupling

To couple the selected child `a` of the prefix at level `p`, the later
request adds to the parent's request: the selected child label and the labels
of the later truncation children on both sides, a transition at the prefix
with budget larger than `a`, the join `p`, the normalizations of the bands
`j ≤ p` by the new exponent `a`, Taylor order two, a collar window constant
two, a side weight above every leading pair and above the normalization of
the new coefficients, and a join-parameter ceiling `ε` at the new join (chosen
below every earlier child's contour parameter and precision).
Source: 03-separation.tex:91–112, 1065–1111.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The transition budget of a child request: one unit above the exponent and
above zero. Source: 03-separation.tex:1080–1087. -/
def childBudget (a : ℝ) : ℝ := max a 0 + 1

open scoped Classical in
/-- The labels of the truncation children above `a` on one side, up to the
truncation bound of the child transition. Source: 03-separation.tex:1080–1087. -/
def laterChildLabels (C : PacketCore Tag F n b) (p : Fin m) (ell : Space m) (a : ℝ)
    (sign : Bool) : Finset (Bool × PacketLabel m) :=
  (((C.tree.children_left_finite sign p (prefixCoefficients ell p)
      (max 0 (childBudget a) + 1)).toFinset).filter (fun c => a < c)).image
    (fun c => (sign, PacketLabel.child p (prefixCoefficients ell p) c))

/-- The normalization of band `j` by the new exponent `a` at index `p`; it
vanishes below the band. Source: 03-separation.tex:270–294. -/
def childNormalization (p : Fin m) (a : ℝ) (j : Fin m) : NormalizationRequest m where
  band := j
  exponent := fun l => if j ≤ l ∧ l = p then a else 0
  no_earlier := fun _ hi => ite_eq_right (fun h => absurd h.1 (not_le.mpr hi))

open scoped Classical in
/-- The later request of the child coupling at the selected exponent `a`, with
join-parameter ceiling `ε` at the new join `p`.
Source: 03-separation.tex:91–112, 1065–1111. -/
def childRequest {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell) (a ε : ℝ)
    (hε : 0 < ε) : PacketRequest m n k b where
  labels := G.request.labels ∪
    ({(true, PacketLabel.child p (prefixCoefficients ell p) a),
      (false, PacketLabel.child p (prefixCoefficients ell p) a)} ∪
      (laterChildLabels C p ell a true ∪ laterChildLabels C p ell a false))
  retainedJoins := insert p G.request.retainedJoins
  domainUses := G.request.domainUses
  minimumSideWeight := max G.request.minimumSideWeight
    (max (Hilbert16.PackageProofs.FiniteChildIsolation.leadingSideWeight F) (2 + ∑ j, |Function.update ell p a j|))
  minimumSideWeight_positive := lt_max_of_lt_left G.request.minimumSideWeight_positive
  maximumJoinEpsilon := fun j =>
    if j = p then min (G.request.maximumJoinEpsilon p) ε else G.request.maximumJoinEpsilon j
  maximumJoinEpsilon_positive := fun j => by
    split_ifs
    · exact lt_min (G.request.maximumJoinEpsilon_positive p) hε
    · exact G.request.maximumJoinEpsilon_positive j
  derivatives := G.request.derivatives
  derivatives_sublist := G.request.derivatives_sublist
  transitions := G.request.transitions ++
    [⟨true, p, prefixCoefficients ell p, childBudget a⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget a⟩]
  normalizations := G.request.normalizations ∪
    (Finset.univ.filter (fun j : Fin m => j ≤ p)).image (childNormalization p a)
  jetOrder := G.request.jetOrder
  taylorOrder := max G.request.taylorOrder 2
  backstep := G.request.backstep
  backstep_positive := G.request.backstep_positive
  angularBufferPowers := G.request.angularBufferPowers
  safeIntervalLength := G.request.safeIntervalLength
  safeIntervalLength_positive := G.request.safeIntervalLength_positive
  collarWindowConstant := max G.request.collarWindowConstant 2
  collarWindowConstant_positive := lt_max_of_lt_right two_pos
  ordinary := G.request.ordinary
  ordinaryDomainRequirements := G.request.ordinaryDomainRequirements

theorem childRequest_wordsKept {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a ε : ℝ) (hε : 0 < ε) :
    WordsKept G.request (childRequest G a ε hε) :=
  WordsKept.of_subset Finset.Subset.rfl

/-- A nonterminal child request adds labels after the entering bands of
the previously retained joins. Its new normalizations use the child rate. -/
theorem childRequest_heldDemandsKept {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a ε : ℝ) (hε : 0 < ε) (hp : p.val + 1 < m) :
    HeldDemandsKept G.request (childRequest G a ε hε) := by
  classical
  refine ⟨childRequest_wordsKept G a ε hε, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj l hl covered
    rcases Finset.mem_union.mp hl with old | added
    · exact old
    have laterLevel (sign : Bool) (member : l ∈ laterChildLabels C p ell a sign) :
        l.2.1.val = p.val + 1 := by
      rcases Finset.mem_image.mp member with ⟨_, _, rfl⟩
      rfl
    have level : l.2.1.val = p.val + 1 := by
      rcases Finset.mem_union.mp added with direct | later
      · rcases Finset.mem_insert.mp direct with rfl | remaining
        · rfl
        · rcases Finset.mem_singleton.mp remaining with rfl
          rfl
      · exact (Finset.mem_union.mp later).elim (laterLevel true) (laterLevel false)
    have before : j.val < p.val := G.no_later_joins j hj
    rcases covered with entering | terminal <;> omega
  · intro _ _ _ used _
    exact used
  · intro j hj r hr
    rcases Finset.mem_union.mp hr with old | added
    · exact Or.inl old
    · obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp added
      right
      intro i hi
      have before : i < p := lt_of_le_of_lt hi (G.no_later_joins j hj)
      exact if_neg (fun equal => (ne_of_lt before) equal.2)
  · intro j hj t ht band added
    simp only [childRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact (added old).elim
    · exact G.control.raw_labels true p le_rfl
    · exact G.control.raw_labels false p le_rfl
  · intro j hj t ht earlier
    simp only [childRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (not_le_of_gt (G.no_later_joins j hj) earlier).elim
    · exact (not_le_of_gt (G.no_later_joins j hj) earlier).elim
  · exact HeldEntryPrefixes.of_selectedPath G.control.raw_labels
      (fun x listed fresh => by
        have later (sign : Bool) (member : x ∈ laterChildLabels C p ell a sign) :
            ∃ c, x.2 = PacketLabel.child p (prefixCoefficients ell p) c := by
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp member
          exact ⟨c, rfl⟩
        rcases Finset.mem_union.mp ((Finset.mem_union.mp listed).resolve_left fresh) with direct | added
        · rcases Finset.mem_insert.mp direct with rfl | remaining
          · exact ⟨a, rfl⟩
          · obtain rfl := Finset.mem_singleton.mp remaining
            exact ⟨a, rfl⟩
        · exact (Finset.mem_union.mp added).elim (later true) (later false))
      (fun _ used fresh => (fresh used).elim)
      (fun t used fresh => by
        simp only [childRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at used
        rcases used.resolve_left fresh with rfl | rfl
        · exact ⟨true, _, rfl⟩
        · exact ⟨false, _, rfl⟩)

end Hilbert16.PackageProofs.FiniteChildIsolation
