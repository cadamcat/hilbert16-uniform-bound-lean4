import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SelectedEntryPrefixes
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
/-!
# The request of the terminal recoupling

At the last band the later request keeps the parent's labels, joins and
parameters, adds the two
terminal collar uses of the selected child, a terminal transition with budget
larger than `a` on both sides, raises the side weight above every leading
pair and the normalization of the coefficients and the collar window constant
to two, and replaces the ordinary room by a smaller one inside the
coefficient rooms.
Source: 03-separation.tex:93–94, 106–112, 1094–1099, 1118–1150, 1226–1238.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

open scoped Classical in
/-- The later request of the terminal recoupling at the selected exponent `a`,
with the smaller ordinary room `room`.
Source: 03-separation.tex:93–94, 1094–1099, 1118–1150, 1226–1238. -/
def terminalRequest {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (room : OrdinaryRoom n b) : PacketRequest m n k b where
  labels := G.request.labels
  retainedJoins := G.request.retainedJoins
  domainUses := G.request.domainUses ++
    [⟨true, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩,
      ⟨false, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩]
  minimumSideWeight := max G.request.minimumSideWeight
    (max (Hilbert16.RootTargets.leadingSideWeight F) (2 + ∑ j, |ell j|))
  minimumSideWeight_positive := lt_max_of_lt_left G.request.minimumSideWeight_positive
  maximumJoinEpsilon := G.request.maximumJoinEpsilon
  maximumJoinEpsilon_positive := G.request.maximumJoinEpsilon_positive
  derivatives := G.request.derivatives
  derivatives_sublist := G.request.derivatives_sublist
  transitions := G.request.transitions ++
    [⟨true, p, prefixCoefficients ell p, childBudget a⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget a⟩]
  normalizations := G.request.normalizations
  jetOrder := G.request.jetOrder
  taylorOrder := max G.request.taylorOrder 2
  backstep := G.request.backstep
  backstep_positive := G.request.backstep_positive
  angularBufferPowers := G.request.angularBufferPowers
  safeIntervalLength := G.request.safeIntervalLength
  safeIntervalLength_positive := G.request.safeIntervalLength_positive
  collarWindowConstant := max G.request.collarWindowConstant 2
  collarWindowConstant_positive := lt_max_of_lt_right two_pos
  ordinary := room
  ordinaryDomainRequirements := G.request.ordinaryDomainRequirements

theorem terminalRequest_wordsKept {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (room : OrdinaryRoom n b) :
    WordsKept G.request (terminalRequest G a room) :=
  WordsKept.of_subset Finset.Subset.rfl

/-- At each held join the new collar uses have an owner farther along the flag.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:223–231,505–537. -/
theorem terminalRequest_heldDemandsKept {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (room : OrdinaryRoom n b) :
    HeldDemandsKept G.request (terminalRequest G a room) := by
  refine ⟨terminalRequest_wordsKept G a room, ⟨fun _ _ _ hl _ => hl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj u hu touched
    simp only [terminalRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with old | rfl | rfl
    · exact old
    · rcases touched with h | ⟨_, h⟩
      · exact ((not_le_of_gt (G.no_later_joins j hj)) h).elim
      · cases h
    · rcases touched with h | ⟨_, h⟩
      · exact ((not_le_of_gt (G.no_later_joins j hj)) h).elim
      · cases h
  · exact fun _ _ _ hr => Or.inl hr
  · intro j hj t ht band added
    simp only [terminalRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact (added old).elim
    · exact G.control.raw_labels true p le_rfl
    · exact G.control.raw_labels false p le_rfl
  · intro j hj t ht earlier
    simp only [terminalRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (not_le_of_gt (G.no_later_joins j hj) earlier).elim
    · exact (not_le_of_gt (G.no_later_joins j hj) earlier).elim
  · exact HeldEntryPrefixes.of_selectedPath G.control.raw_labels
      (fun _ listed fresh => (fresh listed).elim)
      (fun u used fresh => by
        simp only [terminalRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at used
        rcases used.resolve_left fresh with rfl | rfl <;> exact ⟨le_rfl, a, rfl⟩)
      (fun t used fresh => by
        simp only [terminalRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at used
        rcases used.resolve_left fresh with rfl | rfl
        · exact ⟨true, _, rfl⟩
        · exact ⟨false, _, rfl⟩)

end Hilbert16.Separation
