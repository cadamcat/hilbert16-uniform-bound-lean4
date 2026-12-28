import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagCalculus.SelectedEntryPrefixes
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootRequest
/-!
# Finite requests at a terminal transition

The later request keeps every old join and normalization. It requests the
selected child and the finite later children, two terminal collars and a
larger transition budget, and permits a smaller ordinary room.
Source: 03-separation.tex:91–112,1065–1116,1226–1238.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The transition budget of a child request: one unit above the exponent and
above zero. Source: 03-separation.tex:1080–1087. -/
def terminalBudget (a : ℝ) : ℝ := max a 0 + 1

open scoped Classical in
/-- The labels of the truncation children above `a` on one side, up to the
truncation bound of the child transition. Source: 03-separation.tex:1080–1087. -/
def laterChildLabels (C : PacketCore Tag F n b) (p : Fin m) (ell : Space m) (a : ℝ)
    (sign : Bool) : Finset (Bool × PacketLabel m) :=
  (((C.tree.children_left_finite sign p (prefixCoefficients ell p)
      (max 0 (terminalBudget a) + 1)).toFinset).filter (fun c => a < c)).image
    (fun c => (sign, PacketLabel.child p (prefixCoefficients ell p) c))

/-- The finite budget exceeds the selected exponent. -/
theorem terminalBudget_gt (a : ℝ) : a < terminalBudget a := by
  dsimp [terminalBudget]
  linarith [le_max_left a (0 : ℝ)]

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
    [⟨true, p, prefixCoefficients ell p, terminalBudget a⟩,
      ⟨false, p, prefixCoefficients ell p, terminalBudget a⟩]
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

/-- The constructed request extends the old one, keeping every selected join
and old normalization and permitting the supplied smaller ordinary room. -/
theorem terminalRequest_extension {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (room : OrdinaryRoom n b) (hsmaller : room.smaller ⊆ G.request.ordinary.smaller)
    (hlarger : room.larger ⊆ G.request.ordinary.larger) :
    LaterRequestExtension G.request (terminalRequest G a room) := by
  refine ⟨⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
    fun _ hu => List.mem_append_left _ hu,
    le_max_left _ _, fun _ => le_rfl,
    fun _ ht => List.mem_append_left _ ht,
    Finset.Subset.rfl, le_rfl,
    le_max_left _ _, le_rfl,
    hsmaller, hlarger, fun _ hU => hU⟩,
    fun _ _ => le_rfl,
    fun _ hp => hp,
    le_rfl,
    le_max_left _ _,
    fun r hr hnot => (hnot hr).elim, ?_⟩
  · intro t ht hj
    simp only [terminalRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (lt_irrefl p (G.no_later_joins p hj)).elim
    · exact (lt_irrefl p (G.no_later_joins p hj)).elim

end Hilbert16.PackageProofs.TerminalIsolation
