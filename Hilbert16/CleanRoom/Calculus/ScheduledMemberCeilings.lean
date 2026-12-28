import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
/-! # The angular reservation of a solved member

Labels and uses contribute no old transitions. Each transition
contributes only at its own band. Thus the finite minimum of the
cleanup bounds at a held join is unchanged by all later requests,
including those that increase the working Taylor order.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:417–429,494–537,1011–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series.MemberKept

open Set Hilbert16.Blueprint PositiveAnalytic

variable {m n n₀ k v : ℕ} {b : Space n} {b₀ : Space n₀} {R Q : PacketRequest m n k b}
  (K : MemberKept m v)

theorem requested_transition (x : Fin v) (R : PacketRequest m n k b) (d : ℕ)
    (room : OrdinaryRoom n₀ b₀) (t : TransitionRequest m) :
    t ∈ (K.request R d room x).transitions ↔ t ∈ (K.base x).transitions ∨
      ∃ s ∈ R.transitions, t ∈ (K.transition x s).transitions := by
  constructor
  · intro mem
    rcases (K.holds_request R d room x).transitions t mem with h | h | ⟨z, _, h⟩ | ⟨u, _, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [K.label_free] at h
      exact (List.not_mem_nil h).elim
    · rw [K.use_free] at h
      exact (List.not_mem_nil h).elim
  · intro mem
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append.mpr (mem.imp_right List.mem_flatMap.mpr)

variable {κ : Type} [Fintype κ] (base : Fin m → ℝ) (pick : κ → Fin v) (price : κ → TransitionRequest m → ℝ)

def memberCap (R : PacketRequest m n k b) (j : Fin m) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty (α := Option κ)) fun key =>
    key.elim (base j) fun i => analyticBandCeiling (price i) (K.request R 0 R.ordinary (pick i)) j

theorem memberCap_pos (base0 : ∀ j, 0 < base j) (price0 : ∀ i t, 0 < price i t)
    (R : PacketRequest m n k b) (j : Fin m) : 0 < K.memberCap base pick price R j := by
  refine (Finset.lt_inf'_iff _).mpr ?_
  intro key _
  cases key with
  | none => exact base0 j
  | some i => exact analyticBandCeiling_positive _ (price0 i) _ _

theorem memberCap_base (R : PacketRequest m n k b) (j : Fin m) :
    K.memberCap base pick price R j ≤ base j := by
  unfold memberCap
  exact Finset.inf'_le _ (Finset.mem_univ none)

theorem memberCap_price (R : PacketRequest m n k b) (d : ℕ) (room : OrdinaryRoom n₀ b₀)
    (i : κ) {t : TransitionRequest m} (asked : t ∈ (K.request R d room (pick i)).transitions) :
    K.memberCap base pick price R t.band ≤ price i t := by
  have item := (K.requested_transition _ _ 0 R.ordinary _).mpr
    ((K.requested_transition _ _ _ _ _).mp asked)
  unfold memberCap
  exact (Finset.inf'_le _ (Finset.mem_univ (some i))).trans (analyticBandCeiling_le (price i) _ item)

theorem memberCap_band {j : Fin m}
    (same : ∀ t : TransitionRequest m, t.band = j → (t ∈ R.transitions ↔ t ∈ Q.transitions)) :
    K.memberCap base pick price R j = K.memberCap base pick price Q j := by
  unfold memberCap
  apply congrArg (Finset.univ.inf' (Finset.univ_nonempty (α := Option κ)))
  funext key
  cases key with
  | none => rfl
  | some i =>
    apply analyticBandCeiling_band
    intro t band
    rw [K.requested_transition, K.requested_transition]
    apply or_congr_right
    refine exists_congr fun s => ?_
    constructor
    · exact fun h => ⟨(same s ((K.band (pick i) s t h.2).symm.trans band)).mp h.1, h.2⟩
    · exact fun h => ⟨(same s ((K.band (pick i) s t h.2).symm.trans band)).mpr h.1, h.2⟩

theorem memberCap_retained (later : LaterRequestExtension R Q) {j : Fin m} (held : j ∈ R.retainedJoins) :
    K.memberCap base pick price R j = K.memberCap base pick price Q j :=
  K.memberCap_band base pick price fun t band => (later.joined_iff (band.symm ▸ held)).symm

#print axioms memberCap_pos
#print axioms memberCap_base
#print axioms memberCap_price
#print axioms memberCap_retained

end Hilbert16.CleanRoom.Series.MemberKept
