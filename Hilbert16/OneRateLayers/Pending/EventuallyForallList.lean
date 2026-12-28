import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
/-!
# Finitely many eventual family properties hold together
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Induction on `L` (generalizing `P`). Nil: `K₀ := 0`, `H₀ := ⟨[]⟩`, the conclusion is vacuous.
Cons `t :: L`: from `h t (mem_cons_self)` get `K₁, H₁` and from the induction hypothesis (for `P` restricted to
`L` via `List.mem_cons_of_mem`) get `K₂, H₂`; take `K₀ := max K₁ K₂`, `H₀ := ⟨H₁.comparisons ++ H₂.comparisons⟩`
(`List.mem_append` for the expression clause and for the retention of each part); a member of `t :: L` is `t`
or in `L` (`List.mem_cons`). -/
/-- Finitely many eventual family properties, indexed by the members of a list, hold together from one
constant and one threshold on. -/
theorem eventuallyInThreshold_forall_mem {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {β : Type} (L : List β)
    (P : ∀ t ∈ L, ℝ → RateThreshold m → Prop) (h : ∀ t ht, EventuallyInThreshold T (P t ht)) :
    EventuallyInThreshold T fun K H => ∀ t ht, P t ht K H := by
  induction L with
  | nil =>
    refine ⟨0, ⟨[]⟩, ?_, ?_⟩
    · simp
    · intro K H _ _ t ht
      simp at ht
  | cons t L ih =>
    obtain ⟨K₁, H₁, hexpr₁, hev₁⟩ := h t (by simp)
    obtain ⟨K₂, H₂, hexpr₂, hev₂⟩ :=
      ih (fun t' ht' => P t' (List.mem_cons_of_mem t ht'))
        (fun t' ht' => h t' (List.mem_cons_of_mem t ht'))
    refine ⟨max K₁ K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he₁ | he₂
      · exact hexpr₁ e he₁
      · exact hexpr₂ e he₂
    · intro K H hK hret t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'L
      · exact hev₁ K H (le_trans (le_max_left K₁ K₂) hK)
          (fun e he => hret e (List.mem_append.mpr (Or.inl he)))
      · exact hev₂ K H (le_trans (le_max_right K₁ K₂) hK)
          (fun e he => hret e (List.mem_append.mpr (Or.inr he))) t' ht'L

end Hilbert16.OneRateLayers
