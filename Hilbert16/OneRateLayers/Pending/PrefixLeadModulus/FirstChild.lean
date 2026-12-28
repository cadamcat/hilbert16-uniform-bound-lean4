import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # First child of a dependent logarithmic row -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Hilbert16.Blueprint

theorem first_child_index {m k : ℕ} {F : FlagSignature m k} (r : Fin m)
    (hr : r ∉ Set.range F.freeNode) :
    ∃ s : Fin m, flagFirstIndex (F.coefficient r) = s.val ∧ r < s ∧
      0 < F.coefficient r s ∧ ∀ l, l < s → F.coefficient r l = 0 := by
  obtain ⟨s, hrs, hs, hzero⟩ := F.leading r hr
  have hex : ∃ l : ℕ, ∃ hl : l < m, F.coefficient r ⟨l, hl⟩ ≠ 0 :=
    ⟨s.val, s.isLt, hs.ne'⟩
  have hfind : Nat.find hex = s.val := by
    apply le_antisymm (Nat.find_min' hex ⟨s.isLt, hs.ne'⟩)
    by_contra h
    have hlt : Nat.find hex < s.val := by omega
    exact (Nat.find_spec hex).2
      (hzero ⟨Nat.find hex, (Nat.find_spec hex).1⟩ hlt)
  refine ⟨s, ?_, hrs, hs, hzero⟩
  rw [flagFirstIndex, dif_pos hex, hfind]

end Hilbert16.OneRateLayers.PrefixLeadModulus
