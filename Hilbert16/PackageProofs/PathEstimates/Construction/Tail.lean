import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Finite
/-!
# Statements uniform along a tail of anchors

`Tail s p` says that `p q u` holds for every sufficiently large index `q`
and every `u` in the corresponding forward range `s q < u`.
-/

namespace Hilbert16.PackageProofs.PathEstimates

open Filter

/-- A property of all large indices on their full forward ranges. -/
def Tail (s : ℕ → ℝ) (p : ℕ → ℝ → Prop) : Prop :=
  ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ u, s q < u → p q u

namespace Tail

variable {s : ℕ → ℝ} {p p' : ℕ → ℝ → Prop}

theorem mono (h : Tail s p) (H : ∀ q u, s q < u → p q u → p' q u) : Tail s p' := by
  obtain ⟨q₀, hq₀⟩ := h
  exact ⟨q₀, fun q hq u hu => H q u hu (hq₀ q hq u hu)⟩

theorem and (h₁ : Tail s p) (h₂ : Tail s p') : Tail s (fun q u => p q u ∧ p' q u) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨max a b, fun q hq u hu =>
    ⟨ha q (le_of_max_le_left hq) u hu, hb q (le_of_max_le_right hq) u hu⟩⟩

theorem of_forall (h : ∀ q u, s q < u → p q u) : Tail s p := ⟨0, fun q _ u hu => h q u hu⟩

theorem of_eventually (h : ∀ᶠ q in atTop, ∀ u, s q < u → p q u) : Tail s p := by
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 h
  exact ⟨q₀, hq₀⟩

theorem of_eventually_index {P : ℕ → Prop} (h : ∀ᶠ q in atTop, P q) :
    Tail s (fun q _ => P q) :=
  of_eventually (h.mono fun _ hq _ _ => hq)

theorem all {ι : Type*} [Finite ι] {p : ι → ℕ → ℝ → Prop} (h : ∀ i, Tail s (p i)) :
    Tail s (fun q u => ∀ i, p i q u) := by
  have h' : ∀ i, ∀ᶠ q in atTop, ∀ u, s q < u → p i q u := by
    intro i
    obtain ⟨q₀, hq₀⟩ := h i
    exact eventually_atTop.2 ⟨q₀, hq₀⟩
  have := eventually_all.2 h'
  exact of_eventually (this.mono fun q hq u hu i => hq i u hu)

theorem start_ge (hs : Tendsto s atTop atTop) (M : ℝ) : Tail s (fun _ u => M < u) :=
  of_eventually ((hs.eventually (eventually_ge_atTop M)).mono fun _ hq _ hu => lt_of_le_of_lt hq hu)

theorem start_index_ge (hs : Tendsto s atTop atTop) (M : ℝ) : Tail s (fun q _ => M ≤ s q) :=
  of_eventually_index (hs.eventually (eventually_ge_atTop M))

end Tail

end Hilbert16.PackageProofs.PathEstimates
