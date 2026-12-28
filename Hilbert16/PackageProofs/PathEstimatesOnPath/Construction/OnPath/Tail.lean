import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Finite
/-!
# Statements far out on every individual path

`Tail s p` says that, for every index `q`, the property `p q u` holds for
every sufficiently large `u` in the forward range `s q < u`. The threshold
may depend on the index; constants quantified before `Tail` do not.
Source: 04-calculus.tex:36–39; 02-flags.tex:366–407.
-/

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Filter

/-- A property holding sufficiently far out on every individual forward range. -/
def Tail (s : ℕ → ℝ) (p : ℕ → ℝ → Prop) : Prop :=
  ∀ q : ℕ, ∃ M : ℝ, ∀ u, s q < u → M < u → p q u

namespace Tail

variable {s : ℕ → ℝ} {p p' : ℕ → ℝ → Prop}

theorem mono (h : Tail s p) (H : ∀ q u, s q < u → p q u → p' q u) : Tail s p' := by
  intro q
  obtain ⟨M, hM⟩ := h q
  exact ⟨M, fun u hu hMu => H q u hu (hM u hu hMu)⟩

theorem and (h₁ : Tail s p) (h₂ : Tail s p') : Tail s (fun q u => p q u ∧ p' q u) := by
  intro q
  obtain ⟨a, ha⟩ := h₁ q
  obtain ⟨b, hb⟩ := h₂ q
  exact ⟨max a b, fun u hu hMu =>
    ⟨ha u hu (lt_of_le_of_lt (le_max_left a b) hMu),
      hb u hu (lt_of_le_of_lt (le_max_right a b) hMu)⟩⟩

theorem of_forall (h : ∀ q u, s q < u → p q u) : Tail s p :=
  fun q => ⟨0, fun u hu _ => h q u hu⟩

theorem all {ι : Type*} [Finite ι] {p : ι → ℕ → ℝ → Prop} (h : ∀ i, Tail s (p i)) :
    Tail s (fun q u => ∀ i, p i q u) := by
  intro q
  have h' : ∀ i, ∀ᶠ M in atTop, ∀ u, s q < u → M < u → p i q u := by
    intro i
    obtain ⟨M, hM⟩ := h i q
    exact eventually_atTop.2 ⟨M, fun M' hM' u hu hMu => hM u hu (lt_of_le_of_lt hM' hMu)⟩
  obtain ⟨M, hM⟩ := (eventually_all.2 h').exists
  exact ⟨M, fun u hu hMu i => hM i u hu hMu⟩

/-- Every fixed lower bound for `u` holds far out. The divergence hypothesis
is not needed on individual paths; it is kept for the shape of the uniform
statement. -/
theorem start_ge (_hs : Tendsto s atTop atTop) (M : ℝ) : Tail s (fun _ u => M < u) :=
  fun _ => ⟨M, fun _ _ hMu => hMu⟩

/-- Every lower bound depending on the index holds far out. -/
theorem index_lt (f : ℕ → ℝ) : Tail s (fun q u => f q < u) :=
  fun q => ⟨f q, fun _ _ hMu => hMu⟩

/-- A property of the index alone, valid for every index. -/
theorem of_index {P : ℕ → Prop} (h : ∀ q, P q) : Tail s (fun q _ => P q) :=
  of_forall fun q _ _ => h q

/-- A property eventually valid along every individual forward range. -/
theorem of_eventually_u (h : ∀ q, ∀ᶠ u in atTop, p q u) : Tail s p := by
  intro q
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h q)
  exact ⟨M, fun u _ hMu => hM u hMu.le⟩

/-- On each individual range, a `Tail` property is eventually true. -/
theorem eventually (h : Tail s p) (q : ℕ) : ∀ᶠ u in atTop, s q < u → p q u := by
  obtain ⟨M, hM⟩ := h q
  exact eventually_atTop.2 ⟨M + 1, fun u hu hsu => hM u hsu ((lt_add_one M).trans_le hu)⟩

end Tail

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
