import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
/-! # The angle ceiling by contradiction over the angles

Fix the items, the derivative words and the orders. A bound which holds with one constant eventually along every
sequence of configurations whose angles tend to zero, at points ready at the levels `q`, holds below one positive
ceiling of the angles with one constant and one level for each configuration: otherwise there are configurations with
angles below `1 / (q + 1)` and points ready at the level `q` which violate the bound with the constant `q`, and the
sequence bound gives one constant for all of them. The sequence bound is what the separation argument gives on one
certified family through the points: its own angles and one precision, below which the given collars lie for large
`q`, with the weight step at the request-level constant `2` of `fringe_scale_re_le`.
Source: `03-separation.tex:1096–1110,1335–1354`; `04-calculus.tex:103–109,417–425,505–558`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

/-- A bound monotone in its constant which holds, with one constant, eventually along every sequence of configurations
with angles below `1 / (q + 1)` and of their points ready at a level `level c q` chosen for each configuration, holds
below one positive ceiling of the angles with one constant and one level for each configuration. The level may depend
on the configuration: the violating points of a configuration exist at every level.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:417–425,505–558`. -/
theorem ceiling_of_sequences_at {Cfg : Type*} {Pt : Cfg → Type*} (angleBelow : ℝ → Cfg → Prop)
    (target : ∀ c, ℕ → Pt c → Prop) (estimate : ∀ c, ℝ → Pt c → Prop)
    (mono : ∀ c K K' p, K ≤ K' → estimate c K p → estimate c K' p) (level : Cfg → ℕ → ℕ)
    (sequences : ∀ (c : ℕ → Cfg) (p : ∀ q, Pt (c q)), (∀ q : ℕ, angleBelow (1 / ((q : ℝ) + 1)) (c q)) →
      (∀ q : ℕ, target (c q) (level (c q) q) (p q)) → ∃ K : ℝ, ∀ᶠ q in atTop, estimate (c q) K (p q)) :
    ∃ ceiling : ℝ, 0 < ceiling ∧
      ∀ c, angleBelow ceiling c → ∃ (K : ℝ) (q₀ : ℕ), ∀ p, target c q₀ p → estimate c K p := by
  by_contra none
  push Not at none
  choose c below bad using fun q : ℕ => none (1 / ((q : ℝ) + 1)) (by positivity)
  choose p hp hbad using fun q : ℕ => bad q q (level (c q) q)
  obtain ⟨K, eventually⟩ := sequences c p below hp
  obtain ⟨q, hq, hgood⟩ := (eventually.and (eventually_ge_atTop ⌈K⌉₊)).exists
  exact hbad q (mono (c q) K q (p q) ((Nat.le_ceil K).trans (by exact_mod_cast hgood)) hq)

/-- A bound monotone in its constant which holds, with one constant, eventually along every sequence of configurations
with angles below `1 / (q + 1)` and of their points ready at the levels `q`, holds below one positive ceiling of the
angles with one constant and one level for each configuration.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:417–425,505–558`. -/
theorem ceiling_of_sequences {Cfg : Type*} {Pt : Cfg → Type*} (angleBelow : ℝ → Cfg → Prop)
    (target : ∀ c, ℕ → Pt c → Prop) (estimate : ∀ c, ℝ → Pt c → Prop)
    (mono : ∀ c K K' p, K ≤ K' → estimate c K p → estimate c K' p)
    (sequences : ∀ (c : ℕ → Cfg) (p : ∀ q, Pt (c q)), (∀ q : ℕ, angleBelow (1 / ((q : ℝ) + 1)) (c q)) →
      (∀ q : ℕ, target (c q) q (p q)) → ∃ K : ℝ, ∀ᶠ q in atTop, estimate (c q) K (p q)) :
    ∃ ceiling : ℝ, 0 < ceiling ∧
      ∀ c, angleBelow ceiling c → ∃ (K : ℝ) (q₀ : ℕ), ∀ p, target c q₀ p → estimate c K p := by
  by_contra none
  push Not at none
  choose c below bad using fun q : ℕ => none (1 / ((q : ℝ) + 1)) (by positivity)
  choose p hp hbad using fun q : ℕ => bad q q q
  obtain ⟨K, eventually⟩ := sequences c p below hp
  obtain ⟨q, hq, hgood⟩ := (eventually.and (eventually_ge_atTop ⌈K⌉₊)).exists
  exact hbad q (mono (c q) K q (p q) ((Nat.le_ceil K).trans (by exact_mod_cast hgood)) hq)

/-- The same with one ceiling for every band, for angles bounded band by band. -/
theorem band_ceiling_of_sequences {m : ℕ} {Cfg : Type*} {Pt : Cfg → Type*} (angleBelow : Fin m → ℝ → Cfg → Prop)
    (target : ∀ c, ℕ → Pt c → Prop) (estimate : ∀ c, ℝ → Pt c → Prop)
    (mono : ∀ c K K' p, K ≤ K' → estimate c K p → estimate c K' p)
    (sequences : ∀ (c : ℕ → Cfg) (p : ∀ q, Pt (c q)), (∀ (q : ℕ) j, angleBelow j (1 / ((q : ℝ) + 1)) (c q)) →
      (∀ q : ℕ, target (c q) q (p q)) → ∃ K : ℝ, ∀ᶠ q in atTop, estimate (c q) K (p q)) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ c, (∀ j, angleBelow j (ceiling j) c) → ∃ (K : ℝ) (q₀ : ℕ), ∀ p, target c q₀ p → estimate c K p := by
  obtain ⟨ceiling, pos, serve⟩ := ceiling_of_sequences (fun x c => ∀ j, angleBelow j x c) target estimate mono
    fun c p below ready => sequences c p (fun q j => below q j) ready
  exact ⟨fun _ => ceiling, fun _ => pos, fun c below => serve c below⟩

#print axioms ceiling_of_sequences_at
#print axioms ceiling_of_sequences
#print axioms band_ceiling_of_sequences

end Hilbert16.CleanRoom
