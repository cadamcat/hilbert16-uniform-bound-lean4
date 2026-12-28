import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
/-! # Two selected sequences in alternate places

Two selected sequences with one limit of the backgrounds, the first in the even places and the second in the odd
ones, form one selected sequence. Two nodes have the same height on it exactly when they have the same height on
both, so two interleavings with one odd part and even parts of the same heights have the same cap owners.
Source: `02-flags.tex:17–71,288–350`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Half of a large index is large. -/
theorem tendsto_half_nat : Tendsto (fun q : ℕ => q / 2) atTop atTop :=
  Nat.tendsto_div_const_atTop two_ne_zero

/-- Two sequences with one limit, in alternate places, have that limit. -/
theorem tendsto_interleave {α : Type*} {l : Filter α} {f g : ℕ → α} (hf : Tendsto f atTop l)
    (hg : Tendsto g atTop l) : Tendsto (fun q => if q % 2 = 0 then f (q / 2) else g (q / 2)) atTop l :=
  ((hf.comp tendsto_half_nat).mono_left inf_le_left).if ((hg.comp tendsto_half_nat).mono_left inf_le_left)

/-- A property of both sequences eventually holds in alternate places. -/
theorem eventually_interleave {α : Type*} {f g : ℕ → α} {P : α → Prop} (hf : ∀ᶠ q in atTop, P (f q))
    (hg : ∀ᶠ q in atTop, P (g q)) : ∀ᶠ q in atTop, P (if q % 2 = 0 then f (q / 2) else g (q / 2)) := by
  filter_upwards [tendsto_half_nat.eventually hf, tendsto_half_nat.eventually hg] with q h₁ h₂
  split
  · exact h₁
  · exact h₂

/-- A property eventually true in alternate places holds eventually on the odd part. -/
theorem eventually_interleave_odd {α : Type*} {f g : ℕ → α} {P : α → Prop}
    (h : ∀ᶠ q in atTop, P (if q % 2 = 0 then f (q / 2) else g (q / 2))) : ∀ᶠ q in atTop, P (g q) := by
  have odd : Tendsto (fun q : ℕ => 2 * q + 1) atTop atTop :=
    tendsto_atTop_mono (fun q => by change q ≤ _; omega) tendsto_id
  filter_upwards [odd.eventually h] with q hq
  rw [if_neg (by omega), show (2 * q + 1) / 2 = q by omega] at hq
  exact hq

/-- A property eventually true in alternate places holds eventually on the even part. -/
theorem eventually_interleave_even {α : Type*} {f g : ℕ → α} {P : α → Prop}
    (h : ∀ᶠ q in atTop, P (if q % 2 = 0 then f (q / 2) else g (q / 2))) : ∀ᶠ q in atTop, P (f q) := by
  have even : Tendsto (fun q : ℕ => 2 * q) atTop atTop :=
    tendsto_atTop_mono (fun q => by change q ≤ _; omega) tendsto_id
  filter_upwards [even.eventually h] with q hq
  rw [if_pos (by omega), show 2 * q / 2 = q by omega] at hq
  exact hq

/-- Two selected sequences with one limit of the backgrounds, the first in the even places and the second in the odd
ones. -/
def interleaveFlags (E S : FlagSequence F) (limit : E.backgroundLimit = S.backgroundLimit) : FlagSequence F where
  scale q := if q % 2 = 0 then E.scale (q / 2) else S.scale (q / 2)
  positive q i := by
    split_ifs
    · exact E.positive _ i
    · exact S.positive _ i
  diverges i := (tendsto_interleave (E.diverges i) (S.diverges i)).congr fun q => by split_ifs <;> rfl
  hierarchy i j h :=
    (tendsto_interleave (E.hierarchy i j h) (S.hierarchy i j h)).congr fun q => by split_ifs <;> rfl
  background q := if q % 2 = 0 then E.background (q / 2) else S.background (q / 2)
  backgroundLimit := S.backgroundLimit
  background_converges := by
    have hE : Tendsto E.background atTop (𝓝 S.backgroundLimit) := by
      rw [← limit]
      exact E.background_converges
    exact tendsto_interleave hE S.background_converges
  exact_dependency q i hi := by
    split_ifs
    · exact E.exact_dependency _ i hi
    · exact S.exact_dependency _ i hi

theorem interleaveFlags_even (E S : FlagSequence F) (limit : E.backgroundLimit = S.backgroundLimit) (q : ℕ) :
    (interleaveFlags E S limit).scale (2 * q) = E.scale q := by
  change (if 2 * q % 2 = 0 then E.scale (2 * q / 2) else S.scale (2 * q / 2)) = _
  rw [if_pos (by omega), show 2 * q / 2 = q by omega]

theorem interleaveFlags_background_even (E S : FlagSequence F) (limit : E.backgroundLimit = S.backgroundLimit)
    (q : ℕ) : (interleaveFlags E S limit).background (2 * q) = E.background q := by
  change (if 2 * q % 2 = 0 then E.background (2 * q / 2) else S.background (2 * q / 2)) = _
  rw [if_pos (by omega), show 2 * q / 2 = q by omega]

/-- Iterated exponentials grow with the number of steps. -/
theorem exp_iterate_le_add (x : ℝ) (a b : ℕ) : (Real.exp^[a]) x ≤ (Real.exp^[a + b]) x := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

/-- Two nodes have the same height on the interleaved sequence exactly when they have it on both parts. -/
theorem sameHeight_interleaveFlags (E S : FlagSequence F) (limit : E.backgroundLimit = S.backgroundLimit)
    (i j : Fin m) : SameHeight (interleaveFlags E S limit) i j ↔ SameHeight E i j ∧ SameHeight S i j := by
  constructor
  · rintro ⟨⟨N, hN⟩, M, hM⟩
    exact ⟨⟨⟨N, eventually_interleave_even (f := E.scale) (g := S.scale)
        (P := fun x : Space m => x i ≤ (Real.exp^[N]) (x j)) hN⟩, M,
        eventually_interleave_even (f := E.scale) (g := S.scale)
        (P := fun x : Space m => x j ≤ (Real.exp^[M]) (x i)) hM⟩,
      ⟨⟨N, eventually_interleave_odd (f := E.scale) (g := S.scale)
        (P := fun x : Space m => x i ≤ (Real.exp^[N]) (x j)) hN⟩, M,
        eventually_interleave_odd (f := E.scale) (g := S.scale)
        (P := fun x : Space m => x j ≤ (Real.exp^[M]) (x i)) hM⟩⟩
  · rintro ⟨⟨⟨N₁, h₁⟩, M₁, g₁⟩, ⟨N₂, h₂⟩, M₂, g₂⟩
    refine ⟨⟨N₁ + N₂, eventually_interleave (f := E.scale) (g := S.scale)
      (P := fun x : Space m => x i ≤ (Real.exp^[N₁ + N₂]) (x j)) ?_ ?_⟩,
      M₁ + M₂, eventually_interleave (f := E.scale) (g := S.scale)
      (P := fun x : Space m => x j ≤ (Real.exp^[M₁ + M₂]) (x i)) ?_ ?_⟩
    · exact h₁.mono fun q h => h.trans (exp_iterate_le_add _ _ _)
    · exact h₂.mono fun q h => h.trans (by rw [Nat.add_comm]; exact exp_iterate_le_add _ _ _)
    · exact g₁.mono fun q h => h.trans (exp_iterate_le_add _ _ _)
    · exact g₂.mono fun q h => h.trans (by rw [Nat.add_comm]; exact exp_iterate_le_add _ _ _)

/-- Two interleavings with the same odd part and even parts of the same heights have the same cap owners. -/
theorem capOwner_interleaveFlags_iff {E E' S : FlagSequence F} (limit : E.backgroundLimit = S.backgroundLimit)
    (limit' : E'.backgroundLimit = S.backgroundLimit) (same : ∀ i j, SameHeight E i j ↔ SameHeight E' i j)
    (i d : Fin m) (child : Fin k) :
    CapOwner (interleaveFlags E S limit) i d child ↔ CapOwner (interleaveFlags E' S limit') i d child := by
  have heights (a b : Fin m) :
      SameHeight (interleaveFlags E S limit) a b ↔ SameHeight (interleaveFlags E' S limit') a b := by
    rw [sameHeight_interleaveFlags, sameHeight_interleaveFlags, same]
  unfold CapOwner
  simp only [heights]

#print axioms tendsto_interleave
#print axioms eventually_interleave
#print axioms eventually_interleave_odd
#print axioms eventually_interleave_even
#print axioms interleaveFlags
#print axioms interleaveFlags_even
#print axioms interleaveFlags_background_even
#print axioms exp_iterate_le_add
#print axioms sameHeight_interleaveFlags
#print axioms capOwner_interleaveFlags_iff

end Hilbert16.CleanRoom
