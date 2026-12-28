import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Partitions
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.ReducedOn
/-!
# Localization

If a map into `Space m` has a bounded image and sign-defined preimages of
closed boxes, its domain is covered by finitely many sign-defined pieces
whose images have closures inside the sets of a given open cover of the
closure of the image: cut along a grid of boxes finer than a Lebesgue number
of the cover.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set Metric

variable {n : ℕ}

/-- A closed coordinate box. -/
def cBox {m : ℕ} (l r : Fin m → ℝ) : Set (Space m) := {v | ∀ j, l j ≤ v j ∧ v j ≤ r j}

theorem isClosed_cBox {m : ℕ} (l r : Fin m → ℝ) : IsClosed (cBox l r) := by
  have : cBox l r = ⋂ j, {v : Space m | l j ≤ v j ∧ v j ≤ r j} := by
    ext v; simp [cBox]
  rw [this]
  exact isClosed_iInter fun j => (isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_apply j) continuous_const)

/-- Property 3 of Lion–Rolin (localization): finitely many sign-defined pieces
of `C` whose images have closures inside the sets of an open cover.
Source: refs/lion-rolin-1997-aif-1583.txt:325–335 (propriété 3). -/
theorem localize {m : ℕ} {C : Set (Space (n + 1))} (ψ : Space (n + 1) → Space m)
    (hbox : ∀ l r : Fin m → ℝ, RSet (R (n + 1)) (C ∩ ψ ⁻¹' cBox l r))
    (hbdd : Bornology.IsBounded (ψ '' C)) {ι : Type*} (U : ι → Set (Space m))
    (hU : ∀ i, IsOpen (U i)) (hcov : closure (ψ '' C) ⊆ ⋃ i, U i) :
    ∃ (k : ℕ) (T : Fin k → Set (Space (n + 1))), (∀ l, RSet (R (n + 1)) (T l)) ∧
      (∀ l, T l ⊆ C) ∧ (∀ z ∈ C, ∃ l, z ∈ T l) ∧ ∀ l, ∃ i, closure (ψ '' T l) ⊆ U i := by
  classical
  rcases C.eq_empty_or_nonempty with hC | ⟨z₀, hz₀⟩
  · exact ⟨0, Fin.elim0, fun l => Fin.elim0 l, fun l => Fin.elim0 l,
      fun z hz => by rw [hC] at hz; exact absurd hz (notMem_empty z), fun l => Fin.elim0 l⟩
  have hK : IsCompact (closure (ψ '' C)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK hU hcov
  obtain ⟨i₀, -⟩ := mem_iUnion.mp (hcov (subset_closure (mem_image_of_mem ψ hz₀)))
  obtain ⟨R₀, hR₀⟩ := coord_bound hbdd
  set R₁ := max R₀ 0 with hR₁
  have hR₁nn : 0 ≤ R₁ := le_max_right _ _
  set h := δ / 2 with hh
  have hhpos : 0 < h := half_pos hδ
  set L : ℕ := ⌈2 * R₁ / h⌉₊ + 1 with hL
  let lo : (Fin m → Fin L) → Fin m → ℝ := fun k j => -R₁ + ((k j : ℕ) : ℝ) * h
  let hi : (Fin m → Fin L) → Fin m → ℝ := fun k j => -R₁ + (((k j : ℕ) : ℝ) + 1) * h
  let piece : (Fin m → Fin L) → Set (Space (n + 1)) := fun k => C ∩ ψ ⁻¹' cBox (lo k) (hi k)
  let e := Fintype.equivFin (Fin m → Fin L)
  refine ⟨Fintype.card (Fin m → Fin L), fun l => piece (e.symm l), fun l => hbox _ _,
    fun l => inter_subset_left, fun z hz => ?_, fun l => ?_⟩
  · -- every point lies in the box of its grid index
    have hv (j : Fin m) : |ψ z j| ≤ R₁ := le_trans (hR₀ _ (mem_image_of_mem ψ hz) j) (le_max_left _ _)
    have hnn (j : Fin m) : 0 ≤ (ψ z j + R₁) / h :=
      div_nonneg (by linarith [neg_abs_le (ψ z j), hv j]) hhpos.le
    have hlt (j : Fin m) : ⌊(ψ z j + R₁) / h⌋₊ < L := by
      have h1 : (⌊(ψ z j + R₁) / h⌋₊ : ℝ) ≤ (ψ z j + R₁) / h := Nat.floor_le (hnn j)
      have h2 : (ψ z j + R₁) / h ≤ 2 * R₁ / h :=
        div_le_div_of_nonneg_right (by linarith [le_abs_self (ψ z j), hv j]) hhpos.le
      have h3 : 2 * R₁ / h ≤ (⌈2 * R₁ / h⌉₊ : ℝ) := Nat.le_ceil _
      have h4 : (⌊(ψ z j + R₁) / h⌋₊ : ℝ) < ((⌈2 * R₁ / h⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h4
    let k : Fin m → Fin L := fun j => ⟨⌊(ψ z j + R₁) / h⌋₊, hlt j⟩
    refine ⟨e k, ?_⟩
    show z ∈ piece (e.symm (e k))
    rw [Equiv.symm_apply_apply]
    refine ⟨hz, fun j => ⟨?_, ?_⟩⟩
    · have h1 : (⌊(ψ z j + R₁) / h⌋₊ : ℝ) ≤ (ψ z j + R₁) / h := Nat.floor_le (hnn j)
      have h2 : (⌊(ψ z j + R₁) / h⌋₊ : ℝ) * h ≤ ψ z j + R₁ := by
        rwa [le_div_iff₀ hhpos] at h1
      show -R₁ + ((⌊(ψ z j + R₁) / h⌋₊ : ℕ) : ℝ) * h ≤ ψ z j
      linarith
    · have h1 : (ψ z j + R₁) / h < (⌊(ψ z j + R₁) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ψ z j + R₁ < ((⌊(ψ z j + R₁) / h⌋₊ : ℝ) + 1) * h := by
        rwa [div_lt_iff₀ hhpos] at h1
      show ψ z j ≤ -R₁ + (((⌊(ψ z j + R₁) / h⌋₊ : ℕ) : ℝ) + 1) * h
      linarith
  · -- the closure of the image of a piece is inside one set of the cover
    rcases (piece (e.symm l)).eq_empty_or_nonempty with he | ⟨z₁, hz₁⟩
    · refine ⟨i₀, ?_⟩
      show closure (ψ '' piece (e.symm l)) ⊆ U i₀
      rw [he, image_empty, closure_empty]
      exact empty_subset _
    · obtain ⟨i, hball⟩ := hleb (ψ z₁) (subset_closure (mem_image_of_mem ψ hz₁.1))
      refine ⟨i, ?_⟩
      have hsub : closure (ψ '' piece (e.symm l)) ⊆ cBox (lo (e.symm l)) (hi (e.symm l)) :=
        closure_minimal (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) (isClosed_cBox _ _)
      have hhδ : h < δ := by rw [hh]; linarith
      refine hsub.trans (fun v hv => hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro j
      have h1 := hv j
      have h2 := hz₁.2 j
      rw [Real.dist_eq, abs_lt]
      simp only [lo, hi] at h1 h2
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Hilbert16.SetCells.Reduced
