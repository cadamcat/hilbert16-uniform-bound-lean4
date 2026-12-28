import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem coreChildren_mem_iff
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m) (M : ℝ)
    (l : Fin m) (α : Space d) (c : ℝ) :
    c ∈ (coreChildren C sign d hd M).kids l α ↔
      c ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α ∧ c < M := by
  change c ∈ (((C.backgroundAtlas l).tree.children_left_finite sign ⟨d, hd⟩ α M).toFinset).filter
      (fun a => decide (a < M)) ↔ _
  constructor
  · intro hc
    obtain ⟨hc, hcM⟩ := Finset.mem_filter.mp hc
    have hs := (Set.Finite.mem_toFinset _).mp hc
    exact ⟨hs.1, of_decide_eq_true hcM⟩
  · rintro ⟨hc, hcM⟩
    apply Finset.mem_filter.mpr
    refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨hc, le_of_lt hcM⟩, ?_⟩
    simpa using hcM

private theorem filter_eq_if_mem_of_nodup (xs : List ℝ) (hxs : xs.Nodup) (c : ℝ) :
    xs.filter (fun a => decide (a = c)) = if c ∈ xs then [c] else [] := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hnd := List.nodup_cons.mp hxs
    by_cases hac : a = c
    · subst a
      have htail : xs.filter (fun a => decide (a = c)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        simp only [List.mem_filter, decide_eq_true_eq] at hx
        obtain ⟨hx, hxc⟩ := hx
        exact hnd.1 (hxc ▸ hx)
      simp [htail]
    · have hca : c ≠ a := Ne.symm hac
      simp [hac, hca, ih hnd.2]

private theorem factorSeries_coeffAt_mem_formula (K : BandChildren m d) (l : Fin m)
    (α : Space d) (c : ℝ) :
    TaylorSeries.coeffAt c (BandExpansion.factorSeries K l α) =
      if c ∈ K.kids l α then [TaylorTerm.factor l (Fin.snoc α c)] else [] := by
  classical
  have hmap (xs : List ℝ) :
      ((xs.map fun a => (a, TaylorTerm.factor l (Fin.snoc α a))).filter
        (fun p => decide (p.1 = c))).map Prod.snd =
      (xs.filter fun a => decide (a = c)).map
        (fun a => TaylorTerm.factor l (Fin.snoc α a)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases hac : a = c <;> simp [hac, ih]
  unfold TaylorSeries.coeffAt BandExpansion.factorSeries
  rw [hmap, filter_eq_if_mem_of_nodup _ (K.kids l α).nodup_toList c]
  by_cases hc : c ∈ K.kids l α <;> simp [hc]

/- Source: 04-calculus.tex:245–277,315–346.
Each coreChildren finset contains exactly the actual children below its
cutoff. Filtering factorSeries at c produces the same single term if c is
an actual child, and the empty list otherwise. Use finset-toList uniqueness,
not an order comparison between the two differently truncated lists.
-/
/-- factorSeries coeffAt stable.
Source: 04-calculus.tex:245–277,315–346. -/
theorem BandExpansion.factorSeries_coeffAt_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (T1 T2 c : ℝ) (hc1 : c < T1) (hc2 : c < T2) (l : Fin m) (α : Space d) :
    TaylorSeries.coeffAt c
        (BandExpansion.factorSeries (coreChildren C sign d hd T1) l α) =
      TaylorSeries.coeffAt c
        (BandExpansion.factorSeries (coreChildren C sign d hd T2) l α) := by
  rw [factorSeries_coeffAt_mem_formula, factorSeries_coeffAt_mem_formula]
  have h1 := coreChildren_mem_iff C sign hd T1 l α c
  have h2 := coreChildren_mem_iff C sign hd T2 l α c
  by_cases hc : c ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α
  · have hT1 := h1.mpr ⟨hc, hc1⟩
    have hT2 := h2.mpr ⟨hc, hc2⟩
    simp [hT1, hT2]
  · have hT1 : c ∉ (coreChildren C sign d hd T1).kids l α :=
      fun hmem => hc (h1.mp hmem).1
    have hT2 : c ∉ (coreChildren C sign d hd T2).kids l α :=
      fun hmem => hc (h2.mp hmem).1
    simp [hT1, hT2]

end Hilbert16.ExponentialMonomial
