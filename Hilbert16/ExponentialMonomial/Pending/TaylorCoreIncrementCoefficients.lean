import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorCoreFactorCoefficients
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTerms
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem filter_eq_singleton_of_nodup_mem
    {L : List ℝ} {c : ℝ} (hL : L.Nodup) (hc : c ∈ L) :
    L.filter (fun a => decide (a = c)) = [c] := by
  induction L with
  | nil => simp at hc
  | cons a L ih =>
    rcases List.mem_cons.mp hc with hac | hcL
    · subst a
      have htail : L.filter (fun a => decide (a = c)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha hae
        have hac : a = c := of_decide_eq_true hae
        exact (List.nodup_cons.mp hL).1 (hac ▸ ha)
      simp [htail]
    · have hac : a ≠ c := by
        intro h
        subst a
        exact (List.nodup_cons.mp hL).1 hcL
      have htail := ih (List.nodup_cons.mp hL).2 hcL
      simp [hac, htail]

private theorem factorSeries_coeffAt_eq_ite
    (K : BandChildren m d) (c : ℝ) (l : Fin m) (α : Space d) :
    TaylorSeries.coeffAt c (BandExpansion.factorSeries K l α) =
      if c ∈ K.kids l α then [TaylorTerm.factor l (Fin.snoc α c)] else [] := by
  unfold TaylorSeries.coeffAt BandExpansion.factorSeries
  rw [List.filter_map]
  simp only [List.map_map]
  change
    List.map (fun a : ℝ => TaylorTerm.factor l (Fin.snoc α a))
      ((K.kids l α).toList.filter fun a => decide (a = c)) =
    if c ∈ K.kids l α then [TaylorTerm.factor l (Fin.snoc α c)] else []
  by_cases hc : c ∈ K.kids l α
  · have hfilter := filter_eq_singleton_of_nodup_mem
      (Finset.nodup_toList _) (Finset.mem_toList.mpr hc)
    simp [hc, hfilter]
  · have hfilter : (K.kids l α).toList.filter (fun a => decide (a = c)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha hae
      have hac : a = c := of_decide_eq_true hae
      exact hc (hac ▸ Finset.mem_toList.mp ha)
    simp [hc, hfilter]

private theorem coreChildren_kids_mem_iff
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m) (T : ℝ)
    (l : Fin m) (α : Space d) (c : ℝ) :
    c ∈ (coreChildren C sign d hd T).kids l α ↔
      c ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α ∧ c < T := by
  unfold coreChildren
  simp only [Finset.mem_filter, decide_eq_true_eq, Set.Finite.mem_toFinset,
    Set.mem_inter_iff, Set.mem_Iic]
  constructor
  · rintro ⟨⟨hc, hcT⟩, hT⟩
    exact ⟨hc, hT⟩
  · rintro ⟨hc, hT⟩
    exact ⟨⟨hc, hT.le⟩, hT⟩

private theorem coreFactorSeries_coeffAt_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (T1 T2 c : ℝ) (hc1 : c < T1) (hc2 : c < T2) (l : Fin m) (α : Space d) :
    TaylorSeries.coeffAt c
        (BandExpansion.factorSeries (coreChildren C sign d hd T1) l α) =
      TaylorSeries.coeffAt c
        (BandExpansion.factorSeries (coreChildren C sign d hd T2) l α) := by
  rw [factorSeries_coeffAt_eq_ite, factorSeries_coeffAt_eq_ite]
  have h1 : c ∈ (coreChildren C sign d hd T1).kids l α ↔
      c ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α := by
    rw [coreChildren_kids_mem_iff]
    simp [hc1]
  have h2 : c ∈ (coreChildren C sign d hd T2).kids l α ↔
      c ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α := by
    rw [coreChildren_kids_mem_iff]
    simp [hc2]
  by_cases hchild : c ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α
  · simp [hchild, h1, h2]
  · simp [hchild, h1, h2]

private theorem backgroundIncrement_coeffAt_eq_factorSeries
    (K : BandChildren m d) (c : ℝ) (l : Fin m) :
    TaylorSeries.coeffAt c (BandExpansion.backgroundIncrement K l) =
      if 0 < c then
        TaylorSeries.coeffAt c (BandExpansion.factorSeries K l 0)
      else [] := by
  unfold TaylorSeries.coeffAt BandExpansion.backgroundIncrement BandExpansion.factorSeries
  rw [List.filter_map, List.filter_map]
  simp only [Function.comp_apply, Prod.fst, List.map_map]
  by_cases hc : 0 < c
  · simp only [if_pos hc]
    rw [List.filter_filter]
    change
      List.map (fun a : ℝ => TaylorTerm.factor l (Fin.snoc (0 : Space d) a))
        ((K.kids l 0).toList.filter fun a => decide (a = c) && decide (0 < a)) =
      List.map (fun a : ℝ => TaylorTerm.factor l (Fin.snoc (0 : Space d) a))
        ((K.kids l 0).toList.filter fun a => decide (a = c))
    apply congrArg (List.map fun a : ℝ => TaylorTerm.factor l (Fin.snoc (0 : Space d) a))
    apply List.filter_congr
    intro a ha
    by_cases hae : a = c <;> simp [hae, hc]
  · simp only [if_neg hc]
    rw [List.filter_filter]
    have hnil : (K.kids l 0).toList.filter
        (fun a => decide (a = c) && decide (0 < a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      change ¬ (decide (a = c) && decide (0 < a)) = true
      by_cases hae : a = c
      · subst a
        simp [hc]
      · simp [hae]
    change
      List.map (fun a : ℝ => TaylorTerm.factor l (Fin.snoc (0 : Space d) a))
        ((K.kids l 0).toList.filter fun a => decide (a = c) && decide (0 < a)) = []
    rw [hnil]
    rfl

/- Source: 04-calculus.tex:245–277,315–346.
Use the factor-series coefficient statement at prefix0, with the additional
strict-positive filter in backgroundIncrement. At c<=0 both coefficient
lists are empty; at c>0 that extra filter retains exactly the same singleton.
-/
/-- backgroundIncrement coeffAt stable.
Source: 04-calculus.tex:245–277,315–346. -/
theorem BandExpansion.backgroundIncrement_coeffAt_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (T1 T2 c : ℝ) (hc1 : c < T1) (hc2 : c < T2) (l : Fin m) :
    TaylorSeries.coeffAt c
        (BandExpansion.backgroundIncrement (coreChildren C sign d hd T1) l) =
      TaylorSeries.coeffAt c
        (BandExpansion.backgroundIncrement (coreChildren C sign d hd T2) l) := by
  rw [backgroundIncrement_coeffAt_eq_factorSeries,
    backgroundIncrement_coeffAt_eq_factorSeries]
  by_cases hpos : 0 < c
  · simpa [hpos] using coreFactorSeries_coeffAt_stable C sign hd T1 T2 c hc1 hc2 l 0
  · simp [hpos]

end Hilbert16.ExponentialMonomial
