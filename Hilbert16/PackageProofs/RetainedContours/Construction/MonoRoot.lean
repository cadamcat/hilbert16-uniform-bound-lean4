import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
/-!
# Continuous roots of strictly monotone functions

If `F u t` is jointly continuous and strictly monotone in `t` on a moving
interval with opposite nonzero signs at the endpoints, the unique root moves
continuously in `u`. Used for the good- and side-contour selections.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Set Filter
open scoped Topology

/-- Unique root in the open interval from opposite endpoint signs. -/
theorem exists_unique_root_of_strictMono {lo hi : ℝ} (hlo : lo < hi) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc lo hi)) (hmono : StrictMonoOn g (Icc lo hi))
    (h0 : (g lo < 0 ∧ 0 < g hi) ∨ (g lo > 0 ∧ 0 > g hi)) :
    ∃! t, t ∈ Ioo lo hi ∧ g t = 0 := by
  have hmem : ∀ a b : ℝ, a ∈ Icc lo hi → b ∈ Icc lo hi → g a = g b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd (hmono ha hb h) (by rw [hab]; exact lt_irrefl _)
    · exact h
    · exact absurd (hmono hb ha h) (by rw [hab]; exact lt_irrefl _)
  rcases h0 with ⟨hlo0, hhi0⟩ | ⟨hlo0, hhi0⟩
  · have hsub : Ioo (g lo) (g hi) ⊆ g '' Ioo lo hi :=
      intermediate_value_Ioo hlo.le hcont
    have h0mem : (0 : ℝ) ∈ Ioo (g lo) (g hi) := ⟨hlo0, hhi0⟩
    obtain ⟨t, htmem, ht0⟩ := hsub h0mem
    refine ⟨t, ⟨htmem, ht0⟩, ?_⟩
    intro s ⟨hsmem, hs0⟩
    have hsI : s ∈ Icc lo hi := Ioo_subset_Icc_self hsmem
    have htI : t ∈ Icc lo hi := Ioo_subset_Icc_self htmem
    exact hmem s t hsI htI (hs0.trans ht0.symm)
  · have hsub : Ioo (g hi) (g lo) ⊆ g '' Ioo lo hi :=
      intermediate_value_Ioo' hlo.le hcont
    have h0mem : (0 : ℝ) ∈ Ioo (g hi) (g lo) := ⟨hhi0, hlo0⟩
    obtain ⟨t, htmem, ht0⟩ := hsub h0mem
    refine ⟨t, ⟨htmem, ht0⟩, ?_⟩
    intro s ⟨hsmem, hs0⟩
    have hsI : s ∈ Icc lo hi := Ioo_subset_Icc_self hsmem
    have htI : t ∈ Icc lo hi := Ioo_subset_Icc_self htmem
    exact hmem s t hsI htI (hs0.trans ht0.symm)

/-- The unique root moves continuously. -/
theorem continuous_root {S : ℝ} {lo hi : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hlo : ∀ u, S < u → lo u < hi u)
    (hlo_c : ContinuousOn lo (Ioi S)) (hhi_c : ContinuousOn hi (Ioi S))
    (hF : ∀ u t, S < u → lo u ≤ t → t ≤ hi u →
      ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (u, t))
    (hmono : ∀ u, S < u → StrictMonoOn (F u) (Icc (lo u) (hi u)))
    (hsign : ∀ u, S < u → (F u (lo u) < 0 ∧ 0 < F u (hi u)) ∨
      (F u (lo u) > 0 ∧ 0 > F u (hi u))) :
    ∃ r : ℝ → ℝ, (∀ u (_ : S < u), r u ∈ Ioo (lo u) (hi u) ∧ F u (r u) = 0) ∧
      ContinuousOn r (Ioi S) := by
  have hcontI : ∀ u (hu : S < u), ContinuousOn (F u) (Icc (lo u) (hi u)) := by
    intro u hu
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have hpt : ContinuousAt (fun s : ℝ => (u, s)) t :=
      continuousAt_const.prodMk continuousAt_id
    exact ContinuousAt.comp (f := fun s : ℝ => (u, s))
      (hF u t hu ht.1 ht.2) hpt
  have hex : ∀ u (hu : S < u), ∃! t, t ∈ Ioo (lo u) (hi u) ∧ F u t = 0 :=
    fun u hu => exists_unique_root_of_strictMono (hlo u hu) (hcontI u hu)
      (hmono u hu) (hsign u hu)
  choose r hr_mem hr_eq using fun u hu => ExistsUnique.exists (hex u hu)
  have huniq : ∀ u (hu : S < u) {t}, t ∈ Ioo (lo u) (hi u) → F u t = 0 →
      r u hu = t :=
    fun u hu t ht hFt => (hex u hu).unique ⟨hr_mem u hu, hr_eq u hu⟩ ⟨ht, hFt⟩
  refine ⟨fun u => if hu : S < u then r u hu else 0, ?_, ?_⟩
  · intro u hu
    show (if hu : S < u then r u hu else 0) ∈ Ioo (lo u) (hi u) ∧
      F u (if hu : S < u then r u hu else 0) = 0
    rw [dif_pos hu]
    exact ⟨hr_mem u hu, hr_eq u hu⟩
  · intro u0 hu0
    have hu0' : S < u0 := hu0
    have hmem0 := hr_mem u0 hu0'
    have hF0 := hr_eq u0 hu0'
    set t0 := r u0 hu0' with ht0def
    have ⟨hlo0, hhi0⟩ := hmem0
    have ha : 0 < t0 - lo u0 := sub_pos.mpr hlo0
    have hb : 0 < hi u0 - t0 := sub_pos.mpr hhi0
    have hrt0 : (if hu : S < u0 then r u0 hu else 0) = t0 := dif_pos hu0'
    unfold ContinuousWithinAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min (min ((t0 - lo u0) / 2) ((hi u0 - t0) / 2)) (ε / 2) with hδdef
    have hδlo : δ ≤ (t0 - lo u0) / 2 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have hδhi : δ ≤ (hi u0 - t0) / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hδε : δ ≤ ε / 2 := min_le_right _ _
    have hδpos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hmδ : t0 - δ ∈ Ioo (lo u0) (hi u0) := ⟨by linarith, by linarith⟩
    have hpδ : t0 + δ ∈ Ioo (lo u0) (hi u0) := ⟨by linarith, by linarith⟩
    have hmδI : t0 - δ ∈ Icc (lo u0) (hi u0) := Ioo_subset_Icc_self hmδ
    have hpδI : t0 + δ ∈ Icc (lo u0) (hi u0) := Ioo_subset_Icc_self hpδ
    have ht0I : t0 ∈ Icc (lo u0) (hi u0) := Ioo_subset_Icc_self hmem0
    have hsign_lo : F u0 (t0 - δ) < 0 := by
      have hlt : F u0 (t0 - δ) < F u0 t0 :=
        hmono u0 hu0' hmδI ht0I (by linarith)
      rw [hF0] at hlt
      exact hlt
    have hsign_hi : 0 < F u0 (t0 + δ) := by
      have hlt : F u0 t0 < F u0 (t0 + δ) :=
        hmono u0 hu0' ht0I hpδI (by linarith)
      rw [hF0] at hlt
      exact hlt
    -- persistence of the signs and the inclusions
    have hFm : ContinuousAt (fun u : ℝ => F u (t0 - δ)) u0 :=
      ContinuousAt.comp (f := fun u : ℝ => (u, t0 - δ))
        (hF u0 (t0 - δ) hu0' hmδ.1.le hmδ.2.le)
        (continuousAt_id.prodMk continuousAt_const)
    have hFp : ContinuousAt (fun u : ℝ => F u (t0 + δ)) u0 :=
      ContinuousAt.comp (f := fun u : ℝ => (u, t0 + δ))
        (hF u0 (t0 + δ) hu0' hpδ.1.le hpδ.2.le)
        (continuousAt_id.prodMk continuousAt_const)
    have hlo_at : ContinuousAt lo u0 :=
      hlo_c.continuousAt (isOpen_Ioi.mem_nhds hu0')
    have hhi_at : ContinuousAt hi u0 :=
      hhi_c.continuousAt (isOpen_Ioi.mem_nhds hu0')
    have e1 : (fun u : ℝ => F u (t0 - δ)) ⁻¹' Iio 0 ∈ 𝓝 u0 :=
      hFm.preimage_mem_nhds (isOpen_Iio.mem_nhds hsign_lo)
    have e2 : (fun u : ℝ => F u (t0 + δ)) ⁻¹' Ioi 0 ∈ 𝓝 u0 :=
      hFp.preimage_mem_nhds (isOpen_Ioi.mem_nhds hsign_hi)
    have e3 : lo ⁻¹' Iio (t0 - δ) ∈ 𝓝 u0 :=
      hlo_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hmδ.1)
    have e4 : hi ⁻¹' Ioi (t0 + δ) ∈ 𝓝 u0 :=
      hhi_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpδ.2)
    obtain ⟨ρ1, hρ1pos, hρ1⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem e1 e2) e3) e4)
    have hball : Metric.ball u0 ρ1 ∈ 𝓝[Ioi S] u0 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds u0 hρ1pos)
    filter_upwards [hball, self_mem_nhdsWithin] with u hu huS
    have hu0u : dist u u0 < ρ1 := Metric.mem_ball.mp hu
    have huS' : S < u := huS
    have h1 : F u (t0 - δ) < 0 := (hρ1 hu0u).1.1.1
    have h2 : 0 < F u (t0 + δ) := (hρ1 hu0u).1.1.2
    have h3 : lo u < t0 - δ := (hρ1 hu0u).1.2
    have h4 : t0 + δ < hi u := (hρ1 hu0u).2
    have hru : (if hu : S < u then r u hu else 0) = r u huS' := dif_pos huS'
    have hrmem := hr_mem u huS'
    have hr0 := hr_eq u huS'
    have hlow : t0 - δ < r u huS' := by
      by_contra hle
      have hle' : r u huS' ≤ t0 - δ := le_of_not_gt hle
      have hmem : r u huS' ∈ Icc (lo u) (hi u) := Ioo_subset_Icc_self hrmem
      have hm2 : t0 - δ ∈ Icc (lo u) (hi u) := ⟨h3.le, by linarith⟩
      rcases eq_or_lt_of_le hle' with heq | hlt
      · rw [← heq, hr0] at h1
        exact lt_irrefl _ h1
      · have hlt' := hmono u huS' hmem hm2 hlt
        rw [hr0] at hlt'
        exact lt_irrefl _ (hlt'.trans h1)
    have hhigh : r u huS' < t0 + δ := by
      by_contra hle
      have hle' : t0 + δ ≤ r u huS' := le_of_not_gt hle
      have hmem : r u huS' ∈ Icc (lo u) (hi u) := Ioo_subset_Icc_self hrmem
      have hm2 : t0 + δ ∈ Icc (lo u) (hi u) := ⟨by linarith, h4.le⟩
      rcases eq_or_lt_of_le hle' with heq | hlt
      · rw [heq, hr0] at h2
        exact lt_irrefl _ h2
      · have hlt' := hmono u huS' hm2 hmem hlt
        rw [hr0] at hlt'
        exact lt_irrefl _ (h2.trans hlt')
    rw [hru, hrt0]
    have hbd : |r u huS' - t0| < ε := by
      rw [abs_lt]
      constructor <;> linarith
    rw [Real.dist_eq]
    exact hbd

end Hilbert16.PackageProofs.RetainedContours
