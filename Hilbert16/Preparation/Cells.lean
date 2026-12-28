import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Hilbert16.Preparation.Statements
/-!
# Connectedness of analytic cylindrical cells

Graphs and strips over a preconnected base are continuous images of the base
or its product with an interval. Induction gives preconnectedness of every
analytic cylindrical cell.
-/

namespace Hilbert16.Preparation

open Set

/-- An analytic cylindrical cell is preconnected. -/
theorem IsAnalyticCell.isPreconnected {n : ℕ} {C : Set (Space n)}
    (hC : IsAnalyticCell C) : IsPreconnected C := by
  induction hC with
  | point => exact isPreconnected_univ
  | @graph n B hB f hf ha ih =>
      have he : (fun p => Fin.snoc p (f p)) '' B =
          {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} := by
        ext z
        constructor
        · rintro ⟨p, hp, rfl⟩
          simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, and_true] using hp
        · rintro ⟨hz, heq⟩
          refine ⟨Fin.init z, hz, ?_⟩
          change Fin.snoc (Fin.init z) (f (Fin.init z)) = z
          rw [← heq]
          exact Fin.snoc_init_self z
      rw [← he]
      exact ih.image _ (ContinuousOn.finSnoc (n := n) (X := fun _ => ℝ)
        continuousOn_id ha.continuousOn)
  | @band n B hB f g hf hg haf hag hlt ih =>
      let G : Space n × ℝ → Space (n + 1) :=
        fun u => Fin.snoc u.1 (f u.1 + (g u.1 - f u.1) * u.2)
      have hfc : ContinuousOn (fun u : Space n × ℝ => f u.1) (B ×ˢ Ioo 0 1) :=
        haf.continuousOn.comp continuousOn_fst (fun _ hu => hu.1)
      have hgc : ContinuousOn (fun u : Space n × ℝ => g u.1) (B ×ˢ Ioo 0 1) :=
        hag.continuousOn.comp continuousOn_fst (fun _ hu => hu.1)
      have hG : ContinuousOn G (B ×ˢ Ioo 0 1) :=
        ContinuousOn.finSnoc (n := n) (X := fun _ => ℝ) continuousOn_fst
          (hfc.add ((hgc.sub hfc).mul continuousOn_snd))
      have he : G '' (B ×ˢ Ioo 0 1) =
          {z : Space (n + 1) | Fin.init z ∈ B ∧
            f (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g (Fin.init z)} := by
        ext z
        constructor
        · rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
          simp only [G, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          have hd : 0 < g p - f p := sub_pos.mpr (hlt p hp)
          refine ⟨hp, ?_, ?_⟩
          · nlinarith [mul_pos hd ht.1]
          · nlinarith [mul_pos hd (sub_pos.mpr ht.2)]
        · rintro ⟨hz, hlo, hhi⟩
          have hd : 0 < g (Fin.init z) - f (Fin.init z) := sub_pos.mpr (hlt _ hz)
          refine ⟨(Fin.init z, (z (Fin.last n) - f (Fin.init z)) /
            (g (Fin.init z) - f (Fin.init z))), ⟨hz, ?_⟩, ?_⟩
          · exact ⟨div_pos (sub_pos.mpr hlo) hd,
              (div_lt_one hd).mpr (sub_lt_sub_right hhi _)⟩
          · dsimp only [G]
            have hv : f (Fin.init z) + (g (Fin.init z) - f (Fin.init z)) *
                ((z (Fin.last n) - f (Fin.init z)) /
                  (g (Fin.init z) - f (Fin.init z))) = z (Fin.last n) := by
              rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
            rw [hv]
            exact Fin.snoc_init_self z
      rw [← he]
      exact (ih.prod isPreconnected_Ioo).image G hG
  | @upperRegion n B hB f hf ha ih =>
      let G : Space n × ℝ → Space (n + 1) := fun u => Fin.snoc u.1 (f u.1 + u.2)
      have hfc : ContinuousOn (fun u : Space n × ℝ => f u.1) (B ×ˢ Ioi 0) :=
        ha.continuousOn.comp continuousOn_fst (fun _ hu => hu.1)
      have hG : ContinuousOn G (B ×ˢ Ioi 0) :=
        ContinuousOn.finSnoc (n := n) (X := fun _ => ℝ) continuousOn_fst
          (hfc.add continuousOn_snd)
      have he : G '' (B ×ˢ Ioi 0) =
          {z : Space (n + 1) | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} := by
        ext z
        constructor
        · rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
          simpa only [G, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using
            And.intro hp (lt_add_of_pos_right (f p) ht)
        · rintro ⟨hz, hlt⟩
          refine ⟨(Fin.init z, z (Fin.last n) - f (Fin.init z)),
            ⟨hz, sub_pos.mpr hlt⟩, ?_⟩
          dsimp only [G]
          rw [add_sub_cancel]
          exact Fin.snoc_init_self z
      rw [← he]
      exact (ih.prod isPreconnected_Ioi).image G hG
  | @lowerRegion n B hB f hf ha ih =>
      let G : Space n × ℝ → Space (n + 1) := fun u => Fin.snoc u.1 (f u.1 - u.2)
      have hfc : ContinuousOn (fun u : Space n × ℝ => f u.1) (B ×ˢ Ioi 0) :=
        ha.continuousOn.comp continuousOn_fst (fun _ hu => hu.1)
      have hG : ContinuousOn G (B ×ˢ Ioi 0) :=
        ContinuousOn.finSnoc (n := n) (X := fun _ => ℝ) continuousOn_fst
          (hfc.sub continuousOn_snd)
      have he : G '' (B ×ˢ Ioi 0) =
          {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) < f (Fin.init z)} := by
        ext z
        constructor
        · rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
          simpa only [G, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using
            And.intro hp (sub_lt_self (f p) ht)
        · rintro ⟨hz, hlt⟩
          refine ⟨(Fin.init z, f (Fin.init z) - z (Fin.last n)),
            ⟨hz, sub_pos.mpr hlt⟩, ?_⟩
          dsimp only [G]
          rw [sub_sub_cancel]
          exact Fin.snoc_init_self z
      rw [← he]
      exact (ih.prod isPreconnected_Ioi).image G hG
  | @cylinder n B hB ih =>
      have he : (fun u : Space n × ℝ => Fin.snoc u.1 u.2) '' (B ×ˢ univ) =
          {z : Space (n + 1) | Fin.init z ∈ B} := by
        ext z
        constructor
        · rintro ⟨⟨p, t⟩, ⟨hp, _⟩, rfl⟩
          simpa only [mem_ofPred_eq, Fin.init_snoc] using hp
        · intro hz
          exact ⟨(Fin.init z, z (Fin.last n)), ⟨hz, mem_univ _⟩, Fin.snoc_init_self z⟩
      rw [← he]
      exact (ih.prod isPreconnected_univ).image _
        (ContinuousOn.finSnoc (n := n) (X := fun _ => ℝ) continuousOn_fst continuousOn_snd)

end Hilbert16.Preparation
