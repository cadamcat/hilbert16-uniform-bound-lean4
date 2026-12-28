import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.GraphArcs
import Hilbert16.Preparation.OpenRegions
import Hilbert16.Preparation.ScalarCellTopology
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.VerticalArcs
/-!
# Geometry of planar analytic cells

A planar analytic cylindrical cell is open, a singleton, or the image
of a definable regular analytic arc.
-/

namespace Hilbert16.Preparation

open Set

/-- A planar analytic cell is open, a point, or a regular analytic arc image. -/
theorem IsAnalyticCell.planar_cases {C : Set (Space 2)}
    (hC : IsAnalyticCell C) :
    IsOpen C ∨ (∃ a : Space 2, C = {a}) ∨
      ∃ (I : Set ℝ) (γ : ℝ → Space 2),
        IsRegularAnalyticArc I γ ∧ C = γ '' I := by
  have hIoi (a : ℝ) : GloballySubanalytic {x : Space 1 | x 0 ∈ Ioi a} := by
    simpa only [mem_Ioi, MvPolynomial.eval_C, MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_lt (MvPolynomial.C a) (MvPolynomial.X (0 : Fin 1))
  have hIio (a : ℝ) : GloballySubanalytic {x : Space 1 | x 0 ∈ Iio a} := by
    simpa only [mem_Iio, MvPolynomial.eval_C, MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_lt (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C a)
  have hvertical (a : Space 1) (I : Set ℝ) :
      {z : Space 2 | Fin.init z = a ∧ z (Fin.last 1) ∈ I} =
        (fun t : ℝ => (Fin.snoc a t : Space 2)) '' I := by
    ext z
    constructor
    · rintro ⟨hz, ht⟩
      refine ⟨z (Fin.last 1), ht, ?_⟩
      rw [← hz]
      exact Fin.snoc_init_self z
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Fin.init_snoc _ _, ht⟩
  cases hC with
  | graph hB f hf ha =>
      rename_i B
      rcases hB.isOpen_or_singleton with hBo | ⟨a, rfl⟩
      · right; right
        refine ⟨{t : ℝ | (fun _ : Fin 1 => t) ∈ B},
          (fun t : ℝ => (Fin.snoc (fun _ : Fin 1 => t)
            (f (fun _ : Fin 1 => t)) : Space 2)),
          hB.isRegularAnalyticArc_graph hBo f hf ha, ?_⟩
        ext z
        constructor
        · rintro ⟨hz, hval⟩
          have hu : (fun _ : Fin 1 => z 0) = Fin.init z := by
            ext i
            rw [Fin.eq_zero i]
            rfl
          refine ⟨z 0, ?_, ?_⟩
          · change (fun _ : Fin 1 => z 0) ∈ B
            rwa [hu]
          · change Fin.snoc (fun _ : Fin 1 => z 0)
              (f (fun _ : Fin 1 => z 0)) = z
            rw [hu, ← hval]
            exact Fin.snoc_init_self z
        · rintro ⟨t, ht, rfl⟩
          constructor
          · simpa only [mem_ofPred_eq, Fin.init_snoc] using ht
          · simp only [Fin.init_snoc, Fin.snoc_last]
      · right; left
        refine ⟨Fin.snoc a (f a), ?_⟩
        ext z
        change (Fin.init z ∈ {a} ∧ z (Fin.last 1) = f (Fin.init z)) ↔
          z = Fin.snoc a (f a)
        simp only [mem_singleton_iff]
        constructor
        · rintro ⟨hz, hval⟩
          calc
            z = Fin.snoc (Fin.init z) (z (Fin.last 1)) := (Fin.snoc_init_self z).symm
            _ = Fin.snoc a (f a) := by rw [hval, hz]
        · rintro rfl
          simp only [Fin.init_snoc, Fin.snoc_last, and_self]
  | band hB f g _hf _hg haf hag hlt =>
      rcases hB.isOpen_or_singleton with hBo | ⟨a, rfl⟩
      · left
        have hlo := ContinuousOn.isOpen_last_sub_preimage haf.continuousOn hBo
          (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))
        have hhi := ContinuousOn.isOpen_last_sub_preimage hag.continuousOn hBo
          (isOpen_Iio : IsOpen (Iio (0 : ℝ)))
        convert hlo.inter hhi using 1
        ext z
        simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_Iio, sub_pos, sub_neg]
        tauto
      · right; right
        have hId : GloballySubanalytic {x : Space 1 | x 0 ∈ Ioo (f a) (g a)} := by
          convert (hIoi (f a)).inter (hIio (g a)) using 1
          ext x
          rfl
        refine ⟨Ioo (f a) (g a), (fun t : ℝ => (Fin.snoc a t : Space 2)),
          isRegularAnalyticArc_vertical isOpen_Ioo isPreconnected_Ioo
            (nonempty_Ioo.mpr (hlt a (mem_singleton a))) hId a, ?_⟩
        rw [← hvertical a (Ioo (f a) (g a))]
        ext z
        simp only [mem_ofPred_eq, mem_singleton_iff, mem_Ioo]
        constructor <;> rintro ⟨hz, ht⟩ <;> refine ⟨hz, ?_⟩ <;> simpa only [hz] using ht
  | upperRegion hB f _hf ha =>
      rcases hB.isOpen_or_singleton with hBo | ⟨a, rfl⟩
      · left
        simpa only [mem_Ioi, sub_pos] using
          ContinuousOn.isOpen_last_sub_preimage ha.continuousOn hBo
            (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))
      · right; right
        refine ⟨Ioi (f a), (fun t : ℝ => (Fin.snoc a t : Space 2)),
          isRegularAnalyticArc_vertical isOpen_Ioi isPreconnected_Ioi nonempty_Ioi
            (hIoi (f a)) a, ?_⟩
        rw [← hvertical a (Ioi (f a))]
        ext z
        simp only [mem_ofPred_eq, mem_singleton_iff, mem_Ioi]
        constructor <;> rintro ⟨hz, ht⟩ <;> refine ⟨hz, ?_⟩ <;> simpa only [hz] using ht
  | lowerRegion hB f _hf ha =>
      rcases hB.isOpen_or_singleton with hBo | ⟨a, rfl⟩
      · left
        simpa only [mem_Iio, sub_neg] using
          ContinuousOn.isOpen_last_sub_preimage ha.continuousOn hBo
            (isOpen_Iio : IsOpen (Iio (0 : ℝ)))
      · right; right
        refine ⟨Iio (f a), (fun t : ℝ => (Fin.snoc a t : Space 2)),
          isRegularAnalyticArc_vertical isOpen_Iio isPreconnected_Iio nonempty_Iio
            (hIio (f a)) a, ?_⟩
        rw [← hvertical a (Iio (f a))]
        ext z
        simp only [mem_ofPred_eq, mem_singleton_iff, mem_Iio]
        constructor <;> rintro ⟨hz, ht⟩ <;> refine ⟨hz, ?_⟩ <;> simpa only [hz] using ht
  | cylinder hB =>
      rcases hB.isOpen_or_singleton with hBo | ⟨a, rfl⟩
      · left
        exact hBo.preimage
          (continuous_id : Continuous (fun z : Space 2 => z)).finInit
      · right; right
        have hId : GloballySubanalytic {x : Space 1 | x 0 ∈ (univ : Set ℝ)} :=
          GloballySubanalytic.univ
        refine ⟨univ, (fun t : ℝ => (Fin.snoc a t : Space 2)),
          isRegularAnalyticArc_vertical isOpen_univ isPreconnected_univ univ_nonempty
            hId a, ?_⟩
        simpa only [mem_univ, and_true, mem_singleton_iff] using hvertical a univ

end Hilbert16.Preparation
