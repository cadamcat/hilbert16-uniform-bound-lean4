import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.BandComparison
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget1
/-!
# NextScale

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem exists_ordered_next_scale_bound {m k : ℕ} (F : FlagSignature m k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : FreePath F) (G : AngularGeometry P) (sign : Bool)
      (j : Fin m) (h : j.val + 1 < m) (z : ℂ) (B : ℝ),
      z ∈ (G.room sign j).collar →
      Antitone (fun t : Fin m => P.referenceLog t z.re) →
      G.error.value z.re ≤ 1 →
      0 ≤ B →
      (∀ l : Fin m, ⟨j.val + 1, h⟩ ≤ l →
        ‖(G.determination sign j).background z l -
          (G.determination sign ⟨j.val + 1, h⟩).background z l‖ ≤ B) →
      ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re ≤
        G.error.value z.re * P.joinCost j z.re +
          Real.exp (D * P.referenceLog ⟨j.val + 1, h⟩ z.re) * B := by
  obtain ⟨D, hD, hmul⟩ := exists_band_difference_multiplier F
  refine ⟨D, hD, ?_⟩
  intro P G sign j h z B hz horder herr hB hback
  let i : Fin m := ⟨j.val + 1, h⟩
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hnext : z ∈ (G.room sign i).domain :=
    G.fringe_overlap sign j h (BandRoom.collar_subset_fringe _ hz)
  have hji : j < i := by
    rw [Fin.lt_def]
    exact Nat.lt_succ_self j.val
  have hspan : i.val ≤ i.val + 1 := Nat.le_succ _
  obtain ⟨_, hscale⟩ := hmul P G sign sign j i i i i z B
    hdom hnext hji.le le_rfl hspan le_rfl horder herr hB hback
  have hdiff : ‖(G.determination sign i).scale i z -
      (G.determination sign j).scale i z‖ ≤
      Real.exp (D * P.referenceLog i z.re) * B := by
    simpa [norm_sub_rev] using hscale le_rfl
  have hparent := G.later_join_cost sign j i z hji hz
  have hsplit : ((G.determination sign i).scale i z).re ≤
      |((G.determination sign j).scale i z).re| +
        ‖(G.determination sign i).scale i z -
          (G.determination sign j).scale i z‖ := by
    calc
      ((G.determination sign i).scale i z).re
          = (((G.determination sign j).scale i z) +
              ((G.determination sign i).scale i z -
                (G.determination sign j).scale i z)).re := by
            congr 1
            exact (add_sub_cancel _ _).symm
      _ = ((G.determination sign j).scale i z).re +
            ((G.determination sign i).scale i z -
              (G.determination sign j).scale i z).re := by
          rw [Complex.add_re]
      _ ≤ |((G.determination sign j).scale i z).re| +
            |((G.determination sign i).scale i z -
              (G.determination sign j).scale i z).re| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ |((G.determination sign j).scale i z).re| +
            ‖(G.determination sign i).scale i z -
              (G.determination sign j).scale i z‖ :=
          add_le_add le_rfl (Complex.abs_re_le_norm _)
  calc ((G.determination sign i).scale i z).re
      ≤ |((G.determination sign j).scale i z).re| +
          ‖(G.determination sign i).scale i z -
            (G.determination sign j).scale i z‖ := hsplit
    _ ≤ G.error.value z.re * P.joinCost j z.re +
          ‖(G.determination sign i).scale i z -
            (G.determination sign j).scale i z‖ :=
        add_le_add hparent le_rfl
    _ ≤ G.error.value z.re * P.joinCost j z.re +
          Real.exp (D * P.referenceLog i z.re) * B :=
        add_le_add le_rfl hdiff

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
