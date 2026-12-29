import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.ChildIsolation.IsolationFormula
/-
Finite child isolation: a dependent next band on the parent collar.

A background gap between the parent determination and the next determination
spreads through the triangular logarithms by a fixed polynomial. The resulting
logarithm gap perturbs the contour hierarchy by twice that gap times the
path scale. A requested raw jet of that next band, read on the parent collar,
then has logarithmic norm at most an arbitrary multiple of the parent join
cost plus the fixed entering constant. On a thin collar a nonpositive parent
gap multiplies that jet by a decaying factor and keeps the same constant.
One later term of the selected transition has that decay, and a finite sum
of those later terms keeps one precision and one far threshold.
A transition tail of budget above the selected exponent joins that sum.
On the parent collar the empty isolation jet is that decay plus the
earlier children. An earlier upgrade on that collar absorbs the positive
gap by one quarter of its precision. The upgrade and the current
evaluation have one empty jet wherever both domains contain the point.
A level-p uniform transition supplies that isolation tail once its
readiness follows from the coupled control. A requested child label
supplies the isolation-formula evaluation on the parent collar.
Source: 03-separation.tex:132–147,149–154,1080–1104.
-/
noncomputable section

namespace Hilbert16.ChildIsolation

open Hilbert16.Blueprint
open Hilbert16.Separation
open scoped BigOperators

/-- On an ordered reference ray, with vanishing error at most one, a
background gap adds one exponential multiple of that gap to the parent
contour bound for the next band's own real part. -/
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

end Hilbert16.ChildIsolation
