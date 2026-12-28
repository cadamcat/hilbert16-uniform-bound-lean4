import Hilbert16.Preparation.AnalyticSlices
import Hilbert16.Preparation.CellFibers
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.GraphCellTangentTests
import Hilbert16.Preparation.GraphTangentTests
import Hilbert16.Preparation.OpenRegions
import Hilbert16.Preparation.ScalarCellTopology
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.VerticalTangentSigns
/-!
# Global tangent tests for analytic cylindrical cells

Each analytic cell admits a global definable scalar test controlling
tangent determinant signs on regular arcs in its planar fibers with
empty interior. Graph cells use their graph derivative test. The other
constructors have vertical arcs whenever their planar fiber has empty interior.
-/

namespace Hilbert16.Preparation

open Set

/-- A scalar test controlling tangency along all regular arcs in thin planar fibers. -/
def IsFiberTangentTest {k : ℕ} (C : Set (Space (k + 2)))
    (V : Space (k + 2) → Space 2) (T : Space (k + 2) → ℝ) : Prop :=
  ∀ (p : Space k) (I : Set ℝ) (γ : ℝ → Space 2),
    interior (planeFiber C p) = ∅ → IsRegularAnalyticArc I γ →
    (∀ t ∈ I, γ t ∈ planeFiber C p) →
    HasConstantSign (fun t => T (Fin.append p (γ t))) I →
    HasConstantSign (fun t =>
      V (Fin.append p (γ t)) 0 * deriv γ t 1 -
        V (Fin.append p (γ t)) 1 * deriv γ t 0) I

/-- Appending a plane point preserves its final coordinate. -/
theorem last_append_plane {k : ℕ} (p : Space k) (z : Space 2) :
    Fin.append (m := k) (n := 2) p z (Fin.last (k + 1)) = z 1 := by
  exact Fin.append_right p z (1 : Fin 2)

/-- Every analytic cylindrical cell has a global definable tangent sign test. -/
theorem IsAnalyticCell.exists_fiber_tangent_test
    {k : ℕ} {C : Set (Space (k + 2))} (hC : IsAnalyticCell C)
    (V : Space (k + 2) → Space 2)
    (hV : ∀ i, GloballySubanalyticOn univ (fun z => V z i)) :
    ∃ T : Space (k + 2) → ℝ, GloballySubanalyticOn univ T ∧
      IsFiberTangentTest C V T := by
  have vertical_case {A : Set (Space (k + 2))} {B : Set (Space (k + 1))}
      (hB : IsAnalyticCell B)
      (hbase : ∀ w ∈ A, Fin.init (n := k + 1) (α := fun _ => ℝ) w ∈ B)
      (hopen : ∀ p : Space k, IsOpen {y : Space 1 | Fin.append p y ∈ B} →
        IsOpen (planeFiber A p)) :
      ∃ T : Space (k + 2) → ℝ, GloballySubanalyticOn univ T ∧
        IsFiberTangentTest A V T := by
    refine ⟨(fun w => V w 0), hV 0, ?_⟩
    intro p I γ hint hγ hcontain htest
    have hmem (t : ℝ) (ht : t ∈ I) :
        (fun _ : Fin 1 => γ t 0) ∈ {y : Space 1 | Fin.append p y ∈ B} := by
      have hz := hbase (Fin.append p (γ t)) (hcontain t ht)
      simpa only [mem_ofPred_eq, init_append_plane, Fin.append_right_eq_snoc] using hz
    rcases IsAnalyticCell.fixedParameters (k := k) (n := 1) hB p with hempty | hcell
    · obtain ⟨t, ht⟩ := hγ.2.2.1
      have hbad := hmem t ht
      rw [hempty] at hbad
      exact hbad.elim
    · rcases hcell.isOpen_or_singleton with hBo | ⟨a, ha⟩
      · have hAo := hopen p hBo
        have hAe : planeFiber A p = ∅ := by
          simpa only [hAo.interior_eq] using hint
        obtain ⟨t, ht⟩ := hγ.2.2.1
        have hbad := hcontain t ht
        rw [hAe] at hbad
        exact hbad.elim
      · have hconstant (t : ℝ) (ht : t ∈ I) : γ t 0 = a 0 := by
          have hm := hmem t ht
          rw [ha, mem_singleton_iff] at hm
          exact congrFun hm 0
        exact vertical_arc_tangent_signs_proof I γ hγ (a 0) hconstant
          (fun z => V (Fin.append p z)) htest
  cases hC with
  | graph hB f hf ha =>
      rename_i B
      obtain ⟨T, hT, hcontrol⟩ := hB.exists_graph_tangent_test_on_fibers f hf ha
        definable_directional_derivatives_proof V hV
      refine ⟨T, hT, ?_⟩
      intro p I γ _hint hγ hcontain htest
      apply hcontrol p I γ hγ ?_ htest
      intro t ht
      have hz := hcontain t ht
      change Fin.init (n := k + 1) (α := fun _ => ℝ)
          (Fin.append (m := k) (n := 2) p (γ t)) ∈ B ∧
        Fin.append (m := k) (n := 2) p (γ t) (Fin.last (k + 1)) =
          f (Fin.init (n := k + 1) (α := fun _ => ℝ)
            (Fin.append (m := k) (n := 2) p (γ t))) at hz
      simpa only [init_append_plane, last_append_plane] using hz
  | band hB f g _hf _hg haf hag _hlt =>
      apply vertical_case hB (fun _ hw => hw.1)
      intro p hBo
      have hlo := ContinuousOn.isOpen_last_sub_preimage
        (AnalyticOn.fixedParameters haf p).continuousOn hBo
        (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))
      have hhi := ContinuousOn.isOpen_last_sub_preimage
        (AnalyticOn.fixedParameters hag p).continuousOn hBo
        (isOpen_Iio : IsOpen (Iio (0 : ℝ)))
      convert hlo.inter hhi using 1
      ext z
      simp only [planeFiber, mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_Iio,
        sub_pos, sub_neg, init_append_plane, last_append_plane, Fin.append_right_eq_snoc]
      tauto
  | upperRegion hB f _hf ha =>
      apply vertical_case hB (fun _ hw => hw.1)
      intro p hBo
      have hop := ContinuousOn.isOpen_last_sub_preimage
        (AnalyticOn.fixedParameters ha p).continuousOn hBo
        (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))
      convert hop using 1
      ext z
      simp only [planeFiber, mem_ofPred_eq, mem_Ioi, sub_pos,
        init_append_plane, last_append_plane, Fin.append_right_eq_snoc]
      rfl
  | lowerRegion hB f _hf ha =>
      apply vertical_case hB (fun _ hw => hw.1)
      intro p hBo
      have hop := ContinuousOn.isOpen_last_sub_preimage
        (AnalyticOn.fixedParameters ha p).continuousOn hBo
        (isOpen_Iio : IsOpen (Iio (0 : ℝ)))
      convert hop using 1
      ext z
      simp only [planeFiber, mem_ofPred_eq, mem_Iio, sub_neg,
        init_append_plane, last_append_plane, Fin.append_right_eq_snoc]
      rfl
  | cylinder hB =>
      rename_i B
      apply vertical_case hB (fun _ hw => hw)
      intro p hBo
      have hi : Continuous (Fin.init : Space 2 → Space 1) :=
        (continuous_id : Continuous (fun z : Space 2 => z)).finInit
      convert hBo.preimage hi using 1
      ext z
      change Fin.init (n := k + 1) (α := fun _ => ℝ)
          (Fin.append (m := k) (n := 2) p z) ∈ B ↔
        Fin.append p (Fin.init z) ∈ B
      rw [init_append_plane, Fin.append_right_eq_snoc]
      rfl

end Hilbert16.Preparation
