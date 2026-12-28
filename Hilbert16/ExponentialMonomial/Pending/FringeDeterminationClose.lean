import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.FringeDeterminationBudget
import Hilbert16.ExponentialMonomial.Pending.RateGapBudgetSmall
import Hilbert16.ExponentialMonomial.ScaleModulus
import Hilbert16.ExponentialMonomial.ScaleModulusNumerical
/-! # Uniform comparison of adjacent determinations on an owning fringe -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.CleanRoom

/- Source: 04-calculus.tex:299–304,317–329.
Use rateGapBudget_uniform_small with C=B.constant, a=B.fringePrecision and
c=A.commonBound. Add all logarithm lower bounds T to scaleModulusThreshold A.
On the owning fringe the side buffer gives S >= exp(f)/(c*f^5), using
sidePower<=4 and positivity of the retained later phases. The next room is
available by fringe_overlap. scaleModulus_norm_le there and the threshold's
reference ordering bound its later scale norms by exp(f+1). Apply the actual
determination budget bound and the scalar smallness lemma on the final segment.
-/
/-- On an owning fringe the real part of the band's own scale dominates the
reference exponential divided by the bound for the geometry constant and the
fifth power of the reference logarithm.
Source: 04-calculus.tex:299–304,317–329. -/
private theorem fringe_scale_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) {c : ℝ} (hc : G.constant ≤ c) :
    Real.exp (P.referenceLog j z.re) / (c * P.referenceLog j z.re ^ 5) ≤
      ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (G.scale_re_positive (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hscale : P.scale j z.re = Real.exp f := rfl
  rw [hscale] at hbuf
  have hmain : Real.exp f / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  exact (div_le_div_of_nonneg_left (Real.exp_pos f).le (mul_pos hc0 hrpow_pos)
    (mul_le_mul hc hrpow hrpow_pos.le hcpos.le)).trans hmain

/-- On a common threshold the two actual determinations differ by at most
one at every retained later scale.
Source: 04-calculus.tex:299–304,317–329. -/
theorem fringe_determination_scales_close_numerical {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) :
    ∃ H : RateThreshold m,
      CommonFar A H ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).fringe →
        B.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        ∀ l : Fin m, j < l →
          ‖((A.test i).geometry.determination sign j).scale l z -
              ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z‖ ≤ 1 := by
  classical
  obtain ⟨T, -, hsmall⟩ :=
    rateGapBudget_uniform_small F B.constant B.fringePrecision A.commonBound
      B.constant_positive.le B.fringePrecision_positive A.commonBound_positive
  refine ⟨⟨(scaleModulusThreshold A).comparisons ++
    (List.finRange m).map (fun j => (RateExpression.logarithm j, T))⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact scaleModulusThreshold_commonFar A e he
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
      exact Or.inl ⟨j, rfl⟩
  · intro i sign j hj z hz hreadyB hreadyH l hjl
    have hreadyS : (scaleModulusThreshold A).Ready (A.test i).path z.re :=
      fun e he => hreadyH e (List.mem_append_left _ he)
    have hT : T ≤ (A.test i).path.referenceLog j z.re :=
      hreadyH (RateExpression.logarithm j, T)
        (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
    have hnextdom : z ∈ ((A.test i).geometry.room sign ⟨j.val + 1, hj⟩).domain :=
      (A.test i).geometry.fringe_overlap sign j hj hz
    have hjnext : j ≤ (⟨j.val + 1, hj⟩ : Fin m) := by
      rw [Fin.le_def]
      show j.val ≤ j.val + 1
      omega
    have hnextle : (⟨j.val + 1, hj⟩ : Fin m) ≤ l := by
      rw [Fin.le_def]
      show j.val + 1 ≤ l.val
      omega
    have hnorm : ∀ q : Fin m, (⟨j.val + 1, hj⟩ : Fin m) ≤ q →
        ‖((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale q z‖ ≤
          Real.exp ((A.test i).path.referenceLog j z.re + 1) := by
      intro q hq
      have h1 := scaleModulus_norm_le A i hq hnextdom
        ((A.test i).cut_le_re_of_mem_room hnextdom) hreadyS
      have h2 := scaleModulusThreshold_gap A i hreadyS hjnext
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    have hS := fringe_scale_lower (A.test i).geometry hz (A.geometry_bound i)
    have hmain := hsmall ((A.test i).path.referenceLog j z.re) hT
      (((A.test i).geometry.determination sign j).scale j z).re hS
      (⟨j.val + 1, hj⟩ : Fin m)
      (fun q => ‖((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale q z‖)
      (fun q hq => ⟨norm_nonneg _, hnorm q hq⟩) l hnextle
    exact (fringe_determination_scale_gap_budget_le B i sign j hj hz hreadyB l).trans hmain

/-- The selected numerical comparisons come from the family expressions. -/
theorem fringe_determination_scales_close {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).fringe →
        B.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        ∀ l : Fin m, j < l →
          ‖((A.test i).geometry.determination sign j).scale l z -
              ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z‖ ≤ 1 := by
  obtain ⟨H, numerical, estimate⟩ := fringe_determination_scales_close_numerical B
  exact ⟨H, numerical.expressions, estimate⟩

#print axioms fringe_determination_scales_close_numerical

end Hilbert16.ExponentialMonomial
