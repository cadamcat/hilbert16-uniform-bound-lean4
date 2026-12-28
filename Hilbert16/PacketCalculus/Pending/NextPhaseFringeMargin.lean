import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.Pending.FringeDeterminationClose
import Hilbert16.PacketCalculus.Pending.EnteringExceptionalFringe
/-! # Fixed-margin next-band growth on the preceding owning fringe -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.CleanRoom Hilbert16.ExponentialMonomial

/- Source: 04-calculus.tex:299–304; 03-separation.tex:142–155.
Use fringe_determination_scales_close and enteringExceptional_on_fringe_small
with eta/(2*(K+1)). Concatenate their thresholds and provenance.
The next own phase is at most the current determination's next phase plus one.
The side buffer and side_weight_guard absorb K times that phase with eta/2
of the parent phase; exceptional smallness pays the other half. The supplied
pointwise growth estimate uses the actual label-growth coefficient K, which
is independent of B.constant and is what fixes the side weight.
-/
/-- Any quantity with next-band growth coefficient K has the fixed margin
of parent-band growth once the side weight pays K.
Source: 04-calculus.tex:299–304; 03-separation.tex:142–155. -/
theorem next_phase_growth_at_margin_numerical {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (K : ℝ) (hK : 0 ≤ K)
    (eta : ℝ) (heta : 0 < eta)
    (hside : 2 * (K + 1) / eta ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m,
      CommonFar A H ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).fringe →
        B.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        ∀ v : ℂ,
          logPlusNorm v ≤
            K * (((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale
              ⟨j.val + 1, hj⟩ z).re +
            K * (A.test i).path.enteringExceptional ⟨j.val + 1, hj⟩ →
          logPlusNorm v ≤
            eta * (((A.test i).geometry.determination sign j).scale j z).re + K := by
  obtain ⟨Hc, Hc_comparisons, Hc_close⟩ := fringe_determination_scales_close_numerical B
  have heps : 0 < eta / (2 * (K + 1)) := by positivity
  obtain ⟨He, He_comparisons, He_small⟩ :=
    enteringExceptional_on_fringe_small_numerical A (eta / (2 * (K + 1))) heps
  refine ⟨⟨Hc.comparisons ++ He.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Hc_comparisons e he
    · exact He_comparisons e he
  · intro i sign j hj z hz hreadyB hreadyH v hgrowth
    let T := A.test i
    let l : Fin m := ⟨j.val + 1, hj⟩
    let d := T.geometry.determination sign j
    let dNext := T.geometry.determination sign l
    let own := (d.scale j z).re
    let following := (d.scale l z).re
    let actual := (dNext.scale l z).re
    let entering := T.path.enteringExceptional l
    have hreadyC : Hc.Ready T.path z.re := by
      intro e he
      exact hreadyH e (List.mem_append_left _ he)
    have hreadyE : He.Ready T.path z.re := by
      intro e he
      exact hreadyH e (List.mem_append_right _ he)
    have hjl : j < l := by
      dsimp [l]
      exact Fin.lt_def.mpr (Nat.lt_succ_self j.val)
    have hclose := Hc_close i sign j hj z hz hreadyB hreadyC l hjl
    have hgapAbs : |following - actual| ≤ 1 := by
      have h := (Complex.abs_re_le_norm (d.scale l z - dNext.scale l z)).trans hclose
      simpa [following, actual, d, dNext, T, Complex.sub_re] using h
    have hgap : actual ≤ following + 1 := by
      dsimp [following, actual]
      have hlow := (abs_le.mp hgapAbs).1
      linarith
    have hentry := He_small i sign j hj z hz hreadyE
    have hown : 0 ≤ own := by
      dsimp [own, d, T]
      have hbuf := (A.test i).geometry.retained_buffer sign j j z le_rfl hz.1
      have href := (A.test i).geometry.reference_positive sign j j z.re hz.1.1
      have hbase : 0 < 1 + (A.test i).path.referenceLog j z.re := by linarith
      have hden : 0 < (1 + (A.test i).path.referenceLog j z.re) ^
          (A.test i).geometry.bufferPower := pow_pos hbase _
      rw [FreePath.scale] at hbuf
      exact (le_of_lt (lt_of_lt_of_le
        (div_pos (Real.exp_pos _) hden) hbuf))
    let S : ℝ := ∑ q ∈ Finset.univ.filter (j < ·), (d.scale q z).re
    have hscale_pos : ∀ q : Fin m, j ≤ q → 0 < (d.scale q z).re := by
      intro q hjq
      have hbuf := T.geometry.retained_buffer sign j q z hjq hz.1
      have href := T.geometry.reference_positive sign j q z.re hz.1.1
      have hbase : 0 < 1 + T.path.referenceLog q z.re := by linarith
      have hden : 0 < (1 + T.path.referenceLog q z.re) ^ T.geometry.bufferPower :=
        pow_pos hbase _
      rw [FreePath.scale] at hbuf
      exact lt_of_lt_of_le (div_pos (Real.exp_pos _) hden) hbuf
    have hS_nonneg : 0 ≤ S := by
      dsimp [S]
      refine Finset.sum_nonneg fun q hq => ?_
      exact (hscale_pos q (le_of_lt (Finset.mem_filter.mp hq).2)).le
    have hfollowing_sum : following ≤ S := by
      dsimp [following, S]
      refine Finset.single_le_sum (f := fun q => (d.scale q z).re) ?_ ?_
      · intro q hq
        exact (hscale_pos q (le_of_lt (Finset.mem_filter.mp hq).2)).le
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩
    have hstart : (T.geometry.room sign j).start < z.re := hz.1.1
    have hside_extra : 0 ≤ T.path.scale j z.re /
        (T.geometry.constant * Real.rpow (T.path.referenceLog j z.re)
          (T.geometry.sidePower + 1)) := by
      rw [FreePath.scale]
      refine div_nonneg (Real.exp_pos _).le ?_
      exact mul_nonneg T.geometry.constant_positive.le
        (Real.rpow_pos_of_pos
          (lt_trans zero_lt_one
            (T.geometry.reference_positive sign j j z.re hstart)) _).le
    have hbuffer : T.geometry.sideWeight * S ≤ own := by
      have hbuf := T.geometry.side_buffer sign j z hz
      dsimp [S, own, d] at hbuf ⊢
      calc
        T.geometry.sideWeight * S ≤ T.geometry.sideWeight * S +
            T.path.scale j z.re /
              (T.geometry.constant * Real.rpow (T.path.referenceLog j z.re)
                (T.geometry.sidePower + 1)) := le_add_of_nonneg_right hside_extra
        _ ≤ own := hbuf
    have hweight : 2 * (K + 1) / eta ≤ T.geometry.sideWeight :=
      hside.trans T.side_weight_guard
    have hweight_mul : 2 * (K + 1) ≤ eta * T.geometry.sideWeight :=
      by simpa [mul_comm] using (div_le_iff₀ heta).mp hweight
    have hcoef : K ≤ eta / 2 * T.geometry.sideWeight := by
      nlinarith [hweight_mul]
    have hfollowing_bound : K * following ≤ eta / 2 * own := by
      calc
        K * following ≤ K * S := mul_le_mul_of_nonneg_left hfollowing_sum hK
        _ ≤ (eta / 2 * T.geometry.sideWeight) * S :=
          mul_le_mul_of_nonneg_right hcoef hS_nonneg
        _ = eta / 2 * (T.geometry.sideWeight * S) := by ring
        _ ≤ eta / 2 * own :=
          mul_le_mul_of_nonneg_left hbuffer (by positivity)
    have hentry_coef : K * (eta / (2 * (K + 1))) ≤ eta / 2 := by
      have hden : 0 < 2 * (K + 1) := by positivity
      have hfrac : K / (2 * (K + 1)) ≤ (1 : ℝ) / 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith [hK]
      calc
        K * (eta / (2 * (K + 1))) = eta * (K / (2 * (K + 1))) := by ring
        _ ≤ eta * ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hfrac heta.le
        _ = eta / 2 := by ring
    have hentry_bound : K * entering ≤ eta / 2 * own := by
      calc
        K * entering ≤ K * (eta / (2 * (K + 1)) * own) :=
          mul_le_mul_of_nonneg_left hentry hK
        _ = (K * (eta / (2 * (K + 1)))) * own := by ring
        _ ≤ eta / 2 * own := mul_le_mul_of_nonneg_right hentry_coef hown
    have hgap_mul : K * actual ≤ K * following + K := by
      calc
        K * actual ≤ K * (following + 1) := mul_le_mul_of_nonneg_left hgap hK
        _ = K * following + K := by ring
    calc
      logPlusNorm v ≤ K * actual + K * entering := hgrowth
      _ ≤ (K * following + K) + K * entering := add_le_add hgap_mul le_rfl
      _ ≤ (eta / 2 * own + K) + eta / 2 * own :=
        by linarith [hfollowing_bound, hentry_bound]
      _ = eta * own + K := by ring

/-- The selected numerical comparisons come from the family expressions. -/
theorem next_phase_growth_at_margin {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (K : ℝ) (hK : 0 ≤ K)
    (eta : ℝ) (heta : 0 < eta)
    (hside : 2 * (K + 1) / eta ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).fringe →
        B.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        ∀ v : ℂ,
          logPlusNorm v ≤
            K * (((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale
              ⟨j.val + 1, hj⟩ z).re +
            K * (A.test i).path.enteringExceptional ⟨j.val + 1, hj⟩ →
          logPlusNorm v ≤
            eta * (((A.test i).geometry.determination sign j).scale j z).re + K := by
  obtain ⟨H, numerical, estimate⟩ := next_phase_growth_at_margin_numerical B K hK eta heta hside
  exact ⟨H, numerical.expressions, estimate⟩

#print axioms next_phase_growth_at_margin_numerical

end Hilbert16.PacketCalculus.SourceAlgebra
