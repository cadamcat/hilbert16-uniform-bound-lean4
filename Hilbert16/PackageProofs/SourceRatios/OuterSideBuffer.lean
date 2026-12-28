import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterPhase
import Hilbert16.PackageProofs.SourceEnvelope.Top.GoodPhase
import Hilbert16.PackageProofs.SourceRatios.OuterTailLevels
/-!
# Polynomial buffer of the outer side expression

Source: 03-separation.tex:670–715.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The band's outer side expression keeps a polynomial fraction of the outer
scale at a source point: by the inward buffer in the outer band, and by the
later-ratio or tail estimates in an inner band below its join. -/
theorem outer_side_expression_ge_buffer (Q : CoupledQuantitativeControl G) {δ T : ℝ}
    (htail : ∀ i sign (j child l : Fin m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain → j ≤ child → child < l →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (A.test i).geometry.error.value z.re ≤ 1 / 2 →
        T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re)
    (hδ : 0 ≤ δ) (hδsmall : |Q.sideWeight| * (m : ℝ) * δ ≤ 1 / 2)
    {i : ι} {sign : Bool} {j : Fin m} (hjp : j ≤ p) (hj0 : 0 < j.val) {z : ℂ}
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re)
    (herr : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2))
    (hgaps : ∀ l, p < l →
      T ≤ (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog l z.re) :
    (A.test i).path.scale p z.re /
        (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog p z.re) ^ (Q.bufferPower + 5)) ≤
      (((A.test i).geometry.determination sign j).scale p z).re -
        (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
          (((A.test i).geometry.determination sign j).scale l z).re := by
  set geometry := (A.test i).geometry with hgeom
  have hC0 := A.commonBound_positive
  have hstart : (geometry.room sign j).start < z.re := hband.1
  have hf1 := geometry.reference_positive sign j p z.re hstart
  set f := (A.test i).path.referenceLog p z.re with hf
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by positivity
  rcases eq_or_lt_of_le hjp with hjeq | hjlt
  · -- the outer band: the inward buffer
    subst hjeq
    have hbuf := geometry.inward_buffer sign j z hband hside
    have hpow : Real.rpow f (geometry.sidePower + 1) ≤ (1 + f) ^ (Q.bufferPower + 5) := by
      calc Real.rpow f (geometry.sidePower + 1) ≤ Real.rpow f (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [geometry.sidePower_upper])
        _ = f ^ 5 := by norm_num
        _ ≤ (1 + f) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ (1 + f) ^ (Q.bufferPower + 5) := pow_le_pow_right₀ (by linarith) (by omega)
    have hdenle : geometry.constant * Real.rpow f (geometry.sidePower + 1) ≤
        2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by
      have h1 := mul_le_mul (A.geometry_bound i) hpow (Real.rpow_pos_of_pos (by linarith) _).le hC0.le
      have h2 : A.commonBound * (1 + f) ^ (Q.bufferPower + 5) ≤
          2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hfrac : (A.test i).path.scale j z.re / (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) ≤
        (A.test i).path.scale j z.re / (geometry.constant * Real.rpow f (geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos geometry.constant_positive (Real.rpow_pos_of_pos (by linarith) _)) hdenle
    linarith
  · -- an inner band below its join
    have hstop' := hstop hjlt
    have hratio : ∀ l ∈ Finset.univ.filter (p < ·),
        ((geometry.determination sign j).scale l z).re ≤
          δ * ((geometry.determination sign j).scale p z).re := by
      intro l hl
      have hpl := (Finset.mem_filter.mp hl).2
      by_cases hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re
      · have hnonroot_or : 0 ≤ signedHeight sign z :=
          (signedHeight_positive_of_nonroot geometry hj0 hband).le
        exact htail i sign j p l z hband hjp hpl hnonroot_or hgood (herr.trans (min_le_right _ _))
          (hgaps l hpl)
      · have hfringe : z ∈ (geometry.room sign j).fringe := by
          refine ⟨hband, ?_, hside⟩
          have := (geometry.room sign j).collar_positive z.re hstart
          linarith [not_le.mp hgood]
        have := geometry.later_ratio sign j p l z hjlt hpl hfringe
        have hZp := Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band geometry (sign := sign) hjp hband
        exact this.trans (mul_le_mul_of_nonneg_right (herr.trans (min_le_left _ _)) hZp.le)
    have hZp := Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band geometry (sign := sign) hjp hband
    have hsum : ∑ l ∈ Finset.univ.filter (p < ·), ((geometry.determination sign j).scale l z).re ≤
        (m : ℝ) * (δ * ((geometry.determination sign j).scale p z).re) := by
      have := Finset.sum_le_card_nsmul _ _ _ hratio
      rw [nsmul_eq_mul] at this
      have hcard : ((Finset.univ.filter (p < ·)).card : ℝ) ≤ m := by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      exact this.trans (mul_le_mul_of_nonneg_right hcard (mul_nonneg hδ hZp.le))
    have hW : geometry.sideWeight ≤ |Q.sideWeight| := (Q.side_weight_bound i).trans (le_abs_self _)
    have hW0 : 0 ≤ geometry.sideWeight := geometry.sideWeight_positive.le
    have hhalf : geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
        ((geometry.determination sign j).scale l z).re ≤
          ((geometry.determination sign j).scale p z).re / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsum hW0
      have h2 : geometry.sideWeight * ((m : ℝ) * (δ * ((geometry.determination sign j).scale p z).re)) ≤
          |Q.sideWeight| * (m : ℝ) * δ * ((geometry.determination sign j).scale p z).re := by
        have := mul_le_mul_of_nonneg_right hW
          (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hδ hZp.le))
        linarith
      have h3 := mul_le_mul_of_nonneg_right hδsmall hZp.le
      linarith
    have hret := geometry.retained_buffer sign j p z hjp hband
    have hpowB : (1 + f) ^ geometry.bufferPower ≤ (1 + f) ^ (Q.bufferPower + 5) :=
      pow_le_pow_right₀ (by linarith) ((Q.buffer_bound i).trans (by omega))
    have hfrac : (A.test i).path.scale p z.re / (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) ≤
        (A.test i).path.scale p z.re / (1 + f) ^ geometry.bufferPower / 2 := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      have : (1 + f) ^ geometry.bufferPower * 2 ≤ 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by
        have h1 := mul_le_mul_of_nonneg_left hpowB (by norm_num : (0:ℝ) ≤ 2)
        have h2 : 2 * (1 + f) ^ (Q.bufferPower + 5) ≤ 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by
          have := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2 * (A.commonBound + 1) by linarith)
            (by positivity : (0:ℝ) ≤ (1 + f) ^ (Q.bufferPower + 5))
          linarith
        linarith
      exact this
    linarith

end Hilbert16.PackageProofs.SourceRatios
