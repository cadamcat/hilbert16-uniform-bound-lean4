import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Growth and safe columns for source jets in the unit ball -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Unit source jets have exactly zero logarithmic growth. -/
theorem logPlusNorm_eq_zero_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : logPlusNorm z = 0 := by
  simp only [logPlusNorm, max_eq_left hz, Real.log_one]

/-- The original retained angular buffer has strictly positive real scale.
Source: 02-flags.tex:581–774; 03-separation.tex:84–89. -/
theorem AngularGeometry.scale_re_positive {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

/-- Uncapped positive source anchors have nonnegative exceptional costs. -/
theorem FreePath.exceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

/-- The first-band entering cost is zero, and later entering costs remain
nonnegative on their actual source paths. -/
theorem FreePath.enteringExceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact P.exceptional_nonnegative _
  · exact le_rfl

/-- Unit raw and background jets on the covered points give request-level growth at every
nonnegative constant. The threshold is the one at which the evaluations cover the demanded
occurrences of the larger request. Source: 03-separation.tex:91–112,149–172;
04-calculus.tex:95–127. -/
theorem PacketLabelGrowth.of_unit_jets {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} (E : ∀ i, PacketEvaluation C (A.test i))
    (L : PacketRequest m n k b) {K : ℝ} (hK : 0 ≤ K) (hL : L.Refines R)
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (cover : ∀ i (z : ℂ), (A.test i).InWindow H z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    (raw : ∀ i sign (j : Fin m) (α : Space j.val), ∀ word ∈ L.derivatives,
      ∀ z ∈ ((A.test i).geometry.room sign j).domain, z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
        ‖((E i).raw sign ⟨j.castSucc, α⟩).jet word z‖ ≤ 1)
    (background : ∀ i sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel L sign j α l → ∀ word ∈ L.derivatives,
      ∀ z ∈ ((A.test i).geometry.room sign j).domain,
        z ∈ (E i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ →
        ‖((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z‖ ≤ 1) :
    PacketLabelGrowth A E L K := by
  have hmain : ∀ {i : ι} {sign : Bool} {α : PacketLabel m} {z : ℂ},
      (A.test i).MainDemandAt L sign α z → (A.test i).MainDemandAt R sign α z := by
    intro i sign α z h
    rcases h with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
    · exact Or.inl ⟨j, p, hα, hL.1 hl, hz⟩
    · exact Or.inr ⟨v, hL.2.2.2.1 v hv, hrest⟩
  have hback : ∀ {i : ι} {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ},
      (A.test i).InWindow H z.re → (A.test i).BackgroundDemandAt L l sign ⟨j.castSucc, α⟩ z →
        z ∈ (E i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
    intro i l sign j α z hwin h
    obtain ⟨v, hv, hsign, hnode, hlabel, hown, hzv⟩ := h
    have hd := (cover i z hwin).2 v (hL.2.2.2.1 v hv) l hnode hown hzv
    rw [hsign, hlabel] at hd
    exact hd
  refine ⟨H, hH, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α word hw z hz
    have hroom := BandRoom.belowSide_subset_domain _ hz.1.1
    have hd := (cover i z hz.1.2).1 sign _ (hmain hz.2)
    rw [logPlusNorm_eq_zero_of_norm_le_one (raw i sign j α word hw z hroom hd)]
    exact add_nonneg (mul_nonneg hK ((A.test i).geometry.scale_re_positive le_rfl hroom).le)
      (mul_nonneg hK ((A.test i).path.enteringExceptional_nonnegative j))
  · intro i sign j α word hw z hz hdem
    have hroom : z ∈ ((A.test i).geometry.room sign j).domain := hz.1.1
    have hd := (cover i z hz.2).1 sign _ (hmain hdem)
    rw [logPlusNorm_eq_zero_of_norm_le_one (raw i sign j α word hw z hroom hd)]
    exact mul_nonneg hK ((A.test i).geometry.scale_re_positive le_rfl hroom).le
  · intro i sign j α l hα word hw z hz hwin hdem
    have hroom := BandRoom.belowSide_subset_domain _ hz
    rw [logPlusNorm_eq_zero_of_norm_le_one
      (background i sign j α l hα word hw z hroom (hback hwin hdem))]
    exact add_nonneg (mul_nonneg hK ((A.test i).geometry.scale_re_positive le_rfl hroom).le)
      (mul_nonneg hK ((A.test i).path.enteringExceptional_nonnegative j))
  · intro i sign j α l hα word hw z hz hwin hdem
    have hroom : z ∈ ((A.test i).geometry.room sign j).domain := hz.1
    rw [logPlusNorm_eq_zero_of_norm_le_one
      (background i sign j α l hα word hw z hroom (hback hwin hdem))]
    exact mul_nonneg hK ((A.test i).geometry.scale_re_positive le_rfl hroom).le

/-- Actual unit raw jets and unit background jets on the covered points make every requested
column safe, including entering collars. Source: 03-separation.tex:149–172. -/
theorem safeColumn_of_unit_jets {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (H : RateThreshold m)
    (K u : ℝ) (hK : 0 ≤ K)
    (cover : ∀ z : ℂ, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z)
    (raw : ∀ sign (j : Fin m) (α : Space j.val), ∀ word ∈ R.derivatives,
      ∀ z ∈ (T.geometry.room sign j).domain, z ∈ E.domain sign ⟨j.castSucc, α⟩ →
        ‖(E.raw sign ⟨j.castSucc, α⟩).jet word z‖ ≤ 1)
    (background : ∀ sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel R sign j α l → ∀ word ∈ R.derivatives,
      ∀ z ∈ (T.geometry.room sign j).domain,
        z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ →
        ‖(E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z‖ ≤ 1) : SafeColumn E H K u where
  growth := by
    intro sign j α word hw z hz _ hwin hdem
    have hroom := BandRoom.belowSide_subset_domain _ hz
    rw [logPlusNorm_eq_zero_of_norm_le_one
      (raw sign j α word hw z hroom ((cover z hwin).1 sign _ hdem))]
    exact mul_nonneg hK (T.geometry.scale_re_positive le_rfl hroom).le
  entering := by
    intro sign j hj α _ word hw z _ hz hwin hdem _
    rw [logPlusNorm_eq_zero_of_norm_le_one
      (raw sign j α word hw z hz ((cover z hwin).1 sign _ hdem))]
    exact mul_nonneg hK (T.geometry.scale_re_positive le_rfl hz).le
  background_growth := by
    intro sign j α l hlabel word hw z hz _ hwin hdem
    have hroom := BandRoom.belowSide_subset_domain _ hz
    obtain ⟨v, hv, hsign, hnode, hl, hown, hzv⟩ := hdem
    have hd := (cover z hwin).2 v hv l hnode hown hzv
    rw [hsign, hl] at hd
    rw [logPlusNorm_eq_zero_of_norm_le_one (background sign j α l hlabel word hw z hroom hd)]
    exact mul_nonneg hK (T.geometry.scale_re_positive le_rfl hroom).le
  background_entering := by
    intro sign j hj α l hlabel _ word hw z _ hz hwin hdem _
    obtain ⟨v, hv, hsign, hnode, hl, hown, hzv⟩ := hdem
    have hd := (cover z hwin).2 v hv l hnode hown hzv
    rw [hsign, hl] at hd
    rw [logPlusNorm_eq_zero_of_norm_le_one (background sign j α l hlabel word hw z hz hd)]
    exact mul_nonneg hK (T.geometry.scale_re_positive le_rfl hz).le

#print axioms logPlusNorm_eq_zero_of_norm_le_one
#print axioms AngularGeometry.scale_re_positive
#print axioms FreePath.exceptional_nonnegative
#print axioms FreePath.enteringExceptional_nonnegative
#print axioms safeColumn_of_unit_jets

end Hilbert16.Blueprint
