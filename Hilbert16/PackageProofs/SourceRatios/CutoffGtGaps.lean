import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.SourceEnvelope.Top.BelowGoodTail
import Hilbert16.PackageProofs.SourceRatios.CutoffGtCosines
/-!
# Owning cosine margins on inner bands

Source: 03-separation.tex:284–290,640–668.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- On a good collar no wider than a quarter of the quadratic angular scale,
the owning cosine keeps half its good-contour margin above the good contour.
Source: 03-separation.tex:284–290. -/
theorem cosine_ge_half_good_on_collar {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {u v : ℝ}
    (hu : (geometry.room sign j).start < u) (herror : geometry.error.value u ≤ 1 / 2)
    (hcollar : (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * (P.rate j u) ^ 2))
    (hv : v ∈ Ico ((geometry.room sign j).good u)
      ((geometry.room sign j).good u + (geometry.room sign j).collarWidth u)) :
    geometry.epsilon j / (2 * P.rate j u) ≤
      Real.cos (((geometry.determination sign j).logarithm j (atHeight sign u v)).im) := by
  let a := (geometry.room sign j).good u
  let rate := P.rate j u
  let f := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u
  let df := fun t : ℝ => fderiv ℝ
    (fun w => ((geometry.determination sign j).logarithm j w).im)
    (atHeight sign u t) Complex.I
  have hrate : 0 < rate := geometry.rates_positive sign j u hu
  have herrorOne : geometry.error.value u < 1 := lt_of_le_of_lt herror (by norm_num)
  have horder := (geometry.room sign j).ordered u hu
  have hc := (geometry.room sign j).collar_positive u hu
  have hs := (geometry.room sign j).side_positive u hu
  have hmem (t : ℝ) (ht : t ∈ Icc a v) : atHeight sign u t ∈ (geometry.room sign j).domain := by
    apply (Hilbert16.PackageProofs.HolomorphicProxies.atHeight_mem_band_iff _ _ _).mpr
    refine ⟨hu, ?_, ?_⟩
    · have := ht.1
      dsimp only [a] at this
      linarith only [horder.1, hc, this]
    · have := ht.2
      have := hv.2
      linarith only [horder.2.1, horder.2.2, hs, ht.2, hv.2]
  have hd (t : ℝ) (ht : t ∈ Icc a v) : HasDerivAt f (df t) t :=
    Hilbert16.PackageProofs.HolomorphicProxies.hasDerivAt_signedPhase geometry (hmem t ht)
  have hbound (t : ℝ) (ht : t ∈ Icc a v) : ‖df t‖ ≤ 2 * rate := by
    have hsp := geometry.angular_speed sign j j (atHeight sign u t) le_rfl (hmem t ht)
    rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] at hsp
    have hpay := mul_le_mul_of_nonneg_right herrorOne.le hrate.le
    change |df t - P.rate j u| ≤ geometry.error.value u * P.rate j u at hsp
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith only [(abs_le.mp hsp).1, (abs_le.mp hsp).2, hpay, hrate]
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => hbound t (Ico_subset_Icc_self ht)) v (right_mem_Icc.mpr hv.1)
  rw [Real.norm_eq_abs] at hmean
  have hgood := Hilbert16.PackageProofs.HolomorphicProxies.good_height_mem_band (geometry.room sign j) hu
  have hgoodCos := Hilbert16.PackageProofs.HolomorphicProxies.cosine_ge_good_of_below geometry hgood le_rfl
    (by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.signedHeight_atHeight] using ((geometry.room sign j).collar_small u hu).1.le)
    (by simp only [Hilbert16.PackageProofs.HolomorphicProxies.signedHeight_atHeight, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re, le_refl])
    (by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using herrorOne)
  rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] at hgoodCos
  have hgoodSigned : geometry.epsilon j / rate ≤ Real.cos (f a) := by
    cases sign <;> simpa [f, a, rate, Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign] using hgoodCos
  have hlength : v - a ≤ geometry.epsilon j / (4 * rate ^ 2) := by
    have := hv.2
    dsimp only [a, rate] at *
    linarith only [this, hcollar]
  have hpaid : 2 * rate * (v - a) ≤ geometry.epsilon j / (2 * rate) := by
    calc
      _ ≤ 2 * rate * (geometry.epsilon j / (4 * rate ^ 2)) :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = _ := by field_simp; ring
  have hcosDiff := (Real.abs_cos_sub_cos_le (f v) (f a)).trans hmean
  have hresult : geometry.epsilon j / (2 * rate) ≤ Real.cos (f v) := by
    have h := (abs_le.mp hcosDiff).1
    have hhalf : geometry.epsilon j / rate = 2 * (geometry.epsilon j / (2 * rate)) := by ring
    linarith only [h, hpaid, hgoodSigned, hhalf]
  cases sign <;> simpa [f, rate, Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign] using hresult

/-- Past the first band, every good collar is at most a quarter of the
quadratic angular scale throughout its room. Source: 03-separation.tex:284–290. -/
theorem collar_width_le_quarter_scale (Q : CoupledQuantitativeControl G) (hp : 0 < p.val)
    (i : ι) (sign : Bool) (j : Fin m) (u : ℝ)
    (hu : ((A.test i).geometry.room sign j).start < u) :
    ((A.test i).geometry.room sign j).collarWidth u ≤
      Q.epsilon j / (4 * (A.test i).path.rate j u ^ 2) :=
  Q.collar_upper hp i sign j u hu

/-- On the upper part of a selected good collar the owning cosine keeps a
reciprocal-rate margin. Source: 03-separation.tex:284–290, 658–668. -/
theorem owning_cosine_on_upper_collar (Q : CoupledQuantitativeControl G) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      j < p → z ∈ ((A.test i).geometry.room sign j).domain →
      ((A.test i).geometry.room sign j).good z.re ≤ signedHeight sign z →
      signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
        ((A.test i).geometry.room sign j).collarWidth z.re →
      (A.test i).geometry.error.value z.re ≤ 1 / 2 →
      c₀ / (A.test i).path.rate j z.re ≤
        Real.cos ((((A.test i).geometry.determination sign j).logarithm j z).im) := by
  obtain ⟨e, he, heps⟩ := exists_common_epsilon_lower Q
  refine ⟨e / 2, half_pos he, ?_⟩
  intro i sign j z hjp hz hlow htop herr
  have hp : 0 < p.val := Nat.zero_le j.val |>.trans_lt hjp
  have hu := hz.1
  have hcollar := collar_width_le_quarter_scale Q hp i sign j z.re hu
  rw [← Q.epsilon_fixed i j] at hcollar
  have h := cosine_ge_half_good_on_collar (A.test i).geometry hu herr hcollar
    (v := signedHeight sign z) ⟨hlow, htop⟩
  rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_signedHeight] at h
  have hrate := (A.test i).geometry.rates_positive sign j z.re hu
  have hle : e / 2 / (A.test i).path.rate j z.re ≤
      (A.test i).geometry.epsilon j / (2 * (A.test i).path.rate j z.re) := by
    rw [div_div]
    exact div_le_div_of_nonneg_right (heps i j) (by positivity)
  exact hle.trans h

/-- Every point of an inner band below its join keeps a reciprocal-rate owning
cosine margin. -/
theorem exists_inner_owning_cosine (Q : CoupledQuantitativeControl G) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      j < p → z ∈ ((A.test i).geometry.room sign j).domain → 0 ≤ signedHeight sign z →
      signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
        ((A.test i).geometry.room sign j).collarWidth z.re →
      (A.test i).geometry.error.value z.re ≤ 1 / 2 →
      c₀ / (A.test i).path.rate j z.re ≤
        Real.cos ((((A.test i).geometry.determination sign j).logarithm j z).im) := by
  obtain ⟨c₁, hc₁, hupper⟩ := owning_cosine_on_upper_collar Q
  obtain ⟨e, he, heps⟩ := exists_common_epsilon_lower Q
  refine ⟨min c₁ e, lt_min hc₁ he, ?_⟩
  intro i sign j z hjp hz hh htop herr
  have hrate := (A.test i).geometry.rates_positive sign j z.re hz.1
  by_cases hgood : signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re
  · have h := Hilbert16.PackageProofs.HolomorphicProxies.cosine_ge_good_of_below (A.test i).geometry hz le_rfl hh hgood
      (lt_of_le_of_lt herr (by norm_num))
    have hle : min c₁ e / (A.test i).path.rate j z.re ≤
        (A.test i).geometry.epsilon j / (A.test i).path.rate j z.re :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (heps i j)) hrate.le
    exact hle.trans h
  · have h := hupper i sign j z hjp hz (le_of_not_ge hgood) htop herr
    have hle : min c₁ e / (A.test i).path.rate j z.re ≤ c₁ / (A.test i).path.rate j z.re :=
      div_le_div_of_nonneg_right (min_le_left _ _) hrate.le
    exact hle.trans h

end Hilbert16.PackageProofs.SourceRatios
