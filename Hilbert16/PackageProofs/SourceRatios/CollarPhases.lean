import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.SourceRatios.FringeComparisons
/-!
# Later cosines above the lower collar edge

Source: 03-separation.tex:617–630.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The vertical phase grows at most at its own rate, up to the angular error. -/
theorem signedPhase_sub_le (geometry : AngularGeometry P) {sign : Bool} {j l : Fin m} {u : ℝ}
    (hu : (geometry.room sign j).start < u) (hjl : j ≤ l)
    {a b : ℝ} (ha : a ∈ Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u))
    (hb : b ∈ Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u))
    (hab : a ≤ b) :
    Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u b - Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u a ≤
      P.rate l u * (1 + geometry.error.value u) * (b - a) := by
  have hsub : Icc a b ⊆ Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) :=
    fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : atHeight sign u t ∈ (geometry.room sign j).domain :=
    (Hilbert16.PackageProofs.HolomorphicProxies.atHeight_mem_band_iff _ _ _).mpr ⟨hu, (hsub ht).1, (hsub ht).2⟩
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) := Hilbert16.PackageProofs.HolomorphicProxies.hasDerivAt_signedPhase geometry (l := l) (hmem t ht)
  apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  · intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
    have hspeed := geometry.angular_speed sign j l (atHeight sign u t) hjl
      (hmem t (interior_subset ht))
    rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] at hspeed
    have hstart : (geometry.room sign l).start < u := by
      rwa [geometry.common_start] at hu ⊢
    have := (abs_le.mp hspeed).2
    nlinarith [geometry.rates_positive sign l u hstart]
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩
  · exact hab

/-- From the lower edge of the owning collar upward, a later cosine is at most a
fixed multiple of `(ε_j + Λ_j - Λ_l)/Λ_j`. Source: 03-separation.tex:617–630. -/
theorem later_cos_le_from_lower_collar (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hjl : j < l)
    (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hlow : (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤ v)
    (herror : geometry.error.value u ≤ 1 / 2) :
    Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) ≤
      (2 + 2 * geometry.constant) *
        ((geometry.epsilon j + (P.rate j u - P.rate l u)) / P.rate j u) := by
  have hu : (geometry.room sign j).start < u := by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using hv.1
  have hΛ := geometry.rates_positive sign j u hu
  have hε := geometry.epsilon_positive j
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have hC := geometry.constant_positive
  set Λ := P.rate j u with hΛdef
  set Dg := P.rate j u - P.rate l u with hDg
  have hDg0 : 0 < Dg := by
    have := geometry.real_rate_order sign j j l u hu hjl
    linarith
  set err := geometry.error.value u with herr
  have herr0 : 0 ≤ err := geometry.error.nonnegative u
  set good := (geometry.room sign j).good u with hgooddef
  set collar := (geometry.room sign j).collarWidth u with hcollardef
  have hsmall := (geometry.room sign j).collar_small u hu
  have hcollar0 := (geometry.room sign j).collar_positive u hu
  have hcollarup := geometry.collar_width_upper sign j u hu
  have hordered := (geometry.room sign j).ordered u hu
  have hgoodmem := (Hilbert16.PackageProofs.HolomorphicProxies.atHeight_mem_band_iff _ _ _).mp (Hilbert16.PackageProofs.HolomorphicProxies.good_height_mem_band (geometry.room sign j) hu)
  have hvmem := (Hilbert16.PackageProofs.HolomorphicProxies.atHeight_mem_band_iff _ _ _).mp hv
  -- the good phase
  set φg := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u good with hφg
  have hφgmem : 0 < φg ∧ φg < Real.pi / 2 := geometry.good_phase sign j u hu
  have hcosg : Real.cos φg = geometry.epsilon j / Λ := by
    rw [hφg, cos_signedPhase]; exact geometry.good_equation sign j u hu
  have hy : Real.pi / 2 - φg ≤ Real.pi / 2 * (geometry.epsilon j / Λ) := by
    have hsin : Real.sin (Real.pi / 2 - φg) = geometry.epsilon j / Λ := by
      rw [Real.sin_pi_div_two_sub, hcosg]
    have h := Real.mul_le_sin (by linarith) (by linarith : Real.pi / 2 - φg ≤ Real.pi / 2)
    rw [hsin] at h
    have h2 : 2 / Real.pi * (Real.pi / 2 - φg) * (Real.pi / 2) = Real.pi / 2 - φg := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ Real.pi / 2)
    linarith
  -- the owning phase at the point
  set w := min v good with hw
  have hwmem : w ∈ Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) := by
    constructor
    · rcases le_total v good with h | h
      · rw [hw, min_eq_left h]; exact hvmem.2.1
      · rw [hw, min_eq_right h]; exact hgoodmem.2.1
    · exact (min_le_right _ _).trans_lt hgoodmem.2.2
  have hwv : w ≤ v := min_le_left _ _
  have hwg : w ≤ good := min_le_right _ _
  have hgw : good - w ≤ collar := by
    rcases le_total v good with h | h
    · rw [hw, min_eq_left h]; linarith
    · rw [hw, min_eq_right h]; linarith
  have hmono := (Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_strictMonoOn geometry hu le_rfl (by linarith)).monotoneOn
  have hφw : Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u w ≤ Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u v :=
    hmono hwmem ⟨hvmem.2.1, hvmem.2.2⟩ hwv
  have hmv := signedPhase_sub_le geometry (l := j) hu le_rfl hwmem ⟨hgoodmem.2.1, hgoodmem.2.2⟩ hwg
  have hcollarphase : Λ * (1 + err) * (good - w) ≤ 3 / 2 * geometry.constant *
      (geometry.epsilon j / Λ) := by
    have h1 : Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * collar := by
      have hgw0 : 0 ≤ good - w := by linarith
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + err ≤ 3 / 2) hΛ.le
      calc Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * (good - w) :=
            mul_le_mul_of_nonneg_right this hgw0
        _ ≤ Λ * (3 / 2) * collar := mul_le_mul_of_nonneg_left hgw (by positivity)
    have h2 : Λ * (3 / 2) * collar ≤ Λ * (3 / 2) * (geometry.constant * geometry.epsilon j / Λ ^ 2) :=
      mul_le_mul_of_nonneg_left hcollarup (by positivity)
    have h3 : Λ * (3 / 2) * (geometry.constant * geometry.epsilon j / Λ ^ 2) =
        3 / 2 * geometry.constant * (geometry.epsilon j / Λ) := by field_simp
    linarith
  have hφv_low : Real.pi / 2 - Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u v ≤
      (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / Λ) := by
    linarith
  have hφv_high : Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u v < Real.pi / 2 := by
    rcases le_total good v with h | h
    · exact (Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_mem_first_quadrant_of_ge_good geometry hu ⟨h, hvmem.2.2⟩
        (by linarith)).2
    · exact (hmono ⟨hvmem.2.1, hvmem.2.2⟩ ⟨hgoodmem.2.1, hgoodmem.2.2⟩ h).trans_lt hφgmem.2
  -- the later phase
  have hvpos : 0 ≤ v := by linarith
  have hψ0 := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_nonnegative geometry hv hjl.le hvpos (by linarith)
  have hψle := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_le_owning geometry hv hjl.le hvpos (by linarith)
  obtain ⟨_, hgaphigh⟩ := signedPhase_gap_bounds geometry hv hjl hvpos
  have hwidth := geometry.angular_width sign j (atHeight sign u v) hv
  rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_im] at hwidth
  have hvwidth : v ≤ geometry.constant / Λ := by
    have : |lateralSign sign * v| = v := by
      cases sign <;> simp [lateralSign, abs_of_nonneg hvpos]
    rw [this] at hwidth; exact hwidth
  set ψ := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v with hψ
  have hgapterm : v * Dg * (1 + err) ≤ 3 / 2 * geometry.constant * (Dg / Λ) := by
    have hvD : 0 ≤ v * Dg := mul_nonneg hvpos hDg0.le
    have h1 : v * Dg * (1 + err) ≤ v * Dg * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) hvD
    have h2 := mul_le_mul_of_nonneg_right hvwidth hDg0.le
    have h3 : geometry.constant / Λ * Dg = geometry.constant * (Dg / Λ) := by ring
    linarith
  have hupper : Real.pi / 2 - ψ ≤ (2 + 2 * geometry.constant) *
      ((geometry.epsilon j + Dg) / Λ) := by
    have hsplit : (geometry.epsilon j + Dg) / Λ = geometry.epsilon j / Λ + Dg / Λ := add_div _ _ _
    have hεΛ : 0 ≤ geometry.epsilon j / Λ := by positivity
    have hDΛ : 0 ≤ Dg / Λ := by positivity
    rw [hsplit]
    have h1 : (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / Λ) ≤
        (2 + 2 * geometry.constant) * (geometry.epsilon j / Λ) :=
      mul_le_mul_of_nonneg_right (by linarith) hεΛ
    have h2 : 3 / 2 * geometry.constant * (Dg / Λ) ≤ (2 + 2 * geometry.constant) * (Dg / Λ) :=
      mul_le_mul_of_nonneg_right (by linarith) hDΛ
    linarith
  have hcos : Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) =
      Real.sin (Real.pi / 2 - ψ) := by
    rw [← cos_signedPhase, Real.sin_pi_div_two_sub]
  rw [hcos]
  exact (Real.sin_le (by linarith)).trans hupper

end Hilbert16.PackageProofs.SourceRatios
