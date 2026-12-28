import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.TerminalIsolation.BarrierElementary
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.GoodPhase
/-!
# Native band margins for an infinity barrier

The owning good-contour phase and the earlier-band angular gap absorb a
fixed small tilt. All comparisons use the actual determinations.
Source: 02-flags.tex:581–634; 03-separation.tex:462–475.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

open InnerProxies.Construction
variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem signedPhase_increment_le (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u) (hjl : j ≤ l)
    {t₁ t₂ : ℝ} (h₁ : (geometry.room sign j).lower u < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂ : t₂ < (geometry.room sign j).upper u) :
    signedPhase geometry sign j l u t₂ - signedPhase geometry sign j l u t₁ ≤
      (1 + geometry.error.value u) * P.rate l u * (t₂ - t₁) := by
  set D := Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) with hD
  have hderiv (v : ℝ) (hv : v ∈ D) :=
    hasDerivAt_signedPhase geometry (l := l) ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
  have hint : interior D = D := isOpen_Ioo.interior_eq
  apply (convex_Ioo _ _).image_sub_le_mul_sub_of_deriv_le
  · intro v hv
    exact (hderiv v hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [hint] at hv
    exact (hderiv v hv).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [hint] at hv
    rw [(hderiv v hv).deriv]
    have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl
      ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
    rw [atHeight_re] at hspeed
    have hle := (abs_le.mp hspeed).2
    linarith
  · exact ⟨h₁, h₁₂.trans_lt h₂⟩
  · exact ⟨h₁.trans_le h₁₂, h₂⟩
  · exact h₁₂

/-- The phase at a good contour is positive, below `π/2`, and leaves the
margin `ε_j / Λ_j`. -/
theorem signedPhase_good_bounds (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u) :
    0 < signedPhase geometry sign j j u ((geometry.room sign j).good u) ∧
      signedPhase geometry sign j j u ((geometry.room sign j).good u) ≤
        Real.pi / 2 - geometry.epsilon j / P.rate j u := by
  have hphase := geometry.good_phase sign j u hu
  have hcos := geometry.good_equation sign j u hu
  set θ := signedPhase geometry sign j j u ((geometry.room sign j).good u) with hθ
  have hθpos : 0 < θ := hphase.1
  have hθlt : θ < Real.pi / 2 := hphase.2
  have hcosθ : Real.cos θ = geometry.epsilon j / P.rate j u := by
    rw [← hcos, hθ, signedPhase]
    cases sign <;> simp [lateralSign, Real.cos_neg]
  have hsin : Real.sin (Real.pi / 2 - θ) ≤ Real.pi / 2 - θ := Real.sin_le (by linarith)
  rw [Real.sin_pi_div_two_sub, hcosθ] at hsin
  exact ⟨hθpos, by linarith⟩

/-- The good contour of band `j` lies below the height `π / Λ_j`. -/
theorem good_mul_rate_le_pi (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herror : geometry.error.value u ≤ 1 / 2) :
    (geometry.room sign j).good u * P.rate j u ≤ Real.pi := by
  have hmem := good_height_mem_band (geometry.room sign j) hu
  have him := geometry.angular_imaginary sign j j _ le_rfl hmem
  rw [atHeight_re, atHeight_im] at him
  have hgood := ((geometry.room sign j).collar_small u hu).1
  have hrate := geometry.rates_positive sign j u (by rwa [geometry.common_start] at hu ⊢)
  have hphase := (signedPhase_good_bounds geometry hu)
  have hlt := (geometry.good_phase sign j u hu).2
  set g := (geometry.room sign j).good u
  set Λ := P.rate j u
  set I := ((geometry.determination sign j).logarithm j (atHeight sign u g)).im
  have hlow : (1 - geometry.error.value u) * (g * Λ) ≤ lateralSign sign * I := by
    have habs : |lateralSign sign * g| = g := by
      rw [abs_mul, terminalAbs_lateralSign, one_mul, abs_of_pos hgood]
    rw [habs] at him
    obtain ⟨h1, h2⟩ := abs_le.mp him
    cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
      nlinarith
  have hgΛ : 0 < g * Λ := mul_pos hgood hrate
  have : (1 / 2) * (g * Λ) ≤ (1 - geometry.error.value u) * (g * Λ) :=
    mul_le_mul_of_nonneg_right (by linarith) hgΛ.le
  have hI : lateralSign sign * I < Real.pi / 2 := hlt
  linarith

/-- Below the top of its collar the owning phase of band `j` stays below
`π / 2`, if the collar is at most a quarter of the quadratic scale. -/
theorem signedPhase_le_pi_div_two_of_collar (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u v : ℝ} (hu : (geometry.room sign j).start < u)
    (hlow : (geometry.room sign j).lower u < v)
    (htop : v < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (herror : geometry.error.value u ≤ 1 / 2)
    (hcollar : (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2)) :
    signedPhase geometry sign j j u v ≤ Real.pi / 2 := by
  have horder := (geometry.room sign j).ordered u hu
  have hcw := (geometry.room sign j).collar_positive u hu
  have hsw := (geometry.room sign j).side_positive u hu
  have hgoodB := signedPhase_good_bounds geometry hu
  have hrate := geometry.rates_positive sign j u (by rwa [geometry.common_start] at hu ⊢)
  have heps := geometry.epsilon_positive j
  have hupper : v < (geometry.room sign j).upper u := by linarith
  by_cases hv : v ≤ (geometry.room sign j).good u
  · have hmono := (signedPhase_strictMonoOn geometry hu (le_refl j)
      (by linarith)).monotoneOn
    have := hmono ⟨hlow, hupper⟩ ⟨by linarith, by linarith⟩ hv
    have hepsrate : 0 < geometry.epsilon j / P.rate j u := div_pos heps hrate
    linarith [hgoodB.2]
  · push Not at hv
    have hinc := signedPhase_increment_le geometry hu (le_refl j) (t₁ := (geometry.room sign j).good u)
      (t₂ := v) (by linarith) hv.le hupper
    set Λ := P.rate j u
    set cw := (geometry.room sign j).collarWidth u
    have hstep : (1 + geometry.error.value u) * Λ * (v - (geometry.room sign j).good u) ≤
        (3 / 2) * Λ * cw := by
      have h1 : v - (geometry.room sign j).good u ≤ cw := by linarith
      have h2 : (1 + geometry.error.value u) * Λ ≤ (3 / 2) * Λ := by
        have := geometry.error.nonnegative u
        nlinarith
      have h3 : 0 ≤ v - (geometry.room sign j).good u := by linarith
      have h4 : 0 ≤ (1 + geometry.error.value u) * Λ := by
        have := geometry.error.nonnegative u
        positivity
      calc (1 + geometry.error.value u) * Λ * (v - (geometry.room sign j).good u)
          ≤ (1 + geometry.error.value u) * Λ * cw := mul_le_mul_of_nonneg_left h1 h4
        _ ≤ (3 / 2) * Λ * cw := mul_le_mul_of_nonneg_right h2 hcw.le
    have hcwΛ : Λ * cw ≤ geometry.epsilon j / (4 * Λ) := by
      have : Λ * cw ≤ Λ * (geometry.epsilon j / (4 * Λ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcollar hrate.le
      calc Λ * cw ≤ Λ * (geometry.epsilon j / (4 * Λ ^ 2)) := this
        _ = geometry.epsilon j / (4 * Λ) := by field_simp
    have hq : (3 / 2) * (geometry.epsilon j / (4 * Λ)) ≤ geometry.epsilon j / Λ := by
      rw [div_mul_eq_mul_div] at *
      have : geometry.epsilon j / (4 * Λ) = (geometry.epsilon j / Λ) / 4 := by
        field_simp
      rw [this]
      have : 0 < geometry.epsilon j / Λ := div_pos heps hrate
      linarith
    linarith [hgoodB.2]

/-- Two-sided bound of a phase by its height, from the angular comparison. -/
theorem signedPhase_le_height_rate (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) :
    signedPhase geometry sign j l u v ≤ (1 + geometry.error.value u) * v * P.rate l u := by
  have him := geometry.angular_imaginary sign j l (atHeight sign u v) hjl hv
  rw [atHeight_re, atHeight_im] at him
  have habs : |lateralSign sign * v| = v := by
    rw [abs_mul, terminalAbs_lateralSign, one_mul, abs_of_nonneg hvpos]
  rw [habs] at him
  obtain ⟨h1, h2⟩ := abs_le.mp him
  unfold signedPhase
  cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    nlinarith

/-- The angular gap between the owning phase and a later phase. -/
theorem signedPhase_gap_ge (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j < l) (hvpos : 0 ≤ v) :
    (1 - geometry.error.value u) * v * (P.rate j u - P.rate l u) ≤
      signedPhase geometry sign j j u v - signedPhase geometry sign j l u v := by
  have hgap := geometry.angular_gap sign j j l (atHeight sign u v) le_rfl hjl hv
  rw [atHeight_re, atHeight_im] at hgap
  have habs : |lateralSign sign * v| = v := by
    rw [abs_mul, terminalAbs_lateralSign, one_mul, abs_of_nonneg hvpos]
  rw [habs, Complex.sub_im] at hgap
  obtain ⟨h1, h2⟩ := abs_le.mp hgap
  unfold signedPhase
  cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    nlinarith

theorem band_phase_margin (geometry : AngularGeometry P) {sign : Bool} {j q : Fin m}
    (hjq : j ≤ q) {u h : ℝ} (hu : geometry.commonStart < u)
    (hroom : atHeight sign u h ∈ (geometry.room sign j).domain) (hh : 0 ≤ h)
    (htopj : h < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (hgoodq : h ≤ (geometry.room sign q).good u)
    (herr : geometry.error.value u ≤ 1 / 2)
    (hcollar : j < q → (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2))
    (hgap : j < q → 1 ≤ P.referenceLog j u - P.referenceLog q u)
    {Cb B X a₀ : ℝ} (hCb : 1 ≤ Cb) (hC : geometry.constant ≤ Cb) (hhC : h ≤ Cb ^ 2)
    (hΛq : P.rate q u ≤ B) (hX : 0 ≤ X)
    (hE1 : 4 * X * B ≤ geometry.epsilon q) (hE2 : 4 * X * (12 * Cb * B) ≤ Real.pi)
    (hE3 : 4 * X ≤ Real.pi / 4) (ha₀ : 0 < a₀)
    (ha₀1 : a₀ ≤ geometry.epsilon q / (4 * Real.pi))
    (ha₀2 : a₀ ≤ Real.pi / (16 * Cb ^ 2)) (ha₀3 : a₀ ≤ 1 / (8 * Cb)) :
    ∃ μ : ℝ, 0 < μ ∧ signedPhase geometry sign j q u h ≤ Real.pi / 2 - μ ∧
      4 * X ≤ μ ∧ 4 * a₀ * h ≤ μ := by
  have hroomStart (j' : Fin m) : (geometry.room sign j').start < u := by
    rw [geometry.common_start]; exact hu
  have hpi := Real.pi_pos
  have hCbpos : 0 < Cb := by linarith
  have herr0 := geometry.error.nonnegative u
  have hΛqpos : 0 < P.rate q u := geometry.rates_positive sign q u (hroomStart q)
  have hBpos : 0 < B := hΛqpos.trans_le hΛq
  rcases lt_or_eq_of_le hjq with hjlt | hjeq
  · -- an inner band below band q
    have hjj := signedPhase_le_pi_div_two_of_collar geometry (hroomStart j)
      ((atHeight_mem_band_iff _ _ _).mp hroom).2.1 htopj
      herr (hcollar hjlt)
    have hgapφ := signedPhase_gap_ge geometry hroom hjlt hh
    have hup := signedPhase_le_height_rate geometry hroom hjq hh
    have hgapb := (geometry.real_gap_bounds sign j j q u (hroomStart j) hjlt).1
    have hdiff : 1 / Cb ≤ P.rate j u - P.rate q u := by
      have h1 := hgap hjlt
      have hCpos := geometry.constant_positive
      calc 1 / Cb ≤ 1 / geometry.constant := one_div_le_one_div_of_le hCpos hC
        _ ≤ (P.referenceLog j u - P.referenceLog q u) / geometry.constant :=
          div_le_div_of_nonneg_right h1 hCpos.le
        _ ≤ _ := hgapb
    have hdiffpos : 0 < P.rate j u - P.rate q u := lt_of_lt_of_le (by positivity) hdiff
    have hgap2 : h * (P.rate j u - P.rate q u) / 2 ≤
        signedPhase geometry sign j j u h - signedPhase geometry sign j q u h := by
      have h0 : 0 ≤ h * (P.rate j u - P.rate q u) := mul_nonneg hh hdiffpos.le
      have : h * (P.rate j u - P.rate q u) / 2 ≤
          (1 - geometry.error.value u) * h * (P.rate j u - P.rate q u) := by
        have e : (1 - geometry.error.value u) * h * (P.rate j u - P.rate q u) =
            (1 - geometry.error.value u) * (h * (P.rate j u - P.rate q u)) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - geometry.error.value u
          by linarith) h0
        linarith
      linarith
    have hup2 : signedPhase geometry sign j q u h ≤ (3 / 2) * (h * P.rate q u) := by
      have h0 : 0 ≤ h * P.rate q u := mul_nonneg hh hΛqpos.le
      have : (1 + geometry.error.value u) * h * P.rate q u ≤ (3 / 2) * (h * P.rate q u) := by
        have e : (1 + geometry.error.value u) * h * P.rate q u =
            (1 + geometry.error.value u) * (h * P.rate q u) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) h0
      linarith
    by_cases hsmall : (3 / 2) * (h * P.rate q u) ≤ Real.pi / 4
    · refine ⟨Real.pi / 4, by positivity, by linarith, hE3, ?_⟩
      have h1 : 4 * a₀ * h ≤ 4 * (Real.pi / (16 * Cb ^ 2)) * Cb ^ 2 := by
        have h2 : 4 * a₀ ≤ 4 * (Real.pi / (16 * Cb ^ 2)) := by linarith
        exact mul_le_mul h2 hhC hh (by positivity)
      have e : 4 * (Real.pi / (16 * Cb ^ 2)) * Cb ^ 2 = Real.pi / 4 := by
        field_simp; ring
      linarith
    · push Not at hsmall
      have hhΛ : Real.pi / 6 < h * P.rate q u := by linarith
      have hhpos : 0 < h := by
        by_contra hcon
        push Not at hcon
        have : h = 0 := le_antisymm hcon hh
        rw [this, zero_mul] at hhΛ
        linarith
      refine ⟨h * (P.rate j u - P.rate q u) / 2, by positivity, by linarith, ?_, ?_⟩
      · have hμ : h / (2 * Cb) ≤ h * (P.rate j u - P.rate q u) / 2 := by
          have := mul_le_mul_of_nonneg_left hdiff hh
          have e : h / (2 * Cb) = h * (1 / Cb) / 2 := by field_simp
          rw [e]
          linarith
        have hhB : Real.pi / 6 < h * B :=
          hhΛ.trans_le (mul_le_mul_of_nonneg_left hΛq hh)
        have hkey : 4 * X * (12 * Cb * B) ≤ h / (2 * Cb) * (12 * Cb * B) := by
          have e : h / (2 * Cb) * (12 * Cb * B) = 6 * (h * B) := by
            field_simp; ring
          rw [e]
          linarith
        have hpos12 : 0 < 12 * Cb * B := by positivity
        have := le_of_mul_le_mul_right hkey hpos12
        linarith
      · have h8 : 8 * a₀ ≤ P.rate j u - P.rate q u := by
          have : 8 * a₀ ≤ 1 / Cb := by
            have h8' := mul_le_mul_of_nonneg_left ha₀3 (by norm_num : (0 : ℝ) ≤ 8)
            have e : 8 * (1 / (8 * Cb)) = 1 / Cb := by field_simp
            linarith
          linarith
        have h0 := mul_le_mul_of_nonneg_left h8 hh
        have e : h * (8 * a₀) = 2 * (4 * a₀ * h) := by ring
        linarith
  · -- the owning band q
    subst hjeq
    have horder := (geometry.room sign j).ordered u (hroomStart j)
    have hcw := (geometry.room sign j).collar_positive u (hroomStart j)
    have hsw := (geometry.room sign j).side_positive u (hroomStart j)
    have hmono := (signedPhase_strictMonoOn geometry (hroomStart j) (le_refl j)
      (by linarith)).monotoneOn
    have hupper : (geometry.room sign j).good u < (geometry.room sign j).upper u := by
      linarith
    have hroom' := (atHeight_mem_band_iff _ _ _).mp hroom
    have hle := hmono ⟨hroom'.2.1, by linarith⟩ ⟨by linarith, hupper⟩ hgoodq
    have hgb := (signedPhase_good_bounds geometry (hroomStart j)).2
    have hgΛ := good_mul_rate_le_pi geometry (hroomStart j) herr
    have heps := geometry.epsilon_positive j
    refine ⟨geometry.epsilon j / P.rate j u, div_pos heps hΛqpos, by linarith, ?_, ?_⟩
    · have h1 : 4 * X ≤ geometry.epsilon j / B := (le_div_iff₀ hBpos).2 hE1
      exact h1.trans (div_le_div_of_nonneg_left heps.le hΛqpos hΛq)
    · have hhΛ : h * P.rate j u ≤ Real.pi :=
        (mul_le_mul_of_nonneg_right hgoodq hΛqpos.le).trans hgΛ
      have h1 : 4 * a₀ * (h * P.rate j u) ≤
          4 * (geometry.epsilon j / (4 * Real.pi)) * Real.pi :=
        mul_le_mul (by linarith) hhΛ (mul_nonneg hh hΛqpos.le) (by positivity)
      have e : 4 * (geometry.epsilon j / (4 * Real.pi)) * Real.pi = geometry.epsilon j := by
        field_simp
      rw [e] at h1
      rw [le_div_iff₀ hΛqpos]
      linarith

end Hilbert16.PackageProofs.TerminalIsolation
