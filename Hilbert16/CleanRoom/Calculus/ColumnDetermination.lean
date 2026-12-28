import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ColumnPatch
import Hilbert16.CleanRoom.Calculus.PatchedDetermination
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
/-! # A determination on the plane which agrees with a given one near a column

A determination is given on an open set, near a regular one on the plane. Near the inner part of one vertical segment it
is the restriction of a determination on the plane, whose regular trial data are those of the regular one.
Source: `02-flags.tex:352–364,389–407,581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open scoped Topology ContDiff

/-- The data which a determination near one column shares with the regular determination and with the given one.
Source: `02-flags.tex:352–364`. -/
structure ColumnDetermination {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (D₀ S : BandDetermination P) (c : ℝ)
    (sign : Bool) (u₀ a a₂ b₂ b : ℝ) (D : BandDetermination P) : Prop where
  whole : D.domain = univ
  trial : ∀ u M width, TrialBackground P D₀ u M width → TrialBackground P D u (M + c) width
  defect : ∀ i (R : Set ℂ), (∃ e : ℝ, ∀ z ∈ R, ‖fderiv ℝ (fun w => D₀.background w i) z 1 +
      Complex.I * fderiv ℝ (fun w => D₀.background w i) z Complex.I‖ ≤ e * |z.im|) →
    ∃ e : ℝ, ∀ z ∈ R, ‖fderiv ℝ (fun w => D.background w i) z 1 +
      Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤ e * |z.im|
  close : ∀ z, D.background z = D₀.background z ∨ z ∈ S.domain ∧ signedHeight sign z ∈ Icc a b ∧
    ∀ i, ‖D.background z i - D₀.background z i‖ ≤ ‖S.background z i - D₀.background z i‖
  near : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, |z.re - u₀| < r → a₂ < signedHeight sign z → signedHeight sign z < b₂ →
    z ∈ S.domain ∧ D.background =ᶠ[𝓝 z] S.background

/-- The difference of two backgrounds along a vertical line. -/
def backgroundGap {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (S D₀ : BandDetermination P) (u : ℝ) (i : Fin m)
    (w : ℝ) : ℂ :=
  S.background ((u : ℂ) + Complex.I * (w : ℂ)) i - D₀.background ((u : ℂ) + Complex.I * (w : ℂ)) i

private theorem exists_heights : ∃ c : ℝ, 1 ≤ c ∧ ∀ {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D₀ S : BandDetermination P), P.domain = univ → D₀.domain = univ → ContDiff ℝ ∞ D₀.background →
    ∀ {u₀ p p₂ q₂ q : ℝ}, p < p₂ → p₂ < q₂ → q₂ < q → p₂ - p ≤ 1 → q - q₂ ≤ 1 →
    (∀ t ∈ Icc p q, (u₀ : ℂ) + Complex.I * (t : ℂ) ∈ S.domain) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc p p₂, ∀ i, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap S D₀ u i) t‖ ≤ (p₂ - p) ^ 2) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc p₂ q₂, ∀ i, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap S D₀ u i) t‖ ≤ 1) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc q₂ q, ∀ i, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap S D₀ u i) t‖ ≤ (q - q₂) ^ 2) →
    (∀ᶠ u : ℝ in 𝓝 u₀, (0 : ℝ) ∈ Icc p q → S.background u = D₀.background u ∧
      fderiv ℝ S.background u = fderiv ℝ D₀.background u) →
    ∃ D : BandDetermination P, D.domain = univ ∧
      (∀ u M width, TrialBackground P D₀ u M width → TrialBackground P D u (M + c) width) ∧
      (∀ i (R : Set ℂ), (∃ e : ℝ, ∀ z ∈ R, ‖fderiv ℝ (fun w => D₀.background w i) z 1 +
          Complex.I * fderiv ℝ (fun w => D₀.background w i) z Complex.I‖ ≤ e * |z.im|) →
        ∃ e : ℝ, ∀ z ∈ R, ‖fderiv ℝ (fun w => D.background w i) z 1 +
          Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤ e * |z.im|) ∧
      (∀ z, D.background z = D₀.background z ∨ z ∈ S.domain ∧ z.im ∈ Icc p q ∧
        ∀ i, ‖D.background z i - D₀.background z i‖ ≤ ‖S.background z i - D₀.background z i‖) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, |z.re - u₀| < r → p₂ < z.im → z.im < q₂ →
        z ∈ S.domain ∧ D.background =ᶠ[𝓝 z] S.background := by
  obtain ⟨c, c1, patch⟩ := exists_columnPatch
  refine ⟨c, c1, fun {m k F P} D₀ S whole whole₀ smooth {u₀ p p₂ q₂ q} low middle high thin₁ thin₂ rect left inner right flat => ?_⟩
  have line (z : ℂ) : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by apply Complex.ext <;> simp
  have real : ∀ᶠ u : ℝ in 𝓝 u₀, (0 : ℝ) ∈ Icc p q → (u : ℂ) ∈ S.domain := by
    by_cases mem : (0 : ℝ) ∈ Icc p q
    · have h' := rect 0 mem
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at h'
      exact (Complex.continuous_ofReal.continuousAt.eventually (S.domain_open.eventually_mem h')).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u h' => absurd h' mem
  obtain ⟨E, smoothE, compact, jets, zero, close, r, r0, near⟩ := patch (fun z => S.background z - D₀.background z)
    S.domain_open (S.background_smooth.sub smooth.contDiffOn) low middle high thin₁ thin₂ rect left inner right (by
      filter_upwards [flat, real] with u hu inside mem
      obtain ⟨value, slope⟩ := hu mem
      refine ⟨sub_eq_zero.mpr value, ?_⟩
      have dS := ((S.background_smooth.contDiffAt (S.domain_open.mem_nhds (inside mem))).differentiableAt (by simp)).hasFDerivAt
      have d₀ := (smooth.differentiable (by simp) (u : ℂ)).hasFDerivAt
      have h := (dS.sub d₀).fderiv
      rw [slope, sub_self] at h
      exact h)
  let D := BandDetermination.ofBackground P (fun z => D₀.background z + E z) isOpen_univ (smooth.add smoothE).contDiffOn
    (by rw [whole])
  refine ⟨D, rfl, fun u M width old => old.patched smooth smoothE rfl rfl jets zero,
    fun i R old => patched_defect smooth smoothE compact (fun u => (zero u).2) i old, fun z => ?_, r, r0, fun z h₁ h₂ h₃ => ?_⟩
  · rcases close z with vanish | ⟨inside, height, bound⟩
    · left
      change D₀.background z + E z = _
      rw [vanish, add_zero]
    · refine Or.inr ⟨inside, height, fun i => ?_⟩
      change ‖(D₀.background z + E z) i - D₀.background z i‖ ≤ _
      rw [Pi.add_apply, add_sub_cancel_left]
      exact bound i
  · obtain ⟨inside, same⟩ := near z h₁ h₂ h₃
    refine ⟨inside, same.mono fun w hw => ?_⟩
    change D₀.background w + E w = _
    rw [hw]
    exact add_sub_cancel _ _

/-- Near one column a determination close to a regular one is the restriction of a determination with regular trial
data, when the vertical jets of the difference are small against the widths of the two margins.
Source: `02-flags.tex:352–364,389–407,581–634`. -/
theorem exists_columnDetermination : ∃ c : ℝ, 1 ≤ c ∧ ∀ {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D₀ S : BandDetermination P), P.domain = univ → D₀.domain = univ → ContDiff ℝ ∞ D₀.background →
    ∀ (sign : Bool) {u₀ a a₂ b₂ b : ℝ}, a < a₂ → a₂ < b₂ → b₂ < b → a₂ - a ≤ 1 → b - b₂ ≤ 1 →
    (∀ t ∈ Icc a b, atHeight sign u₀ t ∈ S.domain) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc a a₂, ∀ i, ∀ r ≤ 2,
      ‖iteratedDeriv r (backgroundGap S D₀ u i) (lateralSign sign * t)‖ ≤ (a₂ - a) ^ 2) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc a₂ b₂, ∀ i, ∀ r ≤ 2,
      ‖iteratedDeriv r (backgroundGap S D₀ u i) (lateralSign sign * t)‖ ≤ 1) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc b₂ b, ∀ i, ∀ r ≤ 2,
      ‖iteratedDeriv r (backgroundGap S D₀ u i) (lateralSign sign * t)‖ ≤ (b - b₂) ^ 2) →
    (∀ᶠ u : ℝ in 𝓝 u₀, (0 : ℝ) ∈ Icc a b → S.background u = D₀.background u ∧
      fderiv ℝ S.background u = fderiv ℝ D₀.background u) →
    ∃ D : BandDetermination P, ColumnDetermination D₀ S c sign u₀ a a₂ b₂ b D := by
  obtain ⟨c, c1, heights⟩ := exists_heights
  refine ⟨c, c1, fun {m k F P} D₀ S whole whole₀ smooth sign {u₀ a a₂ b₂ b} low middle high thin₁ thin₂ rect left inner right flat => ?_⟩
  cases sign
  · have mirror {x y t : ℝ} (ht : t ∈ Icc (-y) (-x)) : -t ∈ Icc x y := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨D, whole', trial, defect, close, r, r0, near⟩ := heights D₀ S whole whole₀ smooth (u₀ := u₀)
      (p := -b) (p₂ := -b₂) (q₂ := -a₂) (q := -a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun t ht => by
        have h := rect (-t) (mirror ht)
        simpa [atHeight, lateralSign] using h)
      (right.mono fun u h t ht i r hr => by
        have h' := h (-t) (mirror ht) i r hr
        rw [show -b₂ - -b = b - b₂ by ring]
        simpa [lateralSign] using h')
      (inner.mono fun u h t ht i r hr => by
        have h' := h (-t) (mirror ht) i r hr
        simpa [lateralSign] using h')
      (left.mono fun u h t ht i r hr => by
        have h' := h (-t) (mirror ht) i r hr
        rw [show -a - -a₂ = a₂ - a by ring]
        simpa [lateralSign] using h')
      (flat.mono fun u h mem => h (by simpa using mirror mem))
    refine ⟨D, ⟨whole', trial, defect, fun z => ?_, r, r0, fun z h₁ h₂ h₃ => ?_⟩⟩
    · rcases close z with same | ⟨inside, height, bound⟩
      · exact Or.inl same
      · refine Or.inr ⟨inside, ?_, bound⟩
        have h := mirror height
        simpa [signedHeight, lateralSign] using h
    · refine near z h₁ ?_ ?_ <;> simp [signedHeight, lateralSign] at h₂ h₃ <;> linarith
  · obtain ⟨D, whole', trial, defect, close, r, r0, near⟩ := heights D₀ S whole whole₀ smooth low middle high thin₁ thin₂
      (fun t ht => by simpa [atHeight, lateralSign] using rect t ht)
      (left.mono fun u h t ht i r hr => by simpa [lateralSign] using h t ht i r hr)
      (inner.mono fun u h t ht i r hr => by simpa [lateralSign] using h t ht i r hr)
      (right.mono fun u h t ht i r hr => by simpa [lateralSign] using h t ht i r hr) flat
    refine ⟨D, ⟨whole', trial, defect, fun z => ?_, r, r0, fun z h₁ h₂ h₃ => ?_⟩⟩
    · rcases close z with same | ⟨inside, height, bound⟩
      · exact Or.inl same
      · exact Or.inr ⟨inside, by simpa [signedHeight, lateralSign] using height, bound⟩
    · refine near z h₁ ?_ ?_ <;> simp [signedHeight, lateralSign] at h₂ h₃ <;> linarith

#print axioms exists_columnDetermination

end Hilbert16.CleanRoom
