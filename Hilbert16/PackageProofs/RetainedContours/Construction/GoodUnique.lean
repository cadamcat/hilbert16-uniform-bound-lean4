import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Good contours are determined by their margins

On a band of a finite request the signed phase of the band logarithm increases
strictly across the broad angular range. A good contour of an angular geometry
with the request's determinations lies where this phase is the arc cosine of
`ε_j / Λ_j` in `(0, π/2)`, and far out it lies inside the broad range. Hence two
such geometries with the same margin on a band have the same good contour on
that band sufficiently far out.

Source: `02-flags.tex:581–634`; `03-separation.tex:46–58,106–109`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- The good contour of an angular geometry with the determinations `D`, at a
point where its error is at most one half: positive height below `π/Λ_j`,
signed phase in `(0, π/2)` with cosine `ε_j / Λ_j`. -/
theorem good_contour_facts (G : AngularGeometry P) (hd : ∀ sign j, G.determination sign j = D sign j)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) (he : G.error.value u ≤ 1 / 2) :
    0 < (G.room sign j).good u ∧ (G.room sign j).good u < Real.pi / P.rate j u ∧
      0 < th (D sign j) sign j u ((G.room sign j).good u) ∧
      th (D sign j) sign j u ((G.room sign j).good u) < Real.pi / 2 ∧
      Real.cos (th (D sign j) sign j u ((G.room sign j).good u)) = G.epsilon j / P.rate j u := by
  set t := (G.room sign j).good u with ht_def
  have hst : (G.room sign j).start < u := by rw [G.common_start]; exact hu
  have ht : 0 < t := ((G.room sign j).collar_small u hst).1
  have hord := (G.room sign j).ordered u hst
  have hcw := (G.room sign j).collar_positive u hst
  have hsw := (G.room sign j).side_positive u hst
  have hz : atHeight sign u t ∈ (G.room sign j).domain := by
    refine ⟨?_, ?_, ?_⟩
    · rw [atHeight_re]; exact hst
    · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.1]
    · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.2.1, hord.2.2]
  have hΛ := G.rates_positive sign j u hst
  have hphase := G.good_phase sign j u hst
  have heq := G.good_equation sign j u hst
  have him := G.angular_imaginary sign j j (atHeight sign u t) le_rfl hz
  rw [hd] at hphase heq him
  rw [atHeight_re, atHeight_im, abs_mul, abs_lateralSign, one_mul, abs_of_pos ht] at him
  set x := ((D sign j).logarithm j (atHeight sign u t)).im with hx
  have hth : th (D sign j) sign j u t = lateralSign sign * x := rfl
  have hsq := lateralSign_sq sign
  have hdiff : th (D sign j) sign j u t - t * P.rate j u =
      lateralSign sign * (x - lateralSign sign * t * P.rate j u) := by
    rw [hth]; linear_combination (t * P.rate j u) * hsq
  have habs : |th (D sign j) sign j u t - t * P.rate j u| ≤
      G.error.value u * t * P.rate j u := by
    rw [hdiff, abs_mul, abs_lateralSign, one_mul]; exact him
  have hlow : t * P.rate j u / 2 ≤ th (D sign j) sign j u t := by
    have h1 := (abs_le.1 habs).1
    have h2 : G.error.value u * t * P.rate j u ≤ 1 / 2 * t * P.rate j u := by
      have := mul_pos ht hΛ
      nlinarith
    linarith
  have hcos : Real.cos (th (D sign j) sign j u t) = Real.cos x := by
    rw [hth]; cases sign <;> simp [lateralSign, Real.cos_neg]
  refine ⟨ht, ?_, hphase.1, hphase.2, by rw [hcos]; exact heq⟩
  rw [lt_div_iff₀ hΛ]
  linarith [hphase.2]

/-- Two angular geometries with the determinations of a finite request and the
same margin on a band have the same good contour on that band sufficiently far
out. Source: `02-flags.tex:581–634`; `03-separation.tex:106–109`. -/
theorem good_eventually_eq (H : PathEstimates P D N width start) (hwidth : 4 ≤ width)
    (G₁ G₂ : AngularGeometry P) (h₁ : ∀ sign j, G₁.determination sign j = D sign j)
    (h₂ : ∀ sign j, G₂.determination sign j = D sign j) (sign : Bool) (j : Fin m)
    (hε : G₁.epsilon j = G₂.epsilon j) :
    ∀ᶠ u in atTop, (G₁.room sign j).good u = (G₂.room sign j).good u := by
  have e₁ : ∀ᶠ u in atTop, G₁.error.value u < 1 / 2 :=
    (tendsto_order.1 G₁.error.tends_zero).2 _ (by norm_num)
  have e₂ : ∀ᶠ u in atTop, G₂.error.value u < 1 / 2 :=
    (tendsto_order.1 G₂.error.tends_zero).2 _ (by norm_num)
  have eH : ∀ᶠ u in atTop, H.error.value u < 1 :=
    (tendsto_order.1 H.error.tends_zero).2 _ (by norm_num)
  filter_upwards [e₁, e₂, eH, eventually_gt_atTop start, eventually_gt_atTop G₁.commonStart,
    eventually_gt_atTop G₂.commonStart] with u he₁ he₂ heH hs hs₁ hs₂
  obtain ⟨a₁, b₁, c₁, d₁, f₁⟩ := good_contour_facts G₁ h₁ sign j hs₁ he₁.le
  obtain ⟨a₂, b₂, c₂, d₂, f₂⟩ := good_contour_facts G₂ h₂ sign j hs₂ he₂.le
  have hΛ : 0 < P.rate j u := (H.positive j u hs).2
  have hw : Real.pi / P.rate j u < width / P.rate j u :=
    div_lt_div_of_pos_right (by linarith [Real.pi_lt_four]) hΛ
  have hpos : 0 < width / P.rate j u := div_pos (by linarith) hΛ
  have hmono := th_strictMonoOn H sign (le_refl j) hs heH
  have mem₁ : (G₁.room sign j).good u ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
    ⟨by linarith, by linarith⟩
  have mem₂ : (G₂.room sign j).good u ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
    ⟨by linarith, by linarith⟩
  have hth : th (D sign j) sign j u ((G₁.room sign j).good u) =
      th (D sign j) sign j u ((G₂.room sign j).good u) :=
    Real.injOn_cos ⟨c₁.le, by linarith [Real.pi_pos]⟩ ⟨c₂.le, by linarith [Real.pi_pos]⟩
      (by rw [f₁, f₂, hε])
  exact hmono.injOn mem₁ mem₂ hth

end Hilbert16.PackageProofs.RetainedContours
