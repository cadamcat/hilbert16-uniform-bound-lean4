import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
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

end Hilbert16.PackageProofs.RetainedContours
