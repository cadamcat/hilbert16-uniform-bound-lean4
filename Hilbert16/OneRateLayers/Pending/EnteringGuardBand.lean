import Hilbert16.Blueprint.FlagGeometry
/-! # Bands whose entering part meets a room of another band -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- Opposite lateral signs are negatives of one another. -/
private theorem lateralSign_neg {sign sign₀ : Bool} (h : sign ≠ sign₀) :
    lateralSign sign = -lateralSign sign₀ := by
  cases sign <;> cases sign₀ <;> simp_all [lateralSign]

/-- The entering boundary of a band is positive past the common start: the good
contour dominates the collar there. -/
private theorem band_lower_pos {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : 0 < j.val) {u : ℝ}
    (hu : G.commonStart < u) : 0 < (G.room sign j).lower u := by
  have hbnd := G.entering_boundary sign j hj u hu
  have hstart : (G.room sign ⟨j.val - 1, by omega⟩).start < u := by
    rw [G.common_start]; exact hu
  have hcs := (G.room sign ⟨j.val - 1, by omega⟩).collar_small u hstart
  rw [hbnd]
  linarith [hcs.1, hcs.2]

/-- One band's side lies below the next band's entering boundary, so the
quantity `good - collarWidth` grows from each band to the next. -/
private theorem band_collar_step {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {u : ℝ} (hu : G.commonStart < u)
    (i : Fin m) (h : i.val + 1 < m) :
    (G.room sign i).good u - (G.room sign i).collarWidth u ≤
      (G.room sign ⟨i.val + 1, h⟩).good u -
        (G.room sign ⟨i.val + 1, h⟩).collarWidth u := by
  have hstart : (G.room sign i).start < u := by rw [G.common_start]; exact hu
  have hord := (G.room sign i).ordered u hstart
  have hcol := (G.room sign i).collar_positive u hstart
  have hsw := (G.room sign i).side_positive u hstart
  have hnest := G.contours_nested sign i h u hu
  linarith [hord.2.1, hord.2.2, hcol, hsw, hnest]

/-- `good - collarWidth` is monotone in the band index. -/
private theorem band_collar_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {u : ℝ} (hu : G.commonStart < u)
    {i j : Fin m} (hij : i.val ≤ j.val) :
    (G.room sign i).good u - (G.room sign i).collarWidth u ≤
      (G.room sign j).good u - (G.room sign j).collarWidth u := by
  have main : ∀ n, i.val ≤ n → ∀ (j' : Fin m), j'.val = n →
      (G.room sign i).good u - (G.room sign i).collarWidth u ≤
        (G.room sign j').good u - (G.room sign j').collarWidth u := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro j' hj'
      rw [Fin.ext hj']
    | succ n hn ih =>
      intro j' hj'
      have hj'lt : j'.val < m := j'.isLt
      have hnlt : n < m := by omega
      have hnext : (⟨n, hnlt⟩ : Fin m).val + 1 < m := by show n + 1 < m; omega
      have hstep := band_collar_step (sign := sign) G hu (⟨n, hnlt⟩ : Fin m) hnext
      have hjeq : (⟨(⟨n, hnlt⟩ : Fin m).val + 1, hnext⟩ : Fin m) = j' :=
        Fin.ext (by show n + 1 = j'.val; omega)
      rw [hjeq] at hstep
      exact le_trans (ih ⟨n, hnlt⟩ rfl) hstep
  exact main j.val hij j rfl

/-- At a point of a band-`j₀` room (`0 < j₀`), every band `j` whose room (of either side) has the point
at or below its side and outside its fringe is the first band or a band from `j₀` on.
Source: `03-separation.tex:114–153`; `02-flags.tex:581–634`. -/
theorem enteringGuard_band {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign₀ : Bool} {j₀ : Fin m} (hj₀ : 0 < j₀.val) {z : ℂ}
    (hz : z ∈ (G.room sign₀ j₀).domain) {sign : Bool} {j : Fin m}
    (hb : z ∈ (G.room sign j).belowSide) (hf : z ∉ (G.room sign j).fringe) :
    j.val = 0 ∨ j₀ ≤ j := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hjne, hjle⟩ := hcon
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero hjne
  have hjj₀ : j.val < j₀.val := by
    have h : ¬ j₀.val ≤ j.val := by
      simpa only [Fin.le_iff_val_le_val] using hjle
    omega
  have hu₀ : G.commonStart < z.re := by
    have h := hz.1
    rwa [G.common_start sign₀ j₀] at h
  have hu : G.commonStart < z.re := by
    have h := hb.1.1
    rwa [G.common_start sign j] at h
  have hbelow : signedHeight sign z ≤
      (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := by
    by_contra hlt
    exact hf ⟨hb.1, not_le.mp hlt, hb.2⟩
  have hlower : (G.room sign j).lower z.re < signedHeight sign z := hb.1.2.1
  by_cases hsig : sign = sign₀
  · rw [hsig] at hbelow hlower
    have hbnd := G.entering_boundary sign₀ j₀ hj₀ z.re hu₀
    have hle := band_collar_le G (sign := sign₀) hu₀ (i := j)
      (j := ⟨j₀.val - 1, by omega⟩) (by show j.val ≤ j₀.val - 1; omega)
    have hlow := hz.2.1
    linarith [hbelow, hle, hbnd, hlow]
  · have hposj : 0 < (G.room sign j).lower z.re := band_lower_pos G hjpos hu
    have hpos : 0 < signedHeight sign z := lt_trans hposj hlower
    have hposj₀ : 0 < (G.room sign₀ j₀).lower z.re := band_lower_pos G hj₀ hu₀
    have hpos₀ : 0 < signedHeight sign₀ z := lt_trans hposj₀ hz.2.1
    have hrel := lateralSign_neg hsig
    have hanti : signedHeight sign z = -signedHeight sign₀ z := by
      rw [signedHeight, signedHeight, hrel]
      ring
    linarith [hpos, hpos₀, hanti]

end Hilbert16.OneRateLayers
