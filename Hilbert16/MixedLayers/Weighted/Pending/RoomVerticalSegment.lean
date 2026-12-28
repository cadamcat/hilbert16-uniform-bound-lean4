import Hilbert16.Blueprint.FlagGeometry
/-! # Vertical segments of the angular rooms down to the real ray -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint

/-- The vertical segment from a room point down to its real projection stays in the rooms of the same side
whose index is at most the room's: the first band contains the real ray and consecutive rooms overlap.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–147,276–277`. -/
theorem room_vertical_segment {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j' : Fin m, j' ≤ j ∧ ((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I) ∈ (G.room sign j').domain := by
  set u : ℝ := z.re with hu
  set h : ℝ := signedHeight sign z with hh
  have hhval : h = lateralSign sign * z.im := by
    rw [hh]
    rfl
  have hstart : G.commonStart < u := by
    have h1 := hz.1
    rwa [G.common_start sign j] at h1
  have hlow : (G.room sign j).lower u < h := hz.2.1
  have hupp : h < (G.room sign j).upper u := hz.2.2
  -- the target point, its real part and its signed height
  have hw_im : (((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I)).im = t * z.im := by simp
  have hw_re : (((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I)).re = u := by simp [hu]
  have hw_h : signedHeight sign ((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I) = t * h := by
    unfold signedHeight
    rw [hw_im, hhval]
    ring
  have mem_room : ∀ (i : Fin m), (G.room sign i).lower u < t * h →
      t * h < (G.room sign i).upper u →
      ((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I) ∈ (G.room sign i).domain := by
    intro i hxlo hxup
    rw [BandRoom.domain, Set.mem_ofPred_eq, hw_re, hw_h]
    exact ⟨by rw [G.common_start sign i]; exact hstart, hxlo, hxup⟩
  -- the first band contains the real ray
  have hroot : ∀ (i : Fin m), i.val = 0 →
      (G.room sign i).lower u < 0 ∧ 0 < (G.room sign i).upper u := by
    intro i hi
    have hmem := G.root_ray i hi sign u (by rw [G.common_start sign i]; exact hstart)
    rw [BandRoom.domain, Set.mem_ofPred_eq] at hmem
    simp only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] at hmem
    exact ⟨hmem.2.1, hmem.2.2⟩
  -- the entering boundary of a later band lies above zero and below the previous room
  have hstep : ∀ (i p : Fin m), p.val + 1 = i.val →
      0 < (G.room sign i).lower u ∧ (G.room sign i).lower u < (G.room sign p).upper u := by
    intro i p hp
    have hi : 0 < i.val := by omega
    have hprev : (G.room sign p).start < u := by
      rw [G.common_start sign p]
      exact hstart
    have hbd : (G.room sign i).lower u =
        (G.room sign p).good u - (G.room sign p).collarWidth u := by
      have hent := G.entering_boundary sign i hi u hstart
      have hpm : (⟨i.val - 1, by omega⟩ : Fin m) = p := by
        apply Fin.ext
        show i.val - 1 = p.val
        omega
      rwa [hpm] at hent
    have hord := (G.room sign p).ordered u hprev
    have hcol := (G.room sign p).collar_positive u hprev
    have hsw := (G.room sign p).side_positive u hprev
    have hsmall := (G.room sign p).collar_small u hprev
    constructor
    · rw [hbd]
      linarith [hsmall.1, hsmall.2]
    · rw [hbd]
      linarith [hord.1, hord.2.1, hord.2.2, hcol, hsw]
  -- from the band of `i` down to the ray, the open height intervals cover `[0, upper_i)`
  have hcov : ∀ n : ℕ, ∀ i : Fin m, i.val = n → ∀ x : ℝ, 0 ≤ x →
      x < (G.room sign i).upper u →
      ∃ i' : Fin m, i'.val ≤ i.val ∧ (G.room sign i').lower u < x ∧
        x < (G.room sign i').upper u := by
    intro n
    induction n with
    | zero =>
      intro i hi x hx0 hx1
      exact ⟨i, le_rfl, (hroot i hi).1.trans_le hx0, hx1⟩
    | succ n ih =>
      intro i hi x hx0 hx1
      obtain ⟨p, hp⟩ : ∃ p : Fin m, p.val + 1 = i.val := by
        refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        show i.val - 1 + 1 = i.val
        omega
      by_cases hx : x < (G.room sign p).upper u
      · obtain ⟨i', hle, hloi, hupi⟩ := ih p (by omega) x hx0 hx
        exact ⟨i', by omega, hloi, hupi⟩
      · exact ⟨i, le_rfl, by linarith [not_lt.1 hx, (hstep i p hp).2], hx1⟩
  by_cases hh0 : 0 ≤ h
  · -- the point is at or above the ray, so its heights stay in `[0, h]`
    have hx0 : 0 ≤ t * h := mul_nonneg ht.1 hh0
    have hxle : t * h ≤ h := by
      have hmul := mul_le_mul_of_nonneg_right ht.2 hh0
      linarith
    have hx1 : t * h < (G.room sign j).upper u := lt_of_le_of_lt hxle hupp
    obtain ⟨i', hle, hloi, hupi⟩ := hcov j.val j rfl (t * h) hx0 hx1
    exact ⟨i', hle, mem_room i' hloi hupi⟩
  · -- below the ray only the first band occurs
    have hhneg : h < 0 := not_le.1 hh0
    have hj0 : j.val = 0 := by
      by_contra hne
      obtain ⟨p, hp⟩ : ∃ p : Fin m, p.val + 1 = j.val := by
        refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        show j.val - 1 + 1 = j.val
        omega
      have hpos := (hstep j p hp).1
      linarith
    have hupper : 0 < (G.room sign j).upper u := (hroot j hj0).2
    have hle : h ≤ t * h := by
      have hmul := mul_le_mul_of_nonneg_left ht.2 (show (0 : ℝ) ≤ -h by linarith)
      linarith
    have hzero : t * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hhneg.le
    exact ⟨j, le_rfl, mem_room j (by linarith) (by linarith)⟩

end Hilbert16.MixedLayers
