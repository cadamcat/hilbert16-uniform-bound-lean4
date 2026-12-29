import Hilbert16.CleanRoom.Calculus.PositiveSidePlacement
/-! # Collars of a second geometry below the sides of a first

Two geometries with one band logarithm at every point of their common rooms and equal rates on one vertical line:
when, at each band up to `j`, the rate times the cosine of the first geometry's phase at its side is at most half the
angle of the second geometry, the good contour plus collar of the second geometry lies below the side of the first at
every band up to `j`. Band by band from the root ray: the lower edge of a band of the second geometry is its good minus
collar of the band before, below the first geometry's side there, below the first geometry's good minus collar of the
band; so the side point of the first geometry is above that lower edge, and either above the room of the second
geometry or inside it, where `above_collar_of_side` applies. A point of a band `j` of the first geometry lies above the
collar of band `j - 2` of the second. Source: `03-separation.tex:44–50,106–112,244–251`; `02-flags.tex:581–634`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k}

/-- The good contour plus collar of a second geometry lies below the side of a first geometry at every band up to `j`,
on one vertical line, for two geometries with one band logarithm in their common rooms and equal rates there, when the
rate times the cosine of the first geometry's phase at its side is at most half the second geometry's angle at each such
band. Source: `03-separation.tex:44–50,106–112`; `02-flags.tex:581–634`. -/
theorem collars_below_sides {P P' : FreePath F} (T : AngularGeometry P) (X : AngularGeometry P') (sign : Bool)
    {u : ℝ} (hstT : T.commonStart < u) (hstX : X.commonStart < u)
    (logs : ∀ (l : Fin m) (v : ℂ), v ∈ (T.room sign l).domain → v ∈ (X.room sign l).domain →
      (T.determination sign l).logarithm l v = (X.determination sign l).logarithm l v)
    (hrate : ∀ l : Fin m, P'.rate l u = P.rate l u) (herrT : T.error.value u < 1)
    (herrX : X.error.value u ≤ 1 / 10) {j : Fin m}
    (hcos : ∀ l : Fin m, l ≤ j → P.rate l u * Real.cos (lateralSign sign *
      ((T.determination sign l).logarithm l (atHeight sign u ((T.room sign l).side u))).im) ≤ X.epsilon l / 2) :
    ∀ l : Fin m, l ≤ j → (X.room sign l).good u + (X.room sign l).collarWidth u < (T.room sign l).side u := by
  suffices key : ∀ N : ℕ, ∀ l : Fin m, l.val = N → l ≤ j →
      (X.room sign l).good u + (X.room sign l).collarWidth u < (T.room sign l).side u from
    fun l hl => key l.val l rfl hl
  intro N
  induction N with
  | zero => ?_
  | succ N ih => ?_
  all_goals intro l hlN hl
  all_goals have hstTl : (T.room sign l).start < u := by rw [T.common_start]; exact hstT
  all_goals have hstXl : (X.room sign l).start < u := by rw [X.common_start]; exact hstX
  all_goals have ordX := (X.room sign l).ordered u hstXl
  all_goals have swX := (X.room sign l).side_positive u hstXl
  all_goals have ordT := (T.room sign l).ordered u hstTl
  all_goals have swT := (T.room sign l).side_positive u hstTl
  all_goals have cwT := (T.room sign l).collar_positive u hstTl
  all_goals have csT := (T.room sign l).collar_small u hstTl
  all_goals by_cases hup : (X.room sign l).upper u ≤ (T.room sign l).side u
  all_goals try linarith [ordX.2.1, ordX.2.2]
  all_goals push_neg at hup
  · -- the root band: its lower edge lies below the real ray
    have hray := X.root_ray l hlN sign u hstXl
    have hlow0 : (X.room sign l).lower u < 0 := by
      have h := hray.2.1
      simpa [signedHeight] using h
    have hlow : (X.room sign l).lower u < (T.room sign l).side u := by linarith [ordT.2.1]
    have hzS : atHeight sign u ((T.room sign l).side u) ∈ (X.room sign l).domain :=
      ⟨by rw [FlagContours.atHeight_re]; exact hstXl,
        by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hlow,
        by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hup⟩
    exact above_collar_of_side T X sign l hstTl hzS
      (logs l _ (ec_side_height_mem_band (T.room sign l) hstTl) hzS) (hrate l) herrT herrX (hcos l hl)
  · -- a later band: its lower edge is the good minus collar of the band before
    have hpos : 0 < l.val := by omega
    have hlm := l.isLt
    obtain ⟨l', hl'v⟩ : ∃ l' : Fin m, l'.val = l.val - 1 := ⟨⟨l.val - 1, by omega⟩, rfl⟩
    have hl'j : l' ≤ j := Fin.le_def.mpr (by have := Fin.le_def.mp hl; omega)
    have hprev := ih l' (by omega) hl'j
    have henter := X.entering_boundary sign l hpos u hstX
    have hidx' : (⟨l.val - 1, by omega⟩ : Fin m) = l' := Fin.ext (by show l.val - 1 = l'.val; omega)
    simp only [hidx'] at henter
    have hnext : l'.val + 1 < m := by omega
    have hnest := T.contours_nested sign l' hnext u hstT
    have hidx : (⟨l'.val + 1, hnext⟩ : Fin m) = l := Fin.ext (by show l'.val + 1 = l.val; omega)
    simp only [hidx] at hnest
    have hstXl' : (X.room sign l').start < u := by rw [X.common_start]; exact hstX
    have hstTl' : (T.room sign l').start < u := by rw [T.common_start]; exact hstT
    have cwX' := (X.room sign l').collar_positive u hstXl'
    have swT' := (T.room sign l').side_positive u hstTl'
    have hlow : (X.room sign l).lower u < (T.room sign l).side u := by
      rw [henter]
      linarith [ordT.2.1]
    have hzS : atHeight sign u ((T.room sign l).side u) ∈ (X.room sign l).domain :=
      ⟨by rw [FlagContours.atHeight_re]; exact hstXl,
        by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hlow,
        by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hup⟩
    exact above_collar_of_side T X sign l hstTl hzS
      (logs l _ (ec_side_height_mem_band (T.room sign l) hstTl) hzS) (hrate l) herrT herrX (hcos l hl)

/-- A point of a band `j` of the first geometry lies above the good contour plus collar of band `j - 2` of a second
geometry whose collars lie below the first geometry's sides up to that band. Source: `03-separation.tex:106–112`. -/
theorem above_collar_two_below {P P' : FreePath F} (T : AngularGeometry P) (X : AngularGeometry P') (sign : Bool)
    {j i : Fin m} (hij : i.val + 2 = j.val) {z : ℂ} (hz : z ∈ (T.room sign j).domain)
    (below : (X.room sign i).good z.re + (X.room sign i).collarWidth z.re < (T.room sign i).side z.re) :
    (X.room sign i).good z.re + (X.room sign i).collarWidth z.re < signedHeight sign z := by
  have hstT : T.commonStart < z.re := by rw [← T.common_start sign j]; exact hz.1
  have hpos : 0 < j.val := by omega
  have hjm := j.isLt
  obtain ⟨j', hj'v⟩ : ∃ j' : Fin m, j'.val = j.val - 1 := ⟨⟨j.val - 1, by omega⟩, rfl⟩
  have henter := T.entering_boundary sign j hpos z.re hstT
  have hidx' : (⟨j.val - 1, by omega⟩ : Fin m) = j' := Fin.ext (by show j.val - 1 = j'.val; omega)
  simp only [hidx'] at henter
  have hnext : i.val + 1 < m := by omega
  have hnest := T.contours_nested sign i hnext z.re hstT
  have hidx : (⟨i.val + 1, hnext⟩ : Fin m) = j' := Fin.ext (by show i.val + 1 = j'.val; omega)
  simp only [hidx] at hnest
  have hsti : (T.room sign i).start < z.re := by rw [T.common_start]; exact hstT
  have swi := (T.room sign i).side_positive z.re hsti
  have hlow := hz.2.1
  rw [henter] at hlow
  linarith

end Hilbert16.CleanRoom
