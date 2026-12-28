import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Slice
/-! # The real-to-fringe vertical segment through the incident bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.FlagContours

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every point of the vertical segment from the real ray to an actual
angular point belongs to one of the original incident band rooms.
The positive overlaps of the good contours give the coverage without
altering any of the test's determinations. -/
theorem AngularGeometry.verticalCover (G : AngularGeometry P)
    (sign : Bool) (j : Fin m) (u v : ℝ)
    (inside : (u : ℂ)+Complex.I*v ∈ (G.room sign j).domain) :
    ∀ t ∈ uIcc 0 v, ∃ l : Fin m, (u : ℂ)+Complex.I*t ∈ (G.room sign l).domain := by
  have started : G.commonStart < u := by
    have hu := inside.1
    rw [G.common_start] at hu
    simpa [Complex.add_re,Complex.mul_re] using hu
  have start (l : Fin m) : (G.room sign l).start < u := (G.common_start sign l).symm ▸ started
  have height (t : ℝ) : signedHeight sign ((u : ℂ)+Complex.I*t) = lateralSign sign*t := by
    simp [signedHeight,Complex.add_im,Complex.mul_im]
  have upperPositive (l : Fin m) : 0 < (G.room sign l).upper u := by
    have order := (G.room sign l).ordered u (start l)
    linarith [(G.room sign l).collar_small u (start l),
      (G.room sign l).collar_positive u (start l),(G.room sign l).side_positive u (start l)]
  intro t ht
  have ht' : lateralSign sign*t ∈ uIcc 0 (lateralSign sign*v) := by
    cases sign with
    | true => simpa [lateralSign] using ht
    | false =>
      simp only [lateralSign, Bool.false_eq_true, if_false, neg_mul, one_mul]
      rw [mem_uIcc] at ht ⊢
      rcases ht with h | h
      · right
        exact ⟨neg_le_neg h.2,by linarith [h.1]⟩
      · left
        exact ⟨by linarith [h.2],neg_le_neg h.1⟩
  have before : (G.room sign j).lower u < lateralSign sign*v := by
    simpa only [height,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using inside.2.1
  have beyond : lateralSign sign*v < (G.room sign j).upper u := by
    simpa only [height,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using inside.2.2
  by_cases negative : lateralSign sign*v ≤ 0
  · have limits : lateralSign sign*v ≤ lateralSign sign*t ∧ lateralSign sign*t ≤ 0 := by
      rw [uIcc_of_ge negative] at ht'
      exact ht'
    exact ⟨j,by
      change (G.room sign j).start < ((u : ℂ)+Complex.I*t).re ∧
        (G.room sign j).lower ((u : ℂ)+Complex.I*t).re < signedHeight sign ((u : ℂ)+Complex.I*t) ∧ _
      simp only [height,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      exact ⟨start j,before.trans_le limits.1,limits.2.trans_lt (upperPositive j)⟩⟩
  have limits : 0 ≤ lateralSign sign*t ∧ lateralSign sign*t ≤ lateralSign sign*v := by
    rw [uIcc_of_le (le_of_not_ge negative)] at ht'
    exact ht'
  let a := lateralSign sign*t
  have existsBand : ∃ d : ℕ, ∃ hd : d<m, a < (G.room sign ⟨d,hd⟩).upper u :=
    ⟨j.val,j.isLt,limits.2.trans_lt beyond⟩
  let d := Nat.find existsBand
  obtain ⟨hd,hupper⟩ := Nat.find_spec existsBand
  let l : Fin m := ⟨d,hd⟩
  have hlower : (G.room sign l).lower u < a := by
    by_cases zero : d=0
    · have hreal := G.root_ray l zero sign u (start l)
      exact (by simpa [signedHeight] using hreal.2.1 : (G.room sign l).lower u < 0).trans_le limits.1
    have hdpos : 0<d := Nat.pos_of_ne_zero zero
    let pred : Fin m := ⟨d-1,by omega⟩
    have succLt : pred.val+1<m := by change d-1+1<m; omega
    have eq : (⟨pred.val+1,succLt⟩ : Fin m) = l := Fin.ext (by change d-1+1=d; omega)
    have prevBound : (G.room sign pred).upper u ≤ a := by
      by_contra! h
      have hh := Nat.find_min' existsBand ⟨pred.isLt,h⟩
      change d ≤ d-1 at hh
      omega
    let good := atHeight sign u ((G.room sign pred).good u)
    have ord := (G.room sign pred).ordered u (start pred)
    have collar := (G.room sign pred).collar_positive u (start pred)
    have side := (G.room sign pred).side_positive u (start pred)
    have fringe : good ∈ (G.room sign pred).fringe := by
      change ((G.room sign pred).start < good.re ∧
        (G.room sign pred).lower good.re < signedHeight sign good ∧
        signedHeight sign good < (G.room sign pred).upper good.re) ∧ _
      dsimp only [good]
      simp only [atHeight_re,signedHeight_atHeight]
      exact ⟨⟨start pred,by linarith [ord.1],by linarith [ord.2.1,ord.2.2]⟩,
        by linarith,by linarith [ord.2.1]⟩
    have overlap := G.fringe_overlap sign pred succLt fringe
    rw [eq] at overlap
    have low : (G.room sign l).lower u < (G.room sign pred).good u := by
      simpa only [good,atHeight_re,signedHeight_atHeight] using overlap.2.1
    exact low.trans_le ((by linarith [ord.2.1,ord.2.2] :
      (G.room sign pred).good u ≤ (G.room sign pred).upper u).trans prevBound)
  refine ⟨l,?_⟩
  change (G.room sign l).start < ((u : ℂ)+Complex.I*t).re ∧
    (G.room sign l).lower ((u : ℂ)+Complex.I*t).re < signedHeight sign ((u : ℂ)+Complex.I*t) ∧ _
  simp only [height,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  exact ⟨start l,hlower,hupper⟩

#print axioms AngularGeometry.verticalCover

end Hilbert16.Blueprint
