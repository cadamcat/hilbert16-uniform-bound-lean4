import Hilbert16.Blueprint.FlagGeometry
/-! # Uniqueness of the entering collar requiring an auxiliary target -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint

/-- The lower halves of the good collars for different bands on one side are
separated in height. Source: `02-flags.tex:581–619`, `03-separation.tex:115–147`. -/
private theorem lower_half_same_sign
    {m k : ℕ} {F : FlagSignature (m + 1) k} {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) {u v : ℝ} (past : G.commonStart < u) {i j : Fin (m + 1)}
    (first : (G.room sign i).good u - (G.room sign i).collarWidth u ≤ v ∧
      v ≤ (G.room sign i).good u - (G.room sign i).collarWidth u / 2)
    (second : (G.room sign j).good u - (G.room sign j).collarWidth u ≤ v ∧
      v ≤ (G.room sign j).good u - (G.room sign j).collarWidth u / 2) : i = j := by
  let lo (l : Fin (m + 1)) := (G.room sign l).good u - (G.room sign l).collarWidth u
  let hi (l : Fin (m + 1)) := (G.room sign l).good u - (G.room sign l).collarWidth u / 2
  have late (l : Fin (m + 1)) : (G.room sign l).start < u := by rwa [G.common_start]
  have widthPositive (l : Fin (m + 1)) := (G.room sign l).collar_positive u (late l)
  have ordered (l : Fin (m + 1)) : lo l < hi l := by dsimp [lo, hi]; linarith [widthPositive l]
  have adjacent (l : Fin (m + 1)) (next : l.val + 1 < m + 1) : hi l < lo ⟨l.val + 1, next⟩ := by
    have nested := G.contours_nested sign l next u past
    have side := (G.room sign l).ordered u (late l)
    have buffer := (G.room sign l).side_positive u (late l)
    dsimp [hi, lo]
    linarith [widthPositive l, side.2.1]
  have monotone : StrictMono lo := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro l
    have next : l.castSucc.val + 1 < m + 1 := l.succ.isLt
    exact (ordered l.castSucc).trans (adjacent l.castSucc next)
  have separated {s t : Fin (m + 1)} (lt : s < t) : hi s < lo t := by
    have values : s.val < t.val := lt
    have next : s.val + 1 < m + 1 := (Nat.succ_le_of_lt values).trans_lt t.isLt
    have le : (⟨s.val + 1, next⟩ : Fin (m + 1)) ≤ t := Nat.succ_le_of_lt values
    exact (adjacent s next).trans_le (monotone.monotone le)
  rcases lt_trichotomy i j with earlier | equal | later
  · exact ((not_lt_of_ge (second.1.trans first.2)) (separated earlier)).elim
  · exact equal
  · exact ((not_lt_of_ge (first.1.trans second.2)) (separated later)).elim

/-- At a given complex sample at most one good collar can contain the sample
in its lower half, including the choice of side. The two sides have opposite
signed heights and every lower half is strictly above its real ray.
Source: `02-flags.tex:581–619`, `03-separation.tex:115–147`. -/
theorem initialBand_lower_half_unique
    {m k : ℕ} {F : FlagSignature (m + 1) k} {P : FreePath F} (G : AngularGeometry P)
    {z : ℂ} (past : G.commonStart < z.re) {s t : Bool} {i j : Fin (m + 1)}
    (first : (G.room s i).good z.re - (G.room s i).collarWidth z.re ≤ signedHeight s z ∧
      signedHeight s z ≤ (G.room s i).good z.re - (G.room s i).collarWidth z.re / 2)
    (second : (G.room t j).good z.re - (G.room t j).collarWidth z.re ≤ signedHeight t z ∧
      signedHeight t z ≤ (G.room t j).good z.re - (G.room t j).collarWidth z.re / 2) :
    (s, i) = (t, j) := by
  have positive (sign : Bool) (l : Fin (m + 1))
      (lower : (G.room sign l).good z.re - (G.room sign l).collarWidth z.re ≤ signedHeight sign z) :
      0 < signedHeight sign z := by
    have late : (G.room sign l).start < z.re := by rwa [G.common_start]
    obtain ⟨goodPositive, collarSmall⟩ := (G.room sign l).collar_small z.re late
    exact (by linarith : 0 < (G.room sign l).good z.re - (G.room sign l).collarWidth z.re).trans_le lower
  have posFirst := positive s i first.1
  have posSecond := positive t j second.1
  have sameSign : s = t := by
    cases s <;> cases t
    · rfl
    · simp [signedHeight, lateralSign] at posFirst posSecond
      linarith only [posFirst, posSecond]
    · simp [signedHeight, lateralSign] at posFirst posSecond
      linarith only [posFirst, posSecond]
    · rfl
  subst t
  exact congrArg (Prod.mk s) (lower_half_same_sign G s past first second)

#print axioms initialBand_lower_half_unique

end Hilbert16.FramePolynomial.ChartRoomAssembly
