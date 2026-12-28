import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.KeptRoomPoints
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedKeep
import Hilbert16.CleanRoom.Calculus.PositiveQuarterCollars
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # The rooms of the narrowings in the two cases of a point

A point `z` of band `j` of a member is read on the terminal isolations of finitely many leaves, all with next tests on
the path of one test `T` through the point. The narrowing of an isolation at a band `p` keeps, at the bands before `p`,
the good contour, the collar and the side of its next test, and its logarithms everywhere.
Case A: `z` lies above the good contour plus collar of band `j - 1` of the next test. Then `z` lies in the narrowing's
room of band `j` below its good contour when the narrowing is at least twice as vertical as the member at band `j`
(`source_room_of_above`), and clear of the next test's collar of band `j - 1`: no ratio of angles at band `j - 1`.
Case B: `z` lies at or below the good contour plus collar of band `j - 1` of the next test of some isolation of the
first set. Then for an isolation of the second set, whose angle at band `j - 1` is at most a quarter of that of the
first one, `z` lies strictly below its good contour minus collar of band `j - 1` (`collar_lt_collar_of_quarter`, read on
`T`'s phase), so in the narrowing's room of band `j - 1` when it lies above the good contour plus collar of band `j - 2`,
and clear of that collar (`source_room_of_quarter`).
Source: `03-separation.tex:106–112,244–251,1065–1147`; `02-flags.tex:581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
  Hilbert16.CleanRoom.KeptRoomPoints

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Case A: a point of band `j > 0` of a member at or below its good contour, in the room of a test `T` with the member's
band logarithm there, above the good contour plus collar of band `j - 1` of the next test of a terminal isolation whose
room of band `j` lies in `T`'s with `T`'s band logarithm, lies in the narrowing's room of band `j`, strictly below its
good contour, and clear of the next test's collar of band `j - 1`, when the narrowing is at least twice as vertical as
the member at band `j`. -/
theorem source_room_of_above {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'}
    {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m}
    {e : EarlierTerminalZero G a} (I : TerminalIsolation G a last e) {P P' : FreePath F} (O : AngularGeometry P)
    (T : AngularGeometry P') {sign : Bool} {j : Fin m} (hj : j ≤ p) (hj0 : 0 < j.val) {z : ℂ}
    (hzO : z ∈ (O.room sign j).domain) (belowO : signedHeight sign z ≤ (O.room sign j).good z.re)
    (h0 : 0 ≤ signedHeight sign z) (hzT : z ∈ (T.room sign j).domain)
    (sameZ : (O.determination sign j).logarithm j z = (T.determination sign j).logarithm j z)
    (roomX : ∀ h : ℝ, atHeight sign z.re h ∈ (I.next.test.geometry.room sign j).domain →
      atHeight sign z.re h ∈ (T.room sign j).domain)
    (logsX : ∀ v, v ∈ (I.next.test.geometry.room sign j).domain → v ∈ (T.room sign j).domain →
      (I.next.test.geometry.determination sign j).logarithm j v = (T.determination sign j).logarithm j v)
    (rate : I.next.test.path.rate j z.re = P.rate j z.re)
    (startX : I.next.test.geometry.commonStart < z.re) (startN : I.narrowing.geometry.commonStart < z.re)
    (angleN : 2 * I.narrowing.geometry.epsilon j ≤ O.epsilon j)
    (errO : O.error.value z.re < 1) (errT : T.error.value z.re < 1)
    (above : (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).good z.re +
      (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re < signedHeight sign z) :
    z ∈ (I.narrowing.geometry.room sign j).domain ∧
      signedHeight sign z < (I.narrowing.geometry.room sign j).good z.re ∧
      z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar := by
  set X := I.next.test.geometry with hX
  set N := I.narrowing.geometry with hN
  have hz : atHeight sign z.re (signedHeight sign z) = z := FlagContours.atHeight_signedHeight sign z
  set l : Fin m := ⟨j.val - 1, by omega⟩ with hl
  have hlow : l < p := Fin.lt_def.mpr (by have := Fin.le_def.mp hj; simp [hl]; omega)
  have hstNl : (N.room sign l).start < z.re := by rw [N.common_start]; exact startN
  have hstXl : (X.room sign l).start < z.re := by rw [X.common_start]; exact startX
  have hstNj : (N.room sign j).start < z.re := by rw [N.common_start]; exact startN
  have lowN : (N.room sign l).good z.re + (N.room sign l).collarWidth z.re < signedHeight sign z := by
    rw [hN, I.narrowing.inner_joins sign l z.re hlow hstNl hstXl,
      (I.narrowing.inner_rooms sign l z.re hlow hstNl hstXl).1]
    exact above
  have gN := ec_good_height_mem_band (N.room sign j) hstNj
  have gX : atHeight sign z.re ((N.room sign j).good z.re) ∈ (X.room sign j).domain := I.narrowing.domains sign j gN
  have goodT : atHeight sign z.re ((N.room sign j).good z.re) ∈ (T.room sign j).domain := roomX _ gX
  have sameG : (N.determination sign j).logarithm j (atHeight sign z.re ((N.room sign j).good z.re)) =
      (T.determination sign j).logarithm j (atHeight sign z.re ((N.room sign j).good z.re)) := by
    rw [hN, I.narrowing.logarithms sign j]
    exact logsX _ gX goodT
  have hstOj : (O.room sign j).start < z.re := hzO.1
  have hΛ : 0 < P.rate j z.re := O.rates_positive sign j z.re hstOj
  have angle : N.epsilon j / I.next.test.path.rate j z.re < O.epsilon j / P.rate j z.re := by
    rw [rate]
    exact div_lt_div_of_pos_right (by linarith [N.epsilon_positive j]) hΛ
  have up := lt_good_of_wider O T N sign j (u := z.re) (h := signedHeight sign z) (by rw [hz]; exact hzO) belowO h0
    (by rw [hz]; exact hzT) (by rw [hz]; exact sameZ) hstNj goodT sameG angle errO errT
  have room := mem_room_of_between N sign j hj0 startN lowN up
  rw [hz] at room
  exact ⟨room, up, not_mem_collar_of_above above⟩

/-- Case B: a point at or below the good contour plus collar of band `l` of the next test `X` of one isolation, below
the last band of a second isolation whose next test `X'` has at most a quarter of `X`'s angle at band `l`, both with
`T`'s band logarithm in their rooms of band `l` (inside `T`'s), with `T`'s rate and error at most `1 / 10`, lies strictly
below the good contour minus collar of band `l` of the second narrowing; in its room of band `l` when it lies above the
good contour plus collar of band `l - 1` of `X'` (or `l = 0` and the point is at a nonnegative height), and clear of
that collar. -/
theorem source_room_of_quarter {C₁ C₂ : PacketCore Tag F n b} {D₁ : PacketData C₁} {D₂ : PacketData C₂}
    {V₁ : PacketPathSupply C₁ D₁} {V₂ : PacketPathSupply C₂ D₂} {p₁ p₂ : Fin m} {ell₁ ell₂ : Space m}
    {G₁ : SelectedCoupledPrefix V₁ p₁ ell₁} {G₂ : SelectedCoupledPrefix V₂ p₂ ell₂} {a₁ a₂ : ℝ}
    {last₁ : p₁.val + 1 = m} {last₂ : p₂.val + 1 = m} {e₁ : EarlierTerminalZero G₁ a₁} {e₂ : EarlierTerminalZero G₂ a₂}
    (I : TerminalIsolation G₁ a₁ last₁ e₁) (I' : TerminalIsolation G₂ a₂ last₂ e₂) {P' : FreePath F}
    (T : AngularGeometry P') {sign : Bool} {l : Fin m} (hl : l < p₂) {z : ℂ}
    (belowX : signedHeight sign z ≤ (I.next.test.geometry.room sign l).good z.re +
      (I.next.test.geometry.room sign l).collarWidth z.re)
    (hstT : (T.room sign l).start < z.re)
    (startX : I.next.test.geometry.commonStart < z.re) (startX' : I'.next.test.geometry.commonStart < z.re)
    (startN' : I'.narrowing.geometry.commonStart < z.re)
    (roomX : ∀ h : ℝ, atHeight sign z.re h ∈ (I.next.test.geometry.room sign l).domain →
      atHeight sign z.re h ∈ (T.room sign l).domain)
    (roomX' : ∀ h : ℝ, atHeight sign z.re h ∈ (I'.next.test.geometry.room sign l).domain →
      atHeight sign z.re h ∈ (T.room sign l).domain)
    (logsX : ∀ v, v ∈ (I.next.test.geometry.room sign l).domain → v ∈ (T.room sign l).domain →
      (I.next.test.geometry.determination sign l).logarithm l v = (T.determination sign l).logarithm l v)
    (logsX' : ∀ v, v ∈ (I'.next.test.geometry.room sign l).domain → v ∈ (T.room sign l).domain →
      (I'.next.test.geometry.determination sign l).logarithm l v = (T.determination sign l).logarithm l v)
    (rateX : I.next.test.path.rate l z.re = P'.rate l z.re) (rateX' : I'.next.test.path.rate l z.re = P'.rate l z.re)
    (errT : T.error.value z.re ≤ 1 / 10)
    (angle : 4 * I'.next.test.geometry.epsilon l ≤ I.next.test.geometry.epsilon l)
    (lower : ∀ hl0 : 0 < l.val, (I'.next.test.geometry.room sign ⟨l.val - 1, by omega⟩).good z.re +
      (I'.next.test.geometry.room sign ⟨l.val - 1, by omega⟩).collarWidth z.re < signedHeight sign z)
    (h0 : l.val = 0 → 0 ≤ signedHeight sign z) :
    z ∈ (I'.narrowing.geometry.room sign l).domain ∧
      signedHeight sign z < (I'.narrowing.geometry.room sign l).good z.re -
        (I'.narrowing.geometry.room sign l).collarWidth z.re ∧
      ∀ hl0 : 0 < l.val, z ∉ (I'.next.test.geometry.room sign ⟨l.val - 1, by omega⟩).collar := by
  set X := I.next.test.geometry with hX
  set X' := I'.next.test.geometry with hX'
  set N' := I'.narrowing.geometry with hN'
  have hz : atHeight sign z.re (signedHeight sign z) = z := FlagContours.atHeight_signedHeight sign z
  have hstX : (X.room sign l).start < z.re := by rw [X.common_start]; exact startX
  have hstX' : (X'.room sign l).start < z.re := by rw [X'.common_start]; exact startX'
  have hstN' : (N'.room sign l).start < z.re := by rw [N'.common_start]; exact startN'
  have gX := ec_good_height_mem_band (X.room sign l) hstX
  have gX' := ec_good_height_mem_band (X'.room sign l) hstX'
  have quarter := collar_lt_collar_of_quarter T X X' sign l hstT hstX hstX' (roomX _ gX) (roomX' _ gX')
    (logsX _ gX (roomX _ gX)) (logsX' _ gX' (roomX' _ gX')) rateX rateX' errT angle
  have belowN' : signedHeight sign z < (N'.room sign l).good z.re - (N'.room sign l).collarWidth z.re := by
    rw [hN', I'.narrowing.inner_joins sign l z.re hl hstN' hstX',
      (I'.narrowing.inner_rooms sign l z.re hl hstN' hstX').1]
    linarith
  have cwN' := (N'.room sign l).collar_positive z.re hstN'
  have up : signedHeight sign z < (N'.room sign l).good z.re := by linarith
  refine ⟨?_, belowN', fun hl0 => not_mem_collar_of_above (lower hl0)⟩
  rcases Nat.eq_zero_or_pos l.val with hl0 | hl0
  · have room := mem_room_zero N' sign l hstN' ((lower_zero_neg N' sign l hl0 hstN').trans_le (h0 hl0)) up
    rw [hz] at room
    exact room
  · set l' : Fin m := ⟨l.val - 1, by omega⟩ with hl'
    have hlow : l' < p₂ := Fin.lt_def.mpr (by have := Fin.lt_def.mp hl; simp [hl']; omega)
    have hstN'l : (N'.room sign l').start < z.re := by rw [N'.common_start]; exact startN'
    have hstX'l : (X'.room sign l').start < z.re := by rw [X'.common_start]; exact startX'
    have lowN' : (N'.room sign l').good z.re + (N'.room sign l').collarWidth z.re < signedHeight sign z := by
      rw [hN', I'.narrowing.inner_joins sign l' z.re hlow hstN'l hstX'l,
        (I'.narrowing.inner_rooms sign l' z.re hlow hstN'l hstX'l).1]
      exact lower hl0
    have room := mem_room_of_between N' sign l hl0 startN' lowN' up
    rw [hz] at room
    exact room

#print axioms source_room_of_above
#print axioms source_room_of_quarter

end Hilbert16.CleanRoom
