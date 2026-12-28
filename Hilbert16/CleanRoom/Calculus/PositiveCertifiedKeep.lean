import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedThroughTheta
import Hilbert16.CleanRoom.Calculus.KeptCertifiedPoints
import Hilbert16.CleanRoom.Calculus.KeptRoomPoints
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # The inside points of a terminal isolation along a certified test

A certified test at a point of a member keeps the point for every later geometry along it (`kept_of_certified`). A
terminal isolation whose next test and narrowing keep the certified test (their rooms of bands `j - 1` and `j` inside
the test's, the point past their common starts, their angles at band `j` at most half a lower bound of the member's,
and the next test with the test's angle at band `j - 1`) has the point in the narrowing's room of band `j`, the narrowing at least twice as
vertical as the member at the band, and the point clear of the selected collar of band `j - 1`.
Source: `03-separation.tex:106–112,244–251,1065–1147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
  Hilbert16.CleanRoom.KeptRoomPoints

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The clauses of a certified test `T` at a point `z` of band `j` of a member `O`, apart from the lifts: the input
and the rates of the member, the point in the test's room of the band, a geometry error at most `1 / 10`, the angle
`θ` of the band before it there, and the side point clause of `CertifiedPointClausesTheta`. -/
def CertifiedPointShape {R R₀ : PacketRequest m n k b} (O : PacketTest F n b R) (T : PacketTest F n b R₀)
    (sign : Bool) (j : Fin m) (θ : Fin m → ℝ) (z : ℂ) : Prop :=
  T.input z = O.input z ∧ (∀ l : Fin m, T.path.rate l z.re = O.path.rate l z.re) ∧
    z ∈ (T.geometry.room sign j).domain ∧ T.geometry.error.value z.re ≤ 1 / 10 ∧
    ∀ hj : 0 < j.val, T.geometry.epsilon ⟨j.val - 1, by omega⟩ = θ ⟨j.val - 1, by omega⟩ ∧
      ((O.geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z →
        (T.geometry.room sign ⟨j.val - 1, by omega⟩).lower z.re <
            (O.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re ∧
          T.input (sidePointBefore O sign j hj z) = O.input (sidePointBefore O sign j hj z))

/-- The clauses of a certified test without its lifts. -/
theorem CertifiedPointClausesTheta.shape {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R}
    {lift : Bool → Fin m → Tag} {T : PacketTest F n b R₀} {ET : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {θ : Fin m → ℝ} {z : ℂ} (h : CertifiedPointClausesTheta O lift T ET sign j θ z) :
    CertifiedPointShape O T sign j θ z :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The kept point of a certified test from its clauses without the lifts, `j > 0` (`kept_of_certified`). -/
theorem kept_of_shape {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R} {T : PacketTest F n b R₀}
    {sign : Bool} {j : Fin m} (hj : 0 < j.val) {θ : Fin m → ℝ} {z : ℂ} (cert : CertifiedPointShape O T sign j θ z)
    (logs : ∀ (l : Fin m) (v : ℂ), v ∈ (O.geometry.room sign l).domain → v ∈ (T.geometry.room sign l).domain →
      T.input v = O.input v →
      (O.geometry.determination sign l).logarithm l v = (T.geometry.determination sign l).logarithm l v)
    (hzO : z ∈ (O.geometry.room sign j).domain) (belowO : signedHeight sign z ≤ (O.geometry.room sign j).good z.re)
    (h0 : 0 ≤ signedHeight sign z)
    {P'' : FreePath F} (X : AngularGeometry P'') (hstX : X.commonStart < z.re)
    (roomsX : ∀ l : Fin m, l = j ∨ l.val + 1 = j.val → (X.room sign l).domain ⊆ (T.geometry.room sign l).domain)
    (sameG : ∀ l : Fin m, l = j ∨ l.val + 1 = j.val →
      (X.determination sign l).logarithm l (atHeight sign z.re ((X.room sign l).good z.re)) =
        (T.geometry.determination sign l).logarithm l (atHeight sign z.re ((X.room sign l).good z.re)))
    (rateX : ∀ l : Fin m, P''.rate l z.re = T.path.rate l z.re)
    (angleX : 2 * X.epsilon j ≤ O.geometry.epsilon j)
    (ratio : 51 / 20 * (O.geometry.epsilon ⟨j.val - 1, by omega⟩ / O.path.rate ⟨j.val - 1, by omega⟩ z.re) ≤
      X.epsilon ⟨j.val - 1, by omega⟩ / O.path.rate ⟨j.val - 1, by omega⟩ z.re)
    (sideCos : O.path.rate ⟨j.val - 1, by omega⟩ z.re *
      Real.cos (ecPhase O.geometry sign ⟨j.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ z.re
        ((O.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re)) ≤ X.epsilon ⟨j.val - 1, by omega⟩ / 2)
    (errO : O.geometry.error.value z.re ≤ 1 / 10) :
    z ∈ (X.room sign j).domain ∧
      (X.room sign ⟨j.val - 1, by omega⟩).good z.re + (X.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re <
        signedHeight sign z ∧
      signedHeight sign z < (X.room sign j).good z.re := by
  obtain ⟨input, rates, roomT, errT, side⟩ := cert
  obtain ⟨-, sideClause⟩ := side hj
  have hz := atHeight_re_signedHeight sign z
  have hstO : (O.geometry.room sign j).start < z.re := hzO.1
  have hΛ : 0 < O.path.rate j z.re := O.geometry.rates_positive sign j z.re hstO
  have hεX := X.epsilon_positive j
  have angle : X.epsilon j / O.path.rate j z.re < O.geometry.epsilon j / O.path.rate j z.re :=
    div_lt_div_of_pos_right (by linarith) hΛ
  have key := mem_room_of_source O.geometry T.geometry X sign j hj (u := z.re) (h := signedHeight sign z)
    (by rw [hz]; exact hzO) belowO h0 (by rw [hz]; exact roomT)
    (by rw [hz]; exact logs j z hzO roomT input)
    (fun hO hT => by rw [hz] at hO hT ⊢; exact logs _ z hO hT input)
    (fun hup => (sideClause hup).1)
    (fun hup hw => logs _ _ (ec_side_height_mem_band _ (by rw [O.geometry.common_start]; rw [← O.geometry.common_start sign j]; exact hstO)) hw
      (sideClause hup).2)
    hstX roomsX sameG rates rateX angle ratio sideCos errO errT
  rw [hz] at key
  exact key

/-- The kept point of a certified test from its clauses without the lifts, `j = 0` (`kept_of_certified_zero`). -/
theorem kept_of_shape_zero {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R} {T : PacketTest F n b R₀}
    {sign : Bool} {j : Fin m} (hj : j.val = 0) {θ : Fin m → ℝ} {z : ℂ} (cert : CertifiedPointShape O T sign j θ z)
    (logs : (O.geometry.determination sign j).logarithm j z = (T.geometry.determination sign j).logarithm j z)
    (hzO : z ∈ (O.geometry.room sign j).domain) (belowO : signedHeight sign z ≤ (O.geometry.room sign j).good z.re)
    (h0 : 0 ≤ signedHeight sign z)
    {P'' : FreePath F} (X : AngularGeometry P'') (hstX : (X.room sign j).start < z.re)
    (roomsX : (X.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (sameG : (X.determination sign j).logarithm j (atHeight sign z.re ((X.room sign j).good z.re)) =
        (T.geometry.determination sign j).logarithm j (atHeight sign z.re ((X.room sign j).good z.re)))
    (rateX : P''.rate j z.re = T.path.rate j z.re) (angleX : 2 * X.epsilon j ≤ O.geometry.epsilon j)
    (errO : O.geometry.error.value z.re ≤ 1 / 10) :
    z ∈ (X.room sign j).domain ∧ signedHeight sign z < (X.room sign j).good z.re := by
  obtain ⟨-, rates, roomT, errT, -⟩ := cert
  have hz := atHeight_re_signedHeight sign z
  have hstO : (O.geometry.room sign j).start < z.re := hzO.1
  have hΛ : 0 < O.path.rate j z.re := O.geometry.rates_positive sign j z.re hstO
  have hεX := X.epsilon_positive j
  have angle : X.epsilon j / P''.rate j z.re < O.geometry.epsilon j / O.path.rate j z.re := by
    rw [rateX, rates j]
    exact div_lt_div_of_pos_right (by linarith) hΛ
  have key := mem_room_zero_of_source O.geometry T.geometry X sign j hj (u := z.re) (h := signedHeight sign z)
    (by rw [hz]; exact hzO) belowO h0 (by rw [hz]; exact roomT) (by rw [hz]; exact logs) hstX roomsX sameG angle
    (by linarith) (by linarith)
  rw [hz] at key
  exact key

/-- The next test and the narrowing of a terminal isolation keep a certified test `T` at a point `z` of band `j`, below
an angle `low`: the rooms of the next test at bands `j - 1` and `j` inside those of `T`, the point past the common
starts of the next test and the narrowing, their angles at band `j` at most half of `low`, and the next test with the
angle of `T` at band `j - 1`. -/
def KeepsCertified {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'} {p : Fin m}
    {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m} {e : EarlierTerminalZero G a}
    (I : TerminalIsolation G a last e) {R₀ : PacketRequest m n k b} (T : PacketTest F n b R₀) (sign : Bool)
    (j : Fin m) (low : ℝ) (z : ℂ) : Prop :=
  (∀ l : Fin m, l = j ∨ l.val + 1 = j.val →
    (I.next.test.geometry.room sign l).domain ⊆ (T.geometry.room sign l).domain) ∧
  I.next.test.geometry.commonStart < z.re ∧ I.narrowing.geometry.commonStart < z.re ∧
  2 * I.next.test.geometry.epsilon j ≤ low ∧ 2 * I.narrowing.geometry.epsilon j ≤ low ∧
  ∀ h : 0 < j.val, I.next.test.geometry.epsilon ⟨j.val - 1, by omega⟩ = T.geometry.epsilon ⟨j.val - 1, by omega⟩

/-- A point of a band strictly above the collar's outer edge is not in the collar. -/
theorem not_mem_collar_of_above {sign : Bool} {B : BandRoom sign} {z : ℂ}
    (above : B.good z.re + B.collarWidth z.re < signedHeight sign z) : z ∉ B.collar := by
  intro hc
  have := (abs_lt.mp hc.2).2
  linarith

/-- From the clauses of a certified test `T` (without its lifts) at a point `z` of band `j` of a member `O`, at or below the member's good
contour, for a terminal isolation at a band `p ≥ j` whose next test and narrowing keep `T` below a lower bound of the
member's angle at the band, with the band logarithms of
the next test those of `T`, its rates those of `T`, the member's angle at band `j - 1` at most `20 / 51` of that of `T`,
the member's side cosine there at most half of it and the member's error at most `1 / 10`: the point lies in the
narrowing's room of band `j`, the narrowing is at least twice as vertical as the member at the band, and the point is
clear of the next test's collar of band `j - 1`. Source: `03-separation.tex:106–112,244–251,1065–1147`. -/
theorem source_room_of_certified {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R}
    {T : PacketTest F n b R₀} {C' : PacketCore Tag F n b} {D' : PacketData C'}
    {V : PacketPathSupply C' D'} {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {last : p.val + 1 = m} {e : EarlierTerminalZero G a} (I : TerminalIsolation G a last e)
    {sign : Bool} {j : Fin m} (hj : j ≤ p) {θ : Fin m → ℝ} {low : ℝ} {z : ℂ}
    (cert : CertifiedPointShape O T sign j θ z) (keeps : KeepsCertified I T sign j low z)
    (logs : ∀ (l : Fin m) (v : ℂ), v ∈ (O.geometry.room sign l).domain → v ∈ (T.geometry.room sign l).domain →
      T.input v = O.input v →
      (O.geometry.determination sign l).logarithm l v = (T.geometry.determination sign l).logarithm l v)
    (logsX : ∀ (l : Fin m) (v : ℂ), v ∈ (I.next.test.geometry.room sign l).domain → v ∈ (T.geometry.room sign l).domain →
      (I.next.test.geometry.determination sign l).logarithm l v = (T.geometry.determination sign l).logarithm l v)
    (rates : ∀ l : Fin m, I.next.test.path.rate l z.re = T.path.rate l z.re)
    (hzO : z ∈ (O.geometry.room sign j).domain) (belowO : signedHeight sign z ≤ (O.geometry.room sign j).good z.re)
    (h0 : 0 ≤ signedHeight sign z) (lowAngle : low ≤ O.geometry.epsilon j)
    (ratio : ∀ h : 0 < j.val,
      51 / 20 * O.geometry.epsilon ⟨j.val - 1, by omega⟩ ≤ T.geometry.epsilon ⟨j.val - 1, by omega⟩)
    (sideCos : ∀ h : 0 < j.val, O.path.rate ⟨j.val - 1, by omega⟩ z.re *
      Real.cos (ecPhase O.geometry sign ⟨j.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ z.re
        ((O.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re)) ≤ T.geometry.epsilon ⟨j.val - 1, by omega⟩ / 2)
    (errO : O.geometry.error.value z.re ≤ 1 / 10) :
    z ∈ (I.narrowing.geometry.room sign j).domain ∧ 2 * I.narrowing.geometry.epsilon j ≤ O.geometry.epsilon j ∧
      ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar := by
  obtain ⟨roomsX, startX, startN, angleX, angleN, keepAngle⟩ := keeps
  set X := I.next.test.geometry with hX
  set N := I.narrowing.geometry with hN
  have halfX : 2 * X.epsilon j ≤ O.geometry.epsilon j := by linarith
  have halfN : 2 * N.epsilon j ≤ O.geometry.epsilon j := by linarith
  have roomsN : ∀ l : Fin m, l = j ∨ l.val + 1 = j.val → (N.room sign l).domain ⊆ (T.geometry.room sign l).domain :=
    fun l hl => (I.narrowing.domains sign l).trans (roomsX l hl)
  have sameGX : ∀ l : Fin m, l = j ∨ l.val + 1 = j.val →
      (X.determination sign l).logarithm l (atHeight sign z.re ((X.room sign l).good z.re)) =
        (T.geometry.determination sign l).logarithm l (atHeight sign z.re ((X.room sign l).good z.re)) :=
    fun l hl => logsX l _ (ec_good_height_mem_band _ (by rw [X.common_start]; exact startX))
      (roomsX l hl (ec_good_height_mem_band _ (by rw [X.common_start]; exact startX)))
  have sameGN : ∀ l : Fin m, l = j ∨ l.val + 1 = j.val →
      (N.determination sign l).logarithm l (atHeight sign z.re ((N.room sign l).good z.re)) =
        (T.geometry.determination sign l).logarithm l (atHeight sign z.re ((N.room sign l).good z.re)) := by
    intro l hl
    rw [hN, I.narrowing.logarithms sign l]
    exact logsX l _ (I.narrowing.domains sign l (ec_good_height_mem_band _ (by rw [N.common_start]; exact startN)))
      (roomsN l hl (ec_good_height_mem_band _ (by rw [N.common_start]; exact startN)))
  have hstO : O.geometry.commonStart < z.re := O.geometry.commonStart_lt_of_mem_room hzO
  refine ⟨?_, by linarith, fun h => ?_⟩
  · by_cases h : 0 < j.val
    · have hlow : (⟨j.val - 1, by omega⟩ : Fin m) < p := Fin.lt_def.mpr (by have := Fin.le_def.mp hj; simp; omega)
      have angleN' : N.epsilon ⟨j.val - 1, by omega⟩ = T.geometry.epsilon ⟨j.val - 1, by omega⟩ := by
        rw [hN, I.narrowing.inner_epsilon _ hlow]
        exact keepAngle h
      have hr : 0 < O.path.rate ⟨j.val - 1, by omega⟩ z.re :=
        O.geometry.rates_positive sign _ z.re (by rw [O.geometry.common_start]; exact hstO)
      have ratioN : 51 / 20 * (O.geometry.epsilon ⟨j.val - 1, by omega⟩ / O.path.rate ⟨j.val - 1, by omega⟩ z.re) ≤
          N.epsilon ⟨j.val - 1, by omega⟩ / O.path.rate ⟨j.val - 1, by omega⟩ z.re := by
        rw [angleN', mul_div_assoc']
        exact div_le_div_of_nonneg_right (ratio h) hr.le
      have sideN := sideCos h
      rw [← angleN'] at sideN
      exact (kept_of_shape h cert logs hzO belowO h0 N startN roomsN sameGN rates halfN ratioN sideN errO).1
    · have hj0 : j.val = 0 := by omega
      have roomT : z ∈ (T.geometry.room sign j).domain := cert.2.2.1
      exact (kept_of_shape_zero hj0 cert (logs j z hzO roomT cert.1) hzO belowO h0 N
        (by rw [N.common_start]; exact startN) (roomsN j (Or.inl rfl)) (sameGN j (Or.inl rfl)) (rates j) halfN
        errO).1
  · have hr : 0 < O.path.rate ⟨j.val - 1, by omega⟩ z.re :=
      O.geometry.rates_positive sign _ z.re (by rw [O.geometry.common_start]; exact hstO)
    have ratioX : 51 / 20 * (O.geometry.epsilon ⟨j.val - 1, by omega⟩ / O.path.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        X.epsilon ⟨j.val - 1, by omega⟩ / O.path.rate ⟨j.val - 1, by omega⟩ z.re := by
      rw [hX, keepAngle h, mul_div_assoc']
      exact div_le_div_of_nonneg_right (ratio h) hr.le
    have sideX := sideCos h
    rw [← keepAngle h] at sideX
    exact not_mem_collar_of_above
      (kept_of_shape h cert logs hzO belowO h0 X startX roomsX sameGX rates halfX ratioX sideX errO).2.1

#print axioms CertifiedPointClausesTheta.shape
#print axioms kept_of_shape
#print axioms kept_of_shape_zero
#print axioms not_mem_collar_of_above
#print axioms source_room_of_certified

end Hilbert16.CleanRoom
