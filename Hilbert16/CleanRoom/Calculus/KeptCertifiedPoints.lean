import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.KeptRoomPoints
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # The points of a certified family kept by a later geometry

A test with the clauses of a certified test at a point of band `j > 0` of a member, at or below the member's good
contour of the band, plays the wider geometry for every later geometry along it: a later geometry with its rooms of
bands `j - 1` and `j` inside the test's, the test's band logarithms at its good points, the test's rates, its angle at
band `j` at most half the member's, and its angle at band `j - 1` at least `51 / 20` times the member's with the member's side
cosine at most half of it, keeps the point in its room of band `j`, strictly above its collar of band `j - 1` and
strictly below its good contour of band `j`. The band logarithms of the member and the test agree where the inputs do
(the test's lifts are the given ones by the clauses).
Source: `03-separation.tex:106–112,244–251,1065–1102,1128–1147`; `02-flags.tex:581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
  Hilbert16.CleanRoom.KeptRoomPoints

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The kept point of a certified test, `j > 0`. -/
theorem kept_of_certified {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R} {lift : Bool → Fin m → Tag}
    {T : PacketTest F n b R₀} {ET : PacketEvaluation C T} {sign : Bool} {j : Fin m} (hj : 0 < j.val)
    {z : ℂ} (cert : CertifiedPointClauses O lift T ET sign j z)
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
  obtain ⟨input, -, rates, -, roomT, errT, side⟩ := cert
  have sideClause := side hj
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

/-- The kept point of a certified test, `j = 0`. -/
theorem kept_of_certified_zero {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R} {lift : Bool → Fin m → Tag}
    {T : PacketTest F n b R₀} {ET : PacketEvaluation C T} {sign : Bool} {j : Fin m} (hj : j.val = 0)
    {z : ℂ} (cert : CertifiedPointClauses O lift T ET sign j z)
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
  obtain ⟨-, -, rates, -, roomT, errT, -⟩ := cert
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

#print axioms atHeight_re_signedHeight
#print axioms kept_of_certified
#print axioms kept_of_certified_zero

end Hilbert16.CleanRoom
