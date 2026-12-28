import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveInsideClear
import Hilbert16.CleanRoom.Calculus.PositiveInsideCollar
import Hilbert16.CleanRoom.Calculus.PositiveInsideDomain
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositivePointPlacement
import Hilbert16.CleanRoom.Calculus.PositiveSidePlacement
import Hilbert16.FlagContours.Slice
/-! # Inside points clear of the selected previous collar, by the side of the given geometry

A point of band `j` of a given geometry, above the inner edge of the collar of band `j - 1`, is either above the side of
band `j - 1` or in its owning fringe. Above the side, the second point is the side point on the same vertical line:
when the band logarithms of band `j - 1` of the given geometry and of a second geometry agree there and the rate times
the cosine of the phase there is at most half the angle of the second geometry, the collar of band `j - 1` of the
second geometry lies below the side point. In the fringe, the band logarithms agree at the point itself and the angle
of the second geometry is at least `51 / 20` times that of the given one, so the collar lies below the point. In both
cases the point is clear of the collar of band `j - 1` of the second geometry; no gap of the previous band is read.
Source: `03-separation.tex:44–50,106–112,244–251,1288–1299`; `04-calculus.tex:561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A point above the inner edge of the collar of band `i` of a given geometry is clear of the collar of band `i` of a
second geometry when the side point of band `i` on its vertical line has the same band logarithm on both and a small
side cosine, and the point itself has the same band logarithm when it lies in the rooms of both geometries, with
the angle of the second geometry at least `51 / 20` times that of the given one.
Source: `03-separation.tex:44–50,106–112,244–251`. -/
theorem not_mem_collar_of_side {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P') (sign : Bool)
    (i : Fin m) {z : ℂ} (hst : (O.room sign i).start < z.re)
    (lowerZ : (O.room sign i).good z.re - (O.room sign i).collarWidth z.re < signedHeight sign z)
    (wRoom : atHeight sign z.re ((O.room sign i).side z.re) ∈ (G.room sign i).domain)
    (sameW : (O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re)) =
      (G.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re)))
    (hrate : P'.rate i z.re = P.rate i z.re)
    (sideCos : P.rate i z.re * Real.cos (lateralSign sign *
      ((O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re))).im) ≤
        G.epsilon i / 2)
    (sameZ : z ∈ (O.room sign i).domain → z ∈ (G.room sign i).domain →
      (O.determination sign i).logarithm i z = (G.determination sign i).logarithm i z)
    (ratio : 51 / 20 * (O.epsilon i / P.rate i z.re) ≤ G.epsilon i / P'.rate i z.re)
    (errO : O.error.value z.re ≤ 1 / 10) (errG : G.error.value z.re ≤ 1 / 10)
    (cosO : O.epsilon i / P.rate i z.re ≤ 1 / 2) :
    z ∉ (G.room sign i).collar := by
  intro collar
  have hz : atHeight sign z.re (signedHeight sign z) = z := atHeight_signedHeight sign z
  obtain ⟨_, c2⟩ := abs_lt.mp collar.2
  by_cases hside : (O.room sign i).side z.re < signedHeight sign z
  · have := above_collar_of_side O G sign i hst wRoom sameW hrate (lt_of_le_of_lt errO (by norm_num)) errG sideCos
    linarith
  · push Not at hside
    have hord := (O.room sign i).ordered z.re hst
    have hsw := (O.room sign i).side_positive z.re hst
    have fringe : z ∈ (O.room sign i).fringe :=
      ⟨⟨hst, by linarith [hord.1], by linarith [hord.2.2]⟩, lowerZ, hside⟩
    have := above_collar_at_point O G sign i (u := z.re) (h := signedHeight sign z) (by rw [hz]; exact fringe)
      (by rw [hz]; exact collar.1) (by rw [hz]; exact sameZ fringe.1 collar.1) ratio errO errG cosO
    linarith

#print axioms not_mem_collar_of_side

/-- The clauses at band `i` of the second point at the side of a given geometry: the side point of band `i` on the
vertical line of `z` lies in the room of band `i` of the second geometry with the same band logarithm and a side cosine
at most half the angle of the second geometry; the rates agree; at `z` itself, in the rooms of both geometries, the
band logarithms agree; the angle of the second geometry is at least `51 / 20` times that of the given one; and the
errors and the angle over the rate are small. -/
def SidePointClauses {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P') (sign : Bool) (i : Fin m)
    (z : ℂ) : Prop :=
  atHeight sign z.re ((O.room sign i).side z.re) ∈ (G.room sign i).domain ∧
  (O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re)) =
    (G.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re)) ∧
  P'.rate i z.re = P.rate i z.re ∧
  P.rate i z.re * Real.cos (lateralSign sign *
    ((O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re))).im) ≤
      G.epsilon i / 2 ∧
  (z ∈ (O.room sign i).domain → z ∈ (G.room sign i).domain →
    (O.determination sign i).logarithm i z = (G.determination sign i).logarithm i z) ∧
  51 / 20 * (O.epsilon i / P.rate i z.re) ≤ G.epsilon i / P'.rate i z.re ∧
  O.error.value z.re ≤ 1 / 10 ∧ G.error.value z.re ≤ 1 / 10 ∧ O.epsilon i / P.rate i z.re ≤ 1 / 2

/-- A point of the room of band `j > 0` of a given geometry is clear of the collar of band `j - 1` of a second geometry
under the clauses of the side point at band `j - 1`. Source: `03-separation.tex:44–50,106–112,244–251`. -/
theorem not_mem_collar_of_sidePointClauses {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P')
    (sign : Bool) (j : Fin m) (h : 0 < j.val) {z : ℂ} (insideO : z ∈ (O.room sign j).domain)
    (side : SidePointClauses O G sign ⟨j.val - 1, by omega⟩ z) :
    z ∉ (G.room sign ⟨j.val - 1, by omega⟩).collar := by
  obtain ⟨wRoom, sameW, hrate, sideCos, sameZ, ratio, errO, errG, cosO⟩ := side
  have hstart : O.commonStart < z.re := O.commonStart_lt_of_mem_room insideO
  have hst : (O.room sign ⟨j.val - 1, by omega⟩).start < z.re := by
    rw [O.common_start]
    exact hstart
  have entering := O.entering_boundary sign j h z.re hstart
  have lowerZ : (O.room sign ⟨j.val - 1, by omega⟩).good z.re -
      (O.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re < signedHeight sign z := by
    rw [← entering]
    exact insideO.2.1
  exact not_mem_collar_of_side O G sign _ hst lowerZ wRoom sameW hrate sideCos sameZ ratio errO errG cosO

#print axioms not_mem_collar_of_sidePointClauses

/-- The inside placement on the terminal isolation by the side point: the point lies in the inner terminal domain, in
the room of band `j` of the selected test at or below the inner edge of its collar, in the coupled domain, and clear
of the selected collar of band `j - 1`. Source: `03-separation.tex:44–50,106–112,244–251,270–294,1118–1147`. -/
theorem inside_point_on_terminal_side {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {ell : Space m} {e : ℝ} {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G e} (I : TerminalIsolation G e last earlier) {P : FreePath F}
    (O : AngularGeometry P) (sign : Bool) (j : Fin m) (hj : j ≤ p) {z : ℂ}
    (insideO : z ∈ (O.room sign j).domain)
    (belowO : signedHeight sign z ≤ (O.room sign j).good z.re)
    (roomN : z ∈ (I.narrowing.geometry.room sign j).domain)
    (sameLog : (O.determination sign j).logarithm j z = (I.narrowing.geometry.determination sign j).logarithm j z)
    (angle : 2 * (I.narrowing.geometry.epsilon j / I.next.test.path.rate j z.re) ≤ O.epsilon j / P.rate j z.re)
    (cosO : O.epsilon j / P.rate j z.re ≤ 1) (errO : O.error.value z.re < 1)
    (errN : I.narrowing.geometry.error.value z.re ≤ 1 / 10)
    (clear : ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) :
    z ∈ terminalInnerSide I sign ∧ z ∈ (I.next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
        (I.next.test.geometry.room sign j).collarWidth z.re) ∧
      z ∈ coupledDomain I.next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) := by
  set N := I.narrowing.geometry
  have hz : atHeight sign z.re (signedHeight sign z) = z := atHeight_signedHeight sign z
  have below : signedHeight sign z < (N.room sign j).good z.re - (N.room sign j).collarWidth z.re := by
    have := below_collar_at_point O N sign j (u := z.re) (h := signedHeight sign z) (by rw [hz]; exact insideO)
      belowO (by rw [hz]; exact roomN) (by rw [hz]; exact sameLog) angle cosO errO errN
    exact this
  have pastN : N.commonStart < z.re := N.commonStart_lt_of_mem_room roomN
  have hstN : (N.room sign j).start < z.re := by rw [N.common_start]; exact pastN
  have hcwN := (N.room sign j).collar_positive z.re hstN
  obtain ⟨terminal, lastGood⟩ := mem_terminal_of_band N sign j p hj roomN (fun _ => below.le)
    (fun heq => by subst heq; linarith)
  have roomNext : z ∈ (I.next.test.geometry.room sign j).domain := I.narrowing.domains sign j roomN
  have pastNext : I.next.test.geometry.commonStart < z.re := I.next.test.geometry.commonStart_lt_of_mem_room roomNext
  refine ⟨⟨terminal, lastGood⟩, roomNext, fun hlt => ?_, I.narrowing.coupled_subset sign terminal.1,
    clear⟩
  have hstNext : (I.next.test.geometry.room sign j).start < z.re := by
    rw [I.next.test.geometry.common_start]; exact pastNext
  rw [← I.narrowing.inner_joins sign j z.re hlt hstN hstNext,
    ← (I.narrowing.inner_rooms sign j z.re hlt hstN hstNext).1]
  exact below.le

#print axioms inside_point_on_terminal_side

/-- The placement of an inside point of a test on a terminal isolation from the clauses of the side point: the point
lies in the inner terminal side, in the room of the band of the selected test at or below the inner edge of its collar,
in the coupled domain, and clear of the selected collar of the previous band.
Source: `03-separation.tex:44–50,106–112,244–251,270–294,1118–1147`. -/
theorem inside_place_of_side {Tag' : Type} {C' : PacketCore Tag' F n b} {D : PacketData C'}
    {V : PacketPathSupply C' D} {p : Fin m} {last : p.val + 1 = m} {ell : Space m} {e : ℝ}
    {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G e} (I : TerminalIsolation G e last earlier)
    {R' : PacketRequest m n k b} (Ot : PacketTest F n b R') (sign : Bool) (j : Fin m) (hj : j ≤ p) {z : ℂ}
    (usable : z ∈ usablePacketBand Ot sign j) (outside : z ∉ (Ot.geometry.room sign j).fringe)
    (roomN : z ∈ (I.narrowing.geometry.room sign j).domain)
    (angle : 2 * (I.narrowing.geometry.epsilon j / I.next.test.path.rate j z.re) ≤
      Ot.geometry.epsilon j / Ot.path.rate j z.re)
    (errO : Ot.geometry.error.value z.re < 1) (errN : I.narrowing.geometry.error.value z.re ≤ 1 / 10)
    (sameLogN : (Ot.geometry.determination sign j).logarithm j z =
      (I.next.test.geometry.determination sign j).logarithm j z)
    (clear : ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) :
    z ∈ terminalInnerSide I sign ∧ z ∈ (I.next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
        (I.next.test.geometry.room sign j).collarWidth z.re) ∧
      z ∈ coupledDomain I.next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) := by
  have insideO : z ∈ (Ot.geometry.room sign j).domain := usable.1
  have hst : (Ot.geometry.room sign j).start < z.re := insideO.1
  have hcw := (Ot.geometry.room sign j).collar_positive z.re hst
  have belowO : signedHeight sign z ≤ (Ot.geometry.room sign j).good z.re := by
    have := le_good_sub_of_not_fringe Ot usable outside
    linarith
  have cosO : Ot.geometry.epsilon j / Ot.path.rate j z.re ≤ 1 := by
    rw [← Ot.geometry.good_equation sign j z.re hst]
    exact Real.cos_le_one _
  have sameLog : (Ot.geometry.determination sign j).logarithm j z =
      (I.narrowing.geometry.determination sign j).logarithm j z := by
    rw [I.narrowing.logarithms sign j]
    exact sameLogN
  exact inside_point_on_terminal_side I Ot.geometry sign j hj insideO belowO roomN sameLog angle cosO errO errN clear

#print axioms inside_place_of_side

end Hilbert16.CleanRoom
