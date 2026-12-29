import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.CleanRoom.Calculus.PositiveInsideTerminal
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveSidePlacement
/-! # Inside points clear of the selected previous collar, by the side of the given geometry

A point of band `j` of a given geometry, above the inner edge of the collar of band `j - 1`, is either above the side of
band `j - 1` or in its owning fringe. Above the side, the second point is the side point on the same vertical line:
when the band logarithms of band `j - 1` of the given geometry and of a second geometry agree there and the rate times
the cosine of the phase there is at most half the angle of the second geometry, the collar of band `j - 1` of the
second geometry lies below the side point. In the fringe, the band logarithms agree at the point itself and the angle
of the second geometry is at least `51 / 20` times that of the given one, so the collar lies below the point. In both
cases the point is clear of the collar of band `j - 1` of the second geometry; no gap of the previous band is read.
Source: `03-separation.tex:44–50,106–112,244–251,1288–1299`; `04-calculus.tex:561–575`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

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

end Hilbert16.CleanRoom
