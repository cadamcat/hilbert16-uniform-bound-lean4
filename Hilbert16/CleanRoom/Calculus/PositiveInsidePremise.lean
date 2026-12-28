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
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.PositiveInsideCollar
import Hilbert16.CleanRoom.Calculus.PositiveInsideDomain
import Hilbert16.CleanRoom.Calculus.PositiveInsideTerminal
import Hilbert16.CleanRoom.Calculus.PositivePointPlacement
import Hilbert16.FlagContours.Slice
/-! # Placing a point inside a band on the terminal isolation

The premise of the inside placement: below the band of the point, the narrowing of the terminal isolation has, at the
real part of the point, the good contours and collar widths of the given geometry (`SameRoomsBelow`). With it, a point
inside the band of the given geometry which lies in the room of that band of the narrowing, with the same band
logarithm there and an angle over the rate at most half as large, lies in the inner terminal domain, in the room of the
band of the selected test at or below the inner edge of its collar, and in the coupled domain; a point of the selected
collar of the previous band lies in the owning fringe of the previous band of the given geometry, where its gaps hold.
Source: `03-separation.tex:270–294,1118–1147,1288–1299`; `04-calculus.tex:561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The premise of the inside placement: below band `j`, the second geometry has at the real part `u` the good contours
and collar widths of the first. -/
def SameRoomsBelow {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P') (sign : Bool) (j : Fin m)
    (u : ℝ) : Prop :=
  ∀ i : Fin m, i < j → (G.room sign i).good u = (O.room sign i).good u ∧
    (G.room sign i).collarWidth u = (O.room sign i).collarWidth u

/-- Under the premise, a point of a collar of the second geometry below band `j` lies in the collar and in the owning
fringe of that band of the first. -/
theorem collar_of_sameRoomsBelow {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P') (sign : Bool)
    (j : Fin m) {z : ℂ} (same : SameRoomsBelow O G sign j z.re) {i : Fin m} (hi : i < j)
    (pastO : O.commonStart < z.re) (collar : z ∈ (G.room sign i).collar) :
    z ∈ (O.room sign i).collar ∧ z ∈ (O.room sign i).fringe := by
  obtain ⟨hg, hw⟩ := same i hi
  have hst : (O.room sign i).start < z.re := by rw [O.common_start]; exact pastO
  have ord := (O.room sign i).ordered z.re hst
  have hsw := (O.room sign i).side_positive z.re hst
  have hab := collar.2
  rw [hg, hw] at hab
  obtain ⟨h1, h2⟩ := abs_lt.mp hab
  have dom : z ∈ (O.room sign i).domain := ⟨hst, by linarith [ord.1], by linarith [ord.2.1, ord.2.2]⟩
  exact ⟨⟨dom, by rw [abs_lt]; constructor <;> linarith⟩, ⟨dom, by linarith, by linarith [ord.2.1]⟩⟩

/-- A point of a usable band outside its owning fringe lies at or below the inner edge of its collar. -/
theorem le_good_sub_of_not_fringe {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m}
    {z : ℂ} (usable : z ∈ usablePacketBand T sign j) (outside : z ∉ (T.geometry.room sign j).fringe) :
    signedHeight sign z ≤ (T.geometry.room sign j).good z.re - (T.geometry.room sign j).collarWidth z.re := by
  by_contra! h
  exact outside ⟨usable.1, h, usable.2⟩

/-- The value of a terminal family at a point of the terminal coupled domain of one side is the terminal value of that
side. -/
theorem terminal_value_eq_isolated {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {last : p.val + 1 = m}
    {ell : Space m} {e : ℝ} (T : ControlledTerminalFamily V p ell e last) (q : ℕ) (sign : Bool) {z : ℂ}
    (hz : z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign p) :
    T.value q z = (T.isolated q).value sign z := by
  classical
  unfold ControlledTerminalFamily.value
  cases sign
  · by_cases ht : z ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry true p
    · rw [if_pos ht]
      exact (T.isolated q).overlap ⟨ht, hz⟩
    · rw [if_neg ht]
  · rw [if_pos hz]

#print axioms collar_of_sameRoomsBelow
#print axioms le_good_sub_of_not_fringe
#print axioms terminal_value_eq_isolated

/-- A point inside band `j` of a given geometry, in the room of band `j` of the narrowing of a terminal isolation, with
the same band logarithm there, an angle over the rate at most half that of the given geometry, and the rooms of the
given geometry below band `j` (`SameRoomsBelow`), lies in the inner terminal side and in the coupled domain of the
selected test, in its room of band `j` at or below the inner edge of its collar; and a point of its collar of band
`j - 1` lies in the owning fringe of band `j - 1` of the given geometry.
Source: `03-separation.tex:270–294,1118–1147,1288–1299`; `04-calculus.tex:561–575`. -/
theorem inside_point_on_terminal {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {last : p.val + 1 = m}
    {ell : Space m} {e : ℝ} {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G e}
    (I : TerminalIsolation G e last earlier) {P : FreePath F} (O : AngularGeometry P) (sign : Bool) (j : Fin m)
    (hj : j ≤ p) {z : ℂ}
    (insideO : z ∈ (O.room sign j).domain)
    (belowO : signedHeight sign z ≤ (O.room sign j).good z.re)
    (roomN : z ∈ (I.narrowing.geometry.room sign j).domain)
    (sameLog : (O.determination sign j).logarithm j z = (I.narrowing.geometry.determination sign j).logarithm j z)
    (angle : 2 * (I.narrowing.geometry.epsilon j / I.next.test.path.rate j z.re) ≤ O.epsilon j / P.rate j z.re)
    (cosO : O.epsilon j / P.rate j z.re ≤ 1) (errO : O.error.value z.re < 1)
    (errN : I.narrowing.geometry.error.value z.re ≤ 1 / 10)
    (sameRooms : SameRoomsBelow O I.narrowing.geometry sign j z.re) :
    z ∈ terminalInnerSide I sign ∧ z ∈ (I.next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
        (I.next.test.geometry.room sign j).collarWidth z.re) ∧
      z ∈ coupledDomain I.next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z ∈ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ (O.room sign ⟨j.val - 1, by omega⟩).fringe) := by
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
  refine ⟨⟨terminal, lastGood⟩, roomNext, fun hlt => ?_, I.narrowing.coupled_subset sign terminal.1, fun h collar => ?_⟩
  · have hstNext : (I.next.test.geometry.room sign j).start < z.re := by
      rw [I.next.test.geometry.common_start]; exact pastNext
    rw [← I.narrowing.inner_joins sign j z.re hlt hstN hstNext,
      ← (I.narrowing.inner_rooms sign j z.re hlt hstN hstNext).1]
    exact below.le
  · have hi : (⟨j.val - 1, by omega⟩ : Fin m) < j := by
      rw [Fin.lt_def]
      change j.val - 1 < j.val
      omega
    have hip : (⟨j.val - 1, by omega⟩ : Fin m) < p := lt_of_lt_of_le hi hj
    have hstN' : (N.room sign ⟨j.val - 1, by omega⟩).start < z.re := by rw [N.common_start]; exact pastN
    have hstNext' : (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).start < z.re := by
      rw [I.next.test.geometry.common_start]; exact pastNext
    have collarN : z ∈ (N.room sign ⟨j.val - 1, by omega⟩).collar := by
      refine ⟨?_, ?_⟩
      · have dom := collar.1
        have hord := (N.room sign ⟨j.val - 1, by omega⟩).ordered z.re hstN'
        have hsw := (N.room sign ⟨j.val - 1, by omega⟩).side_positive z.re hstN'
        have hab := collar.2
        rw [← I.narrowing.inner_joins sign _ z.re hip hstN' hstNext',
          ← (I.narrowing.inner_rooms sign _ z.re hip hstN' hstNext').1] at hab
        obtain ⟨h1, h2⟩ := abs_lt.mp hab
        exact ⟨hstN', by linarith [hord.1], by linarith [hord.2.1, hord.2.2]⟩
      · have hab := collar.2
        rw [← I.narrowing.inner_joins sign _ z.re hip hstN' hstNext',
          ← (I.narrowing.inner_rooms sign _ z.re hip hstN' hstNext').1] at hab
        exact hab
    exact (collar_of_sameRoomsBelow O N sign j sameRooms hi (O.commonStart_lt_of_mem_room insideO) collarN).2

#print axioms inside_point_on_terminal


/-- The premise of the inside placement by a second point: the point of the vertical line of `z` at the outer edge
of the collar of band `j - 1` of the given geometry lies above the lower edge of the room of band `j - 1` of the second
geometry; below its upper edge the two band logarithms agree there; the angle over the rate of the second geometry is
at least `51 / 20` times that of the given geometry; and the errors are small. -/
def SecondPointBelow {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P') (sign : Bool) (j : Fin m)
    (z : ℂ) : Prop :=
  ∀ h : 0 < j.val,
    (G.room sign ⟨j.val - 1, by omega⟩).lower z.re <
      (O.room sign ⟨j.val - 1, by omega⟩).good z.re + (O.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re ∧
    ((O.room sign ⟨j.val - 1, by omega⟩).good z.re + (O.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re <
        (G.room sign ⟨j.val - 1, by omega⟩).upper z.re →
      (O.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
          (atHeight sign z.re ((O.room sign ⟨j.val - 1, by omega⟩).good z.re +
            (O.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re)) =
        (G.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
          (atHeight sign z.re ((O.room sign ⟨j.val - 1, by omega⟩).good z.re +
            (O.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re))) ∧
    51 / 20 * (O.epsilon ⟨j.val - 1, by omega⟩ / P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
      G.epsilon ⟨j.val - 1, by omega⟩ / P'.rate ⟨j.val - 1, by omega⟩ z.re ∧
    O.error.value z.re ≤ 1 / 10 ∧ G.error.value z.re ≤ 1 / 10 ∧
    O.epsilon ⟨j.val - 1, by omega⟩ / P.rate ⟨j.val - 1, by omega⟩ z.re ≤ 1 / 2

/-- Under the second-point premise, a point of band `j` of the given geometry inside its room of band `j` (above the
inner edge of the collar of band `j - 1`) which lies in the collar of band `j - 1` of the second geometry lies in the
collar and the owning fringe of band `j - 1` of the given geometry.
Source: `03-separation.tex:106–112,244–251,1288–1299`. -/
theorem collar_of_secondPointBelow {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P') (sign : Bool)
    (j : Fin m) {z : ℂ} (second : SecondPointBelow O G sign j z) (h : 0 < j.val)
    (insideO : z ∈ (O.room sign j).domain) (collar : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar) :
    z ∈ (O.room sign ⟨j.val - 1, by omega⟩).collar ∧ z ∈ (O.room sign ⟨j.val - 1, by omega⟩).fringe := by
  obtain ⟨lowG, sameLog, angle, errO, errG, cosO⟩ := second h
  set i : Fin m := ⟨j.val - 1, by omega⟩
  have past : O.commonStart < z.re := O.commonStart_lt_of_mem_room insideO
  have hst : (O.room sign i).start < z.re := by rw [O.common_start]; exact past
  have ord := (O.room sign i).ordered z.re hst
  have hcw := (O.room sign i).collar_positive z.re hst
  have hsw := (O.room sign i).side_positive z.re hst
  have fringeW : atHeight sign z.re ((O.room sign i).good z.re + (O.room sign i).collarWidth z.re) ∈
      (O.room sign i).fringe := by
    refine ⟨⟨by simpa only [atHeight_re] using hst, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [atHeight_re, signedHeight_atHeight] <;> linarith [ord.1, ord.2.1, ord.2.2]
  have hstG : (G.room sign i).start < z.re := collar.1.1
  have ordG := (G.room sign i).ordered z.re hstG
  have hswG := (G.room sign i).side_positive z.re hstG
  have above : (G.room sign i).good z.re + (G.room sign i).collarWidth z.re <
      (O.room sign i).good z.re + (O.room sign i).collarWidth z.re := by
    by_cases hup : (O.room sign i).good z.re + (O.room sign i).collarWidth z.re < (G.room sign i).upper z.re
    · have roomG : atHeight sign z.re ((O.room sign i).good z.re + (O.room sign i).collarWidth z.re) ∈
          (G.room sign i).domain := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [atHeight_re, signedHeight_atHeight]
        · exact hstG
        · exact lowG
        · exact hup
      exact above_collar_at_point O G sign i fringeW roomG (sameLog hup) angle errO errG cosO
    · push Not at hup
      linarith [ordG.1, ordG.2.1, ordG.2.2]
  have entering := O.entering_boundary sign j h z.re past
  have hlow : (O.room sign j).lower z.re < signedHeight sign z := insideO.2.1
  change _ = (O.room sign i).good z.re - (O.room sign i).collarWidth z.re at entering
  have hcol := collar.2
  obtain ⟨c1, c2⟩ := abs_lt.mp hcol
  have hup : signedHeight sign z < (O.room sign i).good z.re + (O.room sign i).collarWidth z.re := by linarith
  have dom : z ∈ (O.room sign i).domain := ⟨hst, by linarith [ord.1], by linarith [ord.2.1, ord.2.2]⟩
  exact ⟨⟨dom, by rw [abs_lt]; constructor <;> linarith⟩, ⟨dom, by linarith, by linarith [ord.2.1]⟩⟩

#print axioms collar_of_secondPointBelow

/-- The inside placement on the terminal isolation under the second-point premise instead of the same
rooms below the band. Source: `03-separation.tex:270–294,1118–1147,1288–1299`; `04-calculus.tex:561–575`. -/
theorem inside_point_on_terminal_second {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {last : p.val + 1 = m}
    {ell : Space m} {e : ℝ} {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G e}
    (I : TerminalIsolation G e last earlier) {P : FreePath F} (O : AngularGeometry P) (sign : Bool) (j : Fin m)
    (hj : j ≤ p) {z : ℂ}
    (insideO : z ∈ (O.room sign j).domain)
    (belowO : signedHeight sign z ≤ (O.room sign j).good z.re)
    (roomN : z ∈ (I.narrowing.geometry.room sign j).domain)
    (sameLog : (O.determination sign j).logarithm j z = (I.narrowing.geometry.determination sign j).logarithm j z)
    (angle : 2 * (I.narrowing.geometry.epsilon j / I.next.test.path.rate j z.re) ≤ O.epsilon j / P.rate j z.re)
    (cosO : O.epsilon j / P.rate j z.re ≤ 1) (errO : O.error.value z.re < 1)
    (errN : I.narrowing.geometry.error.value z.re ≤ 1 / 10)
    (second : SecondPointBelow O I.next.test.geometry sign j z) :
    z ∈ terminalInnerSide I sign ∧ z ∈ (I.next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
        (I.next.test.geometry.room sign j).collarWidth z.re) ∧
      z ∈ coupledDomain I.next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z ∈ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ (O.room sign ⟨j.val - 1, by omega⟩).fringe) := by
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
  refine ⟨⟨terminal, lastGood⟩, roomNext, fun hlt => ?_, I.narrowing.coupled_subset sign terminal.1, fun h collar => ?_⟩
  · have hstNext : (I.next.test.geometry.room sign j).start < z.re := by
      rw [I.next.test.geometry.common_start]; exact pastNext
    rw [← I.narrowing.inner_joins sign j z.re hlt hstN hstNext,
      ← (I.narrowing.inner_rooms sign j z.re hlt hstN hstNext).1]
    exact below.le
  · exact (collar_of_secondPointBelow O I.next.test.geometry sign j second h insideO collar).2

#print axioms inside_point_on_terminal_second

end Hilbert16.CleanRoom
