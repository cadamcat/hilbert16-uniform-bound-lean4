import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveInsideLimit
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositivePointPlacement
import Hilbert16.FlagContours.Slice
import Hilbert16.Retest.FormalArray
/-! # Inside points clear of the selected previous collar

Under the second-point premise, a point of band `j` of a given geometry which lay in the collar of band `j - 1` of a
second geometry would lie in the owning fringe of band `j - 1` of the given geometry. When the two band logarithms of
band `j - 1` agree at the point itself, the fringe comparison at the point puts the collar of the second geometry
strictly below the point. So no inside point lies in the selected previous collar, and the terminal value there is the
zero-prefix raw of the band itself: the inside value limit needs no gap of the previous band.
Source: `03-separation.tex:106–112,244–251,1288–1299,1409–1427`; `04-calculus.tex:561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Under the second-point premise, a point of the room of band `j` of the given geometry at which the band logarithms
of band `j - 1` of both geometries agree, whenever it lies in the collar of band `j - 1` of the second geometry, does
not lie in that collar. Source: `03-separation.tex:106–112,244–251,1288–1299`. -/
theorem not_mem_collar_of_secondPointBelow {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P')
    (sign : Bool) (j : Fin m) {z : ℂ} (second : SecondPointBelow O G sign j z) (h : 0 < j.val)
    (insideO : z ∈ (O.room sign j).domain)
    (same : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar →
      (O.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ z =
        (G.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ z) :
    z ∉ (G.room sign ⟨j.val - 1, by omega⟩).collar := by
  intro collar
  obtain ⟨_, fringe⟩ := collar_of_secondPointBelow O G sign j second h insideO collar
  obtain ⟨_, _, angle, errO, errG, cosO⟩ := second h
  have hz : atHeight sign z.re (signedHeight sign z) = z := atHeight_signedHeight sign z
  have above := above_collar_at_point O G sign ⟨j.val - 1, by omega⟩ (u := z.re) (h := signedHeight sign z)
    (by rw [hz]; exact fringe) (by rw [hz]; exact collar.1) (by rw [hz]; exact same collar) angle errO errG cosO
  obtain ⟨_, c2⟩ := abs_lt.mp collar.2
  linarith

#print axioms not_mem_collar_of_secondPointBelow

/-- The inside placement on the terminal isolation under the second-point premise, with the band logarithms of band
`j - 1` of the given geometry and of the selected test agreeing at the point when it lies in the selected collar: the
point lies in the inner terminal domain, in the room of band `j` of the selected test at or below the inner edge of its
collar, in the coupled domain, and clear of the selected collar of band `j - 1`.
Source: `03-separation.tex:106–112,244–251,270–294,1118–1147,1288–1299`. -/
theorem inside_point_on_terminal_clear {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {ell : Space m} {e : ℝ} {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G e} (I : TerminalIsolation G e last earlier) {P : FreePath F} (O : AngularGeometry P)
    (sign : Bool) (j : Fin m)
    (hj : j ≤ p) {z : ℂ}
    (insideO : z ∈ (O.room sign j).domain)
    (belowO : signedHeight sign z ≤ (O.room sign j).good z.re)
    (roomN : z ∈ (I.narrowing.geometry.room sign j).domain)
    (sameLog : (O.determination sign j).logarithm j z = (I.narrowing.geometry.determination sign j).logarithm j z)
    (angle : 2 * (I.narrowing.geometry.epsilon j / I.next.test.path.rate j z.re) ≤ O.epsilon j / P.rate j z.re)
    (cosO : O.epsilon j / P.rate j z.re ≤ 1) (errO : O.error.value z.re < 1)
    (errN : I.narrowing.geometry.error.value z.re ≤ 1 / 10)
    (second : SecondPointBelow O I.next.test.geometry sign j z)
    (sameBelow : ∀ h : 0 < j.val, z ∈ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      (O.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ z =
        (I.next.test.geometry.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ z) :
    z ∈ terminalInnerSide I sign ∧ z ∈ (I.next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
        (I.next.test.geometry.room sign j).collarWidth z.re) ∧
      z ∈ coupledDomain I.next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) := by
  obtain ⟨inner, room, below, coupled, _⟩ := inside_point_on_terminal_second I O sign j hj insideO belowO roomN sameLog
    angle cosO errO errN second
  exact ⟨inner, room, below, coupled, fun h =>
    not_mem_collar_of_secondPointBelow O I.next.test.geometry sign j second h insideO (sameBelow h)⟩

#print axioms inside_point_on_terminal_clear

/-- Along anchored points of the inner terminal domains in the room of a band at or below the inner edge of its own
collar and clear of the selected collar of the previous band, the zero-prefix raw of the band of any evaluation with
the same input and the same lift of the band at the points minus the terminal coefficient at its ordinary input tends
to zero. Source: `03-separation.tex:1148–1166,1288–1299,1409–1427`; `04-calculus.tex:561–575`. -/
theorem tendsto_inside_value_sub_target_clear {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily V p (0 : Space m) 0 last) {t : Space n}
    (limits : TerminalWindowLimits T t) (ordinaryWindow : TerminalOrdinaryWindow T t)
    (continuous : ContinuousAt (C.coefficient true 0).value (fun j => (t j : ℂ)))
    (sign : Bool) (j : Fin m) (hj : j ≤ p) (z : ℕ → ℂ)
    (domain : ∀ q, z q ∈ T.domain q) (anchor : ∀ q, (z q).re = T.anchor q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩)
    (clear : ∀ q, ∀ h : 0 < j.val,
      z q ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    {R : PacketRequest m n k b} (U : ℕ → PacketTest F n b R) (E : ∀ q, PacketEvaluation C (U q))
    (lift : ∀ q, (E q).lift sign j = ((T.isolated q).next.evaluation ()).lift sign j)
    (input : ∀ q, (U q).input (z q) = (T.isolated q).next.test.input (z q))
    (rawE : ∀ q, z q ∈ (E q).domain sign ⟨j.castSucc, 0⟩) :
    Tendsto (fun q => ‖((E q).raw sign ⟨j.castSucc, 0⟩).jet [] (z q) -
      ordinaryCoefficientExtension (C.coefficient true 0).value ((U q).input (z q))‖) atTop (𝓝 0) :=
  tendsto_inside_value_sub_target T limits ordinaryWindow continuous sign j hj z domain anchor selects room below
    coupled window raw (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
    (fun q h collar => absurd collar (clear q h)) U E lift input rawE

#print axioms tendsto_inside_value_sub_target_clear

end Hilbert16.CleanRoom
