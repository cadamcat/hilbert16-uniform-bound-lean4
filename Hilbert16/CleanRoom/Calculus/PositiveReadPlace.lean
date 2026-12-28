import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveDerivTransfer
import Hilbert16.CleanRoom.Calculus.PositiveInsideDomain
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Points read on a terminal isolation, placed by the narrowing

A point of a band of the narrowing of a terminal isolation strictly below the good contour minus collar of that band of
the narrowing, clear of the selected collar of the band before, lies in the inner terminal side, in the selected room of
the band at or below the inner edge of its collar, and in the coupled domain (`terminal_place_of_below`). At an inside
point this comes from the member's good contour and half its angle (`inside_point_on_terminal_side`); at a point of the
member's fringe of the band before, read in that band, it comes from a quarter of the angles of the first terminal tests
(`collar_lt_collar_of_quarter`). With the placement given, the clauses of the supplies hold at every usable target
point of the band (`CoreConfiguration.supplyClauses_of_placed`).
Source: `03-separation.tex:44–50,78–86,106–112,244–251,270–294,1118–1147`; `04-calculus.tex:356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The placement of a point on a terminal isolation: in the inner terminal side, in the selected room of the band at
or below the inner edge of its collar before the last band, in the coupled domain, and clear of the selected collar of
the band before. -/
def TerminalPlace {Tag' : Type} {C' : PacketCore Tag' F n b} {D : PacketData C'} {V : PacketPathSupply C' D}
    {p : Fin m} {last : p.val + 1 = m} {ell : Space m} {e : ℝ} {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G e} (I : TerminalIsolation G e last earlier) (sign : Bool) (j : Fin m) (z : ℂ) :
    Prop :=
  z ∈ terminalInnerSide I sign ∧ z ∈ (I.next.test.geometry.room sign j).domain ∧
    (j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
      (I.next.test.geometry.room sign j).collarWidth z.re) ∧
    z ∈ coupledDomain I.next.test.geometry sign p ∧
    (∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)

/-- A point of the room of a band of the narrowing strictly below its good contour minus collar there, clear of the
selected collar of the band before, is placed on the terminal isolation. -/
theorem terminal_place_of_below {Tag' : Type} {C' : PacketCore Tag' F n b} {D : PacketData C'}
    {V : PacketPathSupply C' D} {p : Fin m} {last : p.val + 1 = m} {ell : Space m} {e : ℝ}
    {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G e} (I : TerminalIsolation G e last earlier)
    (sign : Bool) (j : Fin m) (hj : j ≤ p) {z : ℂ} (roomN : z ∈ (I.narrowing.geometry.room sign j).domain)
    (below : signedHeight sign z < (I.narrowing.geometry.room sign j).good z.re -
      (I.narrowing.geometry.room sign j).collarWidth z.re)
    (clear : ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) :
    TerminalPlace I sign j z := by
  set N := I.narrowing.geometry
  have pastN : N.commonStart < z.re := N.commonStart_lt_of_mem_room roomN
  have hstN : (N.room sign j).start < z.re := by rw [N.common_start]; exact pastN
  have hcwN := (N.room sign j).collar_positive z.re hstN
  obtain ⟨terminal, lastGood⟩ := mem_terminal_of_band N sign j p hj roomN (fun _ => below.le)
    (fun heq => by subst heq; linarith)
  have roomNext : z ∈ (I.next.test.geometry.room sign j).domain := I.narrowing.domains sign j roomN
  have pastNext : I.next.test.geometry.commonStart < z.re := I.next.test.geometry.commonStart_lt_of_mem_room roomNext
  refine ⟨⟨terminal, lastGood⟩, roomNext, fun hlt => ?_, I.narrowing.coupled_subset sign terminal.1, clear⟩
  have hstNext : (I.next.test.geometry.room sign j).start < z.re := by
    rw [I.next.test.geometry.common_start]; exact pastNext
  rw [← I.narrowing.inner_joins sign j z.re hlt hstN hstNext,
    ← (I.narrowing.inner_rooms sign j z.re hlt hstN hstNext).1]
  exact below.le

variable {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- At a usable target point of a band of the response with a small error of the member, the clauses of the source for
a terminal isolation of the derivative packet of a word together with the placement of the point give the clauses of
the supplies: half the angle over the rate, the error of the member, the band logarithms of the band, the raw of the
selected test at the prefix `μ` and the zero-prefix raw of the member as jets at the lift and input of the member, the
window, and the scales of the band. No position against the member's fringe is used.
Source: `03-separation.tex:44–50,78–86,106–112`; `04-calculus.tex:356–402,494–537`. -/
theorem CoreConfiguration.supplyClauses_of_placed (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (word : List (ComplexDerivativeSlot (n + k))) {i₀ : c.ι} {sign : Bool} {j : Fin m} {z : ℂ}
    {μ : Space j.val}
    {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix (Dc.data word).pathSupply p ell} {a : ℝ}
    {last : p.val + 1 = m} {e : EarlierTerminalZero G a} (I : TerminalIsolation G a last e)
    (usable : z ∈ usablePacketBand (c.O.family.test i₀) sign j)
    (target : ForwardTarget c.A far i₀ z)
    (errO : (c.O.family.test i₀).geometry.error.value z.re ≤ 1 / 10)
    (src : SourcePointClauses (c.O.family.test i₀) (c.O.evaluation i₀) I sign j z μ) :
    2 * (I.narrowing.geometry.epsilon j / I.next.test.path.rate j z.re) ≤
        (c.O.family.test i₀).geometry.epsilon j / (c.O.family.test i₀).path.rate j z.re ∧
      (c.O.family.test i₀).geometry.error.value z.re < 1 ∧
      (∀ l : Fin m, ((c.O.family.test i₀).geometry.determination sign j).logarithm l z =
        (I.next.test.geometry.determination sign j).logarithm l z) ∧
      ((I.next.evaluation ()).raw sign ⟨j.castSucc, μ⟩).jet [] z =
        germJet ((Dc.packet word).raw sign ⟨j.castSucc, μ⟩) ((c.O.evaluation i₀).lift sign j)
          ((c.O.family.test i₀).input z) [] ∧
      ((c.O.evaluation i₀).raw sign ⟨j.castSucc, 0⟩).jet word z =
        germJet (C.raw sign ⟨j.castSucc, 0⟩) ((c.O.evaluation i₀).lift sign j) ((c.O.family.test i₀).input z) word ∧
      (∀ l : Fin m, (I.next.test.geometry.determination sign j).scale l z =
        ((c.O.family.test i₀).geometry.determination sign j).scale l z) := by
  obtain ⟨roomN, angle, errN, inputZ, hrate, lifts, window, domainX, clear⟩ := src
  set O := c.O.family.test i₀ with hO
  set X := I.next.test with hX
  have roomX := I.narrowing.domains sign j roomN
  have hstart : O.geometry.commonStart < z.re := O.geometry.commonStart_lt_of_mem_room usable.1
  have hst : ∀ l : Fin m, (O.geometry.room sign l).start < z.re := fun l => by
    rw [O.geometry.common_start]
    exact hstart
  have hlog := Dc.logarithm word
  have liftE : ∀ l, (c.O.evaluation i₀).lift sign l = (I.next.evaluation ()).lift sign l := fun l => by rw [lifts]
  have sameLog : ∀ (l : Fin m) (v : ℂ), X.input v = O.input v → v ∈ (O.geometry.room sign l).domain →
      v ∈ (X.geometry.room sign l).domain → ∀ l' : Fin m,
      (O.geometry.determination sign l).logarithm l' v = (X.geometry.determination sign l).logarithm l' v :=
    fun l v input hv hv' l' => logarithm_eq_of_same_input_of_logarithm hlog (c.O.evaluation i₀)
      (I.next.evaluation ()) sign l (liftE l) input.symm hv hv' l'
  have hpos : ∀ l : Fin m, 0 < O.path.rate l z.re := fun l => O.geometry.rates_positive sign l z.re (hst l)
  have angle' : 2 * (I.narrowing.geometry.epsilon j / X.path.rate j z.re) ≤
      O.geometry.epsilon j / O.path.rate j z.re := by
    rw [hrate j, mul_div_assoc', div_le_div_iff_of_pos_right (hpos j)]
    exact angle
  have errO' : O.geometry.error.value z.re < 1 := by linarith [errO]
  have domainO : z ∈ (c.O.evaluation i₀).domain sign ⟨j.castSucc, 0⟩ :=
    (cover _ z target).1 _ _ (.inl ⟨j, 0, rfl, c.labels sign j, usable⟩)
  refine ⟨angle', errO', sameLog j z inputZ usable.1 roomX, ?_, ?_, fun l => ?_⟩
  · rw [evaluation_jet_eq_germJet _ domainX, (I.next.evaluation ()).raw_lift, ← liftE j, inputZ]
  · rw [evaluation_jet_eq_germJet _ domainO, (c.O.evaluation i₀).raw_lift]
  · unfold BandDetermination.scale
    rw [sameLog j z inputZ usable.1 roomX l]

#print axioms terminal_place_of_below
#print axioms CoreConfiguration.supplyClauses_of_placed

end Hilbert16.CleanRoom
