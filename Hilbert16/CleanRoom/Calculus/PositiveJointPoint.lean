import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.KeptRoomPoints
import Hilbert16.CleanRoom.Calculus.PositiveCaseRooms
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivTransfer
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositivePointAbove
import Hilbert16.CleanRoom.Calculus.PositiveReadPlace
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FlagContours.Slice
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # The leaves placed at one point of a member, read through one certified test

At a point `z` of band `j` of a member, one certified test `T` carries the input, the lifts, the rates and the reference
logarithms of the member at the point, the point in its room of the band and a small error there, and, above the
member's room of the band before, the member's side point above the lower edge of `T`'s room there with the member's
input (`CertifiedPointAt`). A terminal isolation of a leaf is read through `T` when its next test runs on `T`'s path
with the lifts of the member, its terminal coupled domain in the window, its rooms of bands `j` and `j - 1` inside
`T`'s, the point past its starts with a small narrowing error, and the point in the raw domains of both bands where
it lies in their rooms (`LeafAt`).
Case A, the point above the good contour plus collar of band `j - 1` of the next test (or `j = 0`): the clauses of the
source at band `j` and the placement (`CoreConfiguration.placed_of_above`). Case B, the point at or below the good
contour plus collar of band `j - 1` of the next test of a leaf of a first set: it lies in the member's fringe of band
`j - 1` (`CoreConfiguration.fringe_of_below`), and every leaf of a second set with a quarter of the first angle there
is placed at band `j - 1` (`CoreConfiguration.placed_of_quarter`).
Source: `03-separation.tex:44–50,78–112,244–251,1065–1147,1211–1299,1409–1427`; `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
  Hilbert16.CleanRoom.KeptRoomPoints

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Clauses

variable {C : PacketCore Tag F n b}

/-- The clauses of a certified test `T` at a point `z` of band `j` of a member `O` with lifts `lift`: the input of the
member at the point, these lifts, its rates and its reference logarithms there, the point in the test's room of the
band, a geometry error at most `1 / 10` at the point, and, when the point lies above the member's room of the band
before it, the member's side point there above the lower edge of the test's room of that band, with the input of the
member. -/
def CertifiedPointAt {R R₀ : PacketRequest m n k b} (O : PacketTest F n b R) (lift : Bool → Fin m → Tag)
    (T : PacketTest F n b R₀) (ET : PacketEvaluation C T) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  T.input z = O.input z ∧ ET.lift = lift ∧ (∀ l : Fin m, T.path.rate l z.re = O.path.rate l z.re) ∧
    (∀ l : Fin m, T.path.referenceLog l z.re = O.path.referenceLog l z.re) ∧ z ∈ (T.geometry.room sign j).domain ∧
    T.geometry.error.value z.re ≤ 1 / 10 ∧
    ∀ hj : 0 < j.val, (O.geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z →
      (T.geometry.room sign ⟨j.val - 1, by omega⟩).lower z.re < (O.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re ∧
        T.input (sidePointBefore O sign j hj z) = O.input (sidePointBefore O sign j hj z)

/-- The clause of the side point of a certified test, at the band `i` before `j`. -/
theorem CertifiedPointAt.side_clause {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R}
    {lift : Bool → Fin m → Tag} {T : PacketTest F n b R₀} {ET : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {z : ℂ} (h : CertifiedPointAt O lift T ET sign j z) {i : Fin m} (hij : i.val + 1 = j.val)
    (hup : (O.geometry.room sign i).upper z.re ≤ signedHeight sign z) :
    (T.geometry.room sign i).lower z.re < (O.geometry.room sign i).side z.re ∧
      T.input (atHeight sign z.re ((O.geometry.room sign i).side z.re)) =
        O.input (atHeight sign z.re ((O.geometry.room sign i).side z.re)) := by
  have hj0 : 0 < j.val := by omega
  have hidx : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by show j.val - 1 = i.val; omega)
  have key := h.2.2.2.2.2.2 hj0
  unfold sidePointBefore at key
  simp only [hidx] at key
  exact key hup

/-- The level readiness of a path at a time passes to a path with the same reference logarithms and rates there. -/
theorem rateGapLevelThreshold_ready_of_at {P Q : FreePath F} {u q : ℝ} (logs : ∀ l, P.referenceLog l u = Q.referenceLog l u)
    (rates : ∀ l, P.rate l u = Q.rate l u) (h : (rateGapLevelThreshold m q).Ready P u) : (rateGapLevelThreshold m q).Ready Q u := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  have key : d.eval Q u = d.eval P u := by
    rcases rateGap_of_mem_allRateGapExpressions hd with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨a, c, -, rfl⟩ | ⟨a, c, -, rfl⟩ <;>
      simp only [RateExpression.eval, logs, rates]
  show q ≤ d.eval Q u
  rw [key]
  exact h _ he

end Clauses

section Leaves

variable {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'} {p : Fin m} {ell : Space m}
  {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m} {e : EarlierTerminalZero G a}

/-- The next test and the narrowing of a terminal isolation keep a test `T` at a point `z` of band `j`: the rooms of the
next test at bands `j` and `j - 1` inside those of `T` on the vertical line of the point, and the point past the common starts of the next test and the
narrowing. -/
def KeepsAt (I : TerminalIsolation G a last e) {R₀ : PacketRequest m n k b} (T : PacketTest F n b R₀) (sign : Bool)
    (j : Fin m) (z : ℂ) : Prop :=
  (∀ l : Fin m, l = j ∨ l.val + 1 = j.val → ∀ h : ℝ, atHeight sign z.re h ∈ (I.next.test.geometry.room sign l).domain →
    atHeight sign z.re h ∈ (T.geometry.room sign l).domain) ∧
  I.next.test.geometry.commonStart < z.re ∧ I.narrowing.geometry.commonStart < z.re

/-- Below the good contour plus collar of an earlier band a point lies below the side of every later band. -/
theorem good_collar_lt_side_of_lt {P : FreePath F} (Gm : AngularGeometry P) (sign : Bool) {i q : Fin m} (hiq : i < q)
    {u : ℝ} (hst : Gm.commonStart < u) :
    (Gm.room sign i).good u + (Gm.room sign i).collarWidth u < (Gm.room sign q).side u := by
  obtain ⟨d, hd⟩ : ∃ d, q.val = i.val + 1 + d := ⟨q.val - i.val - 1, by have := Fin.lt_def.mp hiq; omega⟩
  induction d generalizing i with
  | zero =>
    have hnext : i.val + 1 < m := by have := q.isLt; omega
    have hidx : (⟨i.val + 1, hnext⟩ : Fin m) = q := Fin.ext (by simp only; omega)
    have hnest := Gm.contours_nested sign i hnext u hst
    rw [hidx] at hnest
    have hsti : (Gm.room sign i).start < u := by rw [Gm.common_start]; exact hst
    have hstq : (Gm.room sign q).start < u := by rw [Gm.common_start]; exact hst
    have ordi := (Gm.room sign i).ordered u hsti
    have ordq := (Gm.room sign q).ordered u hstq
    have swi := (Gm.room sign i).side_positive u hsti
    have cwq := (Gm.room sign q).collar_positive u hstq
    have swq := (Gm.room sign q).side_positive u hstq
    linarith [ordi.2.1, ordq.2.1]
  | succ d ih =>
    have hnext : i.val + 1 < m := by have := q.isLt; omega
    have hi'q : (⟨i.val + 1, hnext⟩ : Fin m) < q := Fin.lt_def.mpr (by simp only; omega)
    have h' := ih hi'q (by simp only; omega)
    have hnest := Gm.contours_nested sign i hnext u hst
    have hsti : (Gm.room sign i).start < u := by rw [Gm.common_start]; exact hst
    have hsti' : (Gm.room sign ⟨i.val + 1, hnext⟩).start < u := by rw [Gm.common_start]; exact hst
    have ordi := (Gm.room sign i).ordered u hsti
    have swi := (Gm.room sign i).side_positive u hsti
    have cwi' := (Gm.room sign ⟨i.val + 1, hnext⟩).collar_positive u hsti'
    linarith [ordi.2.1]

/-- A point of a room of the narrowing of a terminal isolation strictly below its good contour, at a band at most the
last, lies below the side of that band of the next test. -/
theorem terminal_belowSide_of_narrowing (I : TerminalIsolation G a last e) {sign : Bool} {j : Fin m} (hjp : j ≤ p)
    {z : ℂ} (hz : z ∈ (I.narrowing.geometry.room sign j).domain)
    (below : signedHeight sign z < (I.narrowing.geometry.room sign j).good z.re) :
    z ∈ (I.next.test.geometry.room sign j).belowSide := by
  have hzX : z ∈ (I.next.test.geometry.room sign j).domain := I.narrowing.domains sign j hz
  refine ⟨hzX, ?_⟩
  have hstN : (I.narrowing.geometry.room sign j).start < z.re := hz.1
  have hstX : (I.next.test.geometry.room sign j).start < z.re := hzX.1
  have ordN := (I.narrowing.geometry.room sign j).ordered z.re hstN
  have cwN := (I.narrowing.geometry.room sign j).collar_positive z.re hstN
  have swN := (I.narrowing.geometry.room sign j).side_positive z.re hstN
  rcases lt_or_eq_of_le hjp with hlt | heq
  · have hg := I.narrowing.inner_joins sign j z.re hlt hstN hstX
    have ordX := (I.next.test.geometry.room sign j).ordered z.re hstX
    have cwX := (I.next.test.geometry.room sign j).collar_positive z.re hstX
    have swX := (I.next.test.geometry.room sign j).side_positive z.re hstX
    rw [hg] at below
    linarith [ordX.2.1]
  · rw [heq] at hz below ordN cwN swN ⊢
    have hcN : z ∈ coupledDomain I.narrowing.geometry sign p :=
      ⟨p, le_rfl, hz, by rw [if_neg (lt_irrefl p)]; linarith [ordN.2.1]⟩
    obtain ⟨j', hj', hzj', hcond⟩ := I.narrowing.coupled_subset sign hcN
    by_cases hlt' : j' < p
    · rw [if_pos hlt'] at hcond
      have hstX' := I.next.test.geometry.commonStart_lt_of_mem_room hzj'
      have key := good_collar_lt_side_of_lt I.next.test.geometry sign hlt' hstX'
      linarith
    · rw [if_neg hlt'] at hcond
      exact hcond.le


/-- A terminal isolation read through a test `T` at a point `z` of band `j` with lifts `lift`: the next test on `T`'s
path with these lifts, the terminal coupled domain in the window of the next test, `T` kept at the point, the narrowing
error at most `1 / 10` there, and the point in the raw domain of the next test at the prefix of the leaf at bands `j`
and `j - 1` where it lies in the next test's room. -/
def LeafAt (I : TerminalIsolation G a last e) {R₀ : PacketRequest m n k b} (T : PacketTest F n b R₀)
    (lift : Bool → Fin m → Tag) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  SamePacketPath T I.next.test ∧ (I.next.evaluation ()).lift = lift ∧
  (∀ v ∈ terminalCoupledDomain I.narrowing.geometry sign p,
    I.next.test.InWindow I.next.coupled.bounds.threshold v.re) ∧
  KeepsAt I T sign j z ∧ I.narrowing.geometry.error.value z.re ≤ 1 / 10 ∧
  ∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → z ∈ (I.next.test.geometry.room sign l).belowSide →
    z ∈ (I.next.evaluation ()).domain sign ⟨l.castSucc, prefixCoefficients ell l⟩

end Leaves

/-- Band `0`, case A: a point of the first band of a member at or below its good contour, at a nonnegative height, in
the room of a test `T` with the member's band logarithm there, lies in the narrowing's room of that band strictly
below its good contour when the next test's room lies in `T`'s with `T`'s band logarithm and the narrowing is at least
twice as vertical as the member. -/
theorem source_room_of_root {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'}
    {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m}
    {e : EarlierTerminalZero G a} (I : TerminalIsolation G a last e) {P P' : FreePath F} (O : AngularGeometry P)
    (T : AngularGeometry P') {sign : Bool} {j : Fin m} (hj0 : j.val = 0) {z : ℂ}
    (hzO : z ∈ (O.room sign j).domain) (belowO : signedHeight sign z ≤ (O.room sign j).good z.re)
    (h0 : 0 ≤ signedHeight sign z) (hzT : z ∈ (T.room sign j).domain)
    (sameZ : (O.determination sign j).logarithm j z = (T.determination sign j).logarithm j z)
    (roomX : ∀ h : ℝ, atHeight sign z.re h ∈ (I.next.test.geometry.room sign j).domain →
      atHeight sign z.re h ∈ (T.room sign j).domain)
    (logsX : ∀ v, v ∈ (I.next.test.geometry.room sign j).domain → v ∈ (T.room sign j).domain →
      (I.next.test.geometry.determination sign j).logarithm j v = (T.determination sign j).logarithm j v)
    (rate : I.next.test.path.rate j z.re = P.rate j z.re) (startN : I.narrowing.geometry.commonStart < z.re)
    (angleN : 2 * I.narrowing.geometry.epsilon j ≤ O.epsilon j)
    (errO : O.error.value z.re < 1) (errT : T.error.value z.re < 1) :
    z ∈ (I.narrowing.geometry.room sign j).domain ∧
      signedHeight sign z < (I.narrowing.geometry.room sign j).good z.re := by
  set N := I.narrowing.geometry with hN
  have hz : atHeight sign z.re (signedHeight sign z) = z := FlagContours.atHeight_signedHeight sign z
  have hstNj : (N.room sign j).start < z.re := by rw [N.common_start]; exact startN
  have gN := ec_good_height_mem_band (N.room sign j) hstNj
  have gX : atHeight sign z.re ((N.room sign j).good z.re) ∈ (I.next.test.geometry.room sign j).domain :=
    I.narrowing.domains sign j gN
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
  have hray := N.root_ray j hj0 sign z.re hstNj
  have hlow0 : (N.room sign j).lower z.re < 0 := by
    have h' := hray.2.1
    simpa [signedHeight] using h'
  have ord := (N.room sign j).ordered z.re hstNj
  have cw := (N.room sign j).collar_positive z.re hstNj
  have sw := (N.room sign j).side_positive z.re hstNj
  exact ⟨⟨hstNj, by linarith, by linarith [ord.2.1, ord.2.2]⟩, up⟩

variable {C : PacketCore Tag F n b} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b} {hm : 0 < m}

/-- Case A at one point: the clauses of the source at band `j` and the placement of a point of band `j` of a member,
inside its contours, for a leaf read through a certified test whose next test is at least twice as vertical as the
member at band `j`, when the point lies above the next test's good contour plus collar of band `j - 1`. -/
theorem CoreConfiguration.placed_of_above (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {i₀ : c.ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (inside : InsidePoint c.O far (i₀, sign, j) z)
    (errA : (c.A.test i₀).geometry.error.value z.re ≤ 1 / 10)
    (errOr : (c.O.family.test i₀).geometry.error.value z.re ≤ 1 / 10)
    {C₁ : PacketCore Tag F n b} (hC₁ : C₁.logarithm = C.logarithm) {R₁ : PacketRequest m n k b}
    {Tt : PacketTest F n b R₁} {ET : PacketEvaluation C₁ Tt}
    (cert : CertifiedPointAt (c.A.test i₀) (c.seed i₀).lift Tt ET sign j z)
    {w : List (ComplexDerivativeSlot (n + k))} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix (Dc.data w).pathSupply p ell} {a : ℝ} {last : p.val + 1 = m}
    {e : EarlierTerminalZero G a} (I : TerminalIsolation G a last e) (hjp : j ≤ p)
    (leaf : LeafAt I Tt (c.seed i₀).lift sign j z)
    (angleJ : 2 * I.narrowing.geometry.epsilon j ≤ (c.A.test i₀).geometry.epsilon j)
    (above : ∀ hj0 : 0 < j.val, (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).good z.re +
      (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re < signedHeight sign z) :
    SourcePointClauses (c.O.family.test i₀) (c.O.evaluation i₀) I sign j z (prefixCoefficients ell j) ∧
      TerminalPlace I sign j z := by
  set Oa := c.A.test i₀ with hOa
  set Ro := c.O.family.test i₀ with hOr
  obtain ⟨inputT, liftT, ratesT, -, hzT, errT, -⟩ := cert
  obtain ⟨path, liftX, window, ⟨roomsX, startX, startN⟩, errN, rawDom⟩ := leaf
  have usable := inside.1
  have outside := inside.2.1
  have h0 := inside.2.2.2
  have hzOr : z ∈ (Ro.geometry.room sign j).domain := usable.1
  have hzOa : z ∈ (Oa.geometry.room sign j).domain := c.O.domain_subset i₀ sign j hzOr
  have hstOr : (Ro.geometry.room sign j).start < z.re := hzOr.1
  have hstOa : (Oa.geometry.room sign j).start < z.re := hzOa.1
  have belowOr : signedHeight sign z ≤ (Ro.geometry.room sign j).good z.re := by
    have := le_good_sub_of_not_fringe Ro usable outside
    have hcw := (Ro.geometry.room sign j).collar_positive z.re hstOr
    linarith
  have belowO : signedHeight sign z ≤ (Oa.geometry.room sign j).good z.re := by
    rw [← c.keeps.2 i₀ sign j z.re hstOr hstOa]
    exact belowOr
  have hlogX : (Dc.packet w).logarithm = C₁.logarithm := (Dc.logarithm w).trans hC₁.symm
  have logsTX : ∀ (l : Fin m) (v : ℂ), v ∈ (Tt.geometry.room sign l).domain →
      v ∈ (I.next.test.geometry.room sign l).domain →
      (Tt.geometry.determination sign l).logarithm l v = (I.next.test.geometry.determination sign l).logarithm l v :=
    fun l v hv hv' => logarithm_eq_of_flags hlogX ET.flag (I.next.evaluation ()).flag sign l
      (by show ET.lift sign l = (I.next.evaluation ()).lift sign l; rw [liftT, liftX])
      (input_eq_of_samePacketPath path v) hv hv' l
  have logsOT : ∀ (l : Fin m), z ∈ (Oa.geometry.room sign l).domain → z ∈ (Tt.geometry.room sign l).domain →
      (Oa.geometry.determination sign l).logarithm l z = (Tt.geometry.determination sign l).logarithm l z :=
    fun l hv hv' => logarithm_eq_of_flags hC₁ (c.seed i₀) ET.flag sign l
      (by show (c.seed i₀).lift sign l = ET.lift sign l; rw [liftT]) inputT.symm hv hv' l
  have rateX : I.next.test.path.rate j z.re = Oa.path.rate j z.re :=
    (rate_eq_of_samePacketPath path j _).symm.trans (ratesT j)
  have hjroom := roomsX j (Or.inl rfl)
  have errOlt : Oa.geometry.error.value z.re < 1 := by linarith
  have errTlt : Tt.geometry.error.value z.re < 1 := by linarith
  have rooms : z ∈ (I.narrowing.geometry.room sign j).domain ∧
      signedHeight sign z < (I.narrowing.geometry.room sign j).good z.re ∧
      ∀ hj0 : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar := by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hj0
    · have r := source_room_of_root I Oa.geometry Tt.geometry hj0 hzOa belowO h0 hzT (logsOT j hzOa hzT) hjroom
        (fun v hv hv' => (logsTX j v hv' hv).symm) rateX startN angleJ errOlt errTlt
      exact ⟨r.1, r.2, fun h => by omega⟩
    · obtain ⟨roomN, belowN, clear⟩ := source_room_of_above I Oa.geometry Tt.geometry hjp hj0 hzOa belowO h0 hzT
        (logsOT j hzOa hzT) hjroom (fun v hv hv' => (logsTX j v hv' hv).symm) rateX startX startN angleJ errOlt
        errTlt (above hj0)
      exact ⟨roomN, belowN, fun _ => clear⟩
  obtain ⟨roomN, belowN, clear⟩ := rooms
  have hzX : z ∈ (I.next.test.geometry.room sign j).domain := I.narrowing.domains sign j roomN
  have rateOr : ∀ l : Fin m, Oa.path.rate l z.re = Ro.path.rate l z.re := fun l =>
    rate_eq_of_sameInputs (c.O.same_inputs i₀) l _
  have hΛ : 0 < Ro.path.rate j z.re := Ro.geometry.rates_positive sign j z.re hstOr
  have angle : 2 * (I.narrowing.geometry.epsilon j / I.next.test.path.rate j z.re) ≤
      Ro.geometry.epsilon j / Ro.path.rate j z.re := by
    rw [rateX, rateOr j, c.keeps.1 i₀ j, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right angleJ hΛ.le
  have sameLogN : (Ro.geometry.determination sign j).logarithm j z =
      (I.next.test.geometry.determination sign j).logarithm j z :=
    (c.O.family_logarithm i₀ sign j z hzOr).trans ((logsOT j hzOa hzT).trans (logsTX j z hzT hzX))
  have place := inside_place_of_side I Ro sign j hjp usable outside roomN angle (by linarith) errN sameLogN clear
  refine ⟨⟨roomN, by rw [c.keeps.1 i₀ j]; exact angleJ, errN,
    (input_eq_of_samePacketPath path z).symm.trans (inputT.trans (input_eq_of_sameInputs (c.O.same_inputs i₀) z)),
    fun l => (rate_eq_of_samePacketPath path l _).symm.trans ((ratesT l).trans (rateOr l)),
    liftX.trans (funext fun s => funext fun l => (c.O.lifts i₀ s l).symm), window,
    rawDom j (Or.inl rfl) (terminal_belowSide_of_narrowing I hjp roomN belowN), clear⟩, place⟩

/-- Case B at one point: a point of band `j = i + 1` of a member, inside its contours, read through a certified test,
at or below the good contour plus collar of band `i` of the next test of a leaf read through that test, lies in the
member's fringe of band `i`, when the rates times the cosines at the side of band `i` of the member and at the sides of
the test up to band `i` are at most half the narrowing's angles. -/
theorem CoreConfiguration.fringe_of_below (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {i₀ : c.ι} {sign : Bool} {i j : Fin m}
    (hij : i.val + 1 = j.val) {z : ℂ}
    (inside : InsidePoint c.O far (i₀, sign, j) z)
    (errA : (c.A.test i₀).geometry.error.value z.re ≤ 1 / 10)
    {C₁ : PacketCore Tag F n b} (hC₁ : C₁.logarithm = C.logarithm) {R₁ : PacketRequest m n k b}
    {Tt : PacketTest F n b R₁} {ET : PacketEvaluation C₁ Tt}
    (cert : CertifiedPointAt (c.A.test i₀) (c.seed i₀).lift Tt ET sign j z)
    {w : List (ComplexDerivativeSlot (n + k))} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix (Dc.data w).pathSupply p ell} {a : ℝ} {last : p.val + 1 = m}
    {e : EarlierTerminalZero G a} (I : TerminalIsolation G a last e) (hip : i < p)
    (leaf : LeafAt I Tt (c.seed i₀).lift sign j z)
    (belowX : signedHeight sign z ≤ (I.next.test.geometry.room sign i).good z.re +
      (I.next.test.geometry.room sign i).collarWidth z.re)
    (cosO : (c.A.test i₀).path.rate i z.re * Real.cos (lateralSign sign *
      (((c.A.test i₀).geometry.determination sign i).logarithm i
        (atHeight sign z.re (((c.A.test i₀).geometry.room sign i).side z.re))).im) ≤
        I.narrowing.geometry.epsilon i / 2)
    (cosT : ∀ l : Fin m, l ≤ i → Tt.path.rate l z.re * Real.cos (lateralSign sign *
      ((Tt.geometry.determination sign l).logarithm l (atHeight sign z.re ((Tt.geometry.room sign l).side z.re))).im) ≤
        I.narrowing.geometry.epsilon l / 2) :
    z ∈ ((c.O.family.test i₀).geometry.room sign i).fringe := by
  set Oa := c.A.test i₀ with hOa
  set Ro := c.O.family.test i₀ with hOr
  set N := I.narrowing.geometry with hN
  have clauseT := cert.side_clause hij
  obtain ⟨inputT, liftT, ratesT, -, hzT, errT, -⟩ := cert
  obtain ⟨path, liftX, -, ⟨roomsX, startX, startN⟩, errN, -⟩ := leaf
  have hzOr : z ∈ (Ro.geometry.room sign j).domain := inside.1.1
  have hzOa : z ∈ (Oa.geometry.room sign j).domain := c.O.domain_subset i₀ sign j hzOr
  have hstOa : Oa.geometry.commonStart < z.re := Oa.geometry.commonStart_lt_of_mem_room hzOa
  have hstOr : Ro.geometry.commonStart < z.re := Ro.geometry.commonStart_lt_of_mem_room hzOr
  have hstOai : (Oa.geometry.room sign i).start < z.re := by rw [Oa.geometry.common_start]; exact hstOa
  have hstOri : (Ro.geometry.room sign i).start < z.re := by rw [Ro.geometry.common_start]; exact hstOr
  have hlogX : (Dc.packet w).logarithm = C₁.logarithm := (Dc.logarithm w).trans hC₁.symm
  have logsTX : ∀ (l : Fin m) (v : ℂ), v ∈ (Tt.geometry.room sign l).domain →
      v ∈ (I.next.test.geometry.room sign l).domain →
      (Tt.geometry.determination sign l).logarithm l v = (I.next.test.geometry.determination sign l).logarithm l v :=
    fun l v hv hv' => logarithm_eq_of_flags hlogX ET.flag (I.next.evaluation ()).flag sign l
      (by show ET.lift sign l = (I.next.evaluation ()).lift sign l; rw [liftT, liftX])
      (input_eq_of_samePacketPath path v) hv hv' l
  have logsTN : ∀ (l : Fin m) (v : ℂ), v ∈ (Tt.geometry.room sign l).domain → v ∈ (N.room sign l).domain →
      (Tt.geometry.determination sign l).logarithm l v = (N.determination sign l).logarithm l v := by
    intro l v hv hv'
    rw [hN, I.narrowing.logarithms sign l]
    exact logsTX l v hv (I.narrowing.domains sign l hv')
  have roomN : ∀ h : ℝ, atHeight sign z.re h ∈ (N.room sign i).domain →
      atHeight sign z.re h ∈ (Tt.geometry.room sign i).domain :=
    fun h hh => roomsX i (Or.inr hij) h (I.narrowing.domains sign i hh)
  have logsOz : z ∈ (Oa.geometry.room sign i).domain → z ∈ (Tt.geometry.room sign i).domain →
      (Oa.geometry.determination sign i).logarithm i z = (Tt.geometry.determination sign i).logarithm i z :=
    fun hv hv' => logarithm_eq_of_flags hC₁ (c.seed i₀) ET.flag sign i
      (by show (c.seed i₀).lift sign i = ET.lift sign i; rw [liftT]) inputT.symm hv hv' i
  have sideClause : (Oa.geometry.room sign i).upper z.re ≤ signedHeight sign z →
      (Tt.geometry.room sign i).lower z.re < (Oa.geometry.room sign i).side z.re ∧
      (atHeight sign z.re ((Oa.geometry.room sign i).side z.re) ∈ (Tt.geometry.room sign i).domain →
        (Oa.geometry.determination sign i).logarithm i (atHeight sign z.re ((Oa.geometry.room sign i).side z.re)) =
          (Tt.geometry.determination sign i).logarithm i
            (atHeight sign z.re ((Oa.geometry.room sign i).side z.re))) := fun hup => by
    obtain ⟨lowT, inputW⟩ := clauseT hup
    refine ⟨lowT, fun hw => logarithm_eq_of_flags hC₁ (c.seed i₀) ET.flag sign i
      (by show (c.seed i₀).lift sign i = ET.lift sign i; rw [liftT]) inputW.symm
      (ec_side_height_mem_band _ hstOai) hw i⟩
  have rateN : ∀ l : Fin m, I.next.test.path.rate l z.re = Tt.path.rate l z.re := fun l =>
    (rate_eq_of_samePacketPath path l _).symm
  have hside : signedHeight sign z ≤ (Oa.geometry.room sign i).side z.re := by
    by_contra hlt
    push Not at hlt
    have hcol := collar_below_point_above_side Oa.geometry Tt.geometry N sign hij hzOa hzT startN hlt logsTN roomN
      logsOz sideClause ratesT rateN (by linarith) errT errN cosO cosT
    have hstNi : (N.room sign i).start < z.re := by rw [N.common_start]; exact startN
    have hstXi : (I.next.test.geometry.room sign i).start < z.re := by
      rw [I.next.test.geometry.common_start]; exact startX
    rw [hN, I.narrowing.inner_joins sign i z.re hip hstNi hstXi,
      (I.narrowing.inner_rooms sign i z.re hip hstNi hstXi).1] at hcol
    linarith
  have hj0 : 0 < j.val := by omega
  have hidx : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by show j.val - 1 = i.val; omega)
  have henter := Ro.geometry.entering_boundary sign j hj0 z.re hstOr
  simp only [hidx] at henter
  have ordOr := (Ro.geometry.room sign i).ordered z.re hstOri
  have swOr := (Ro.geometry.room sign i).side_positive z.re hstOri
  have sides := (c.O.contours i₀ sign i z.re hstOri hstOai).2
  have lowJ : (Ro.geometry.room sign j).lower z.re < signedHeight sign z := hzOr.2.1
  have hsideOr : signedHeight sign z ≤ (Ro.geometry.room sign i).side z.re := by rw [sides]; exact hside
  exact ⟨⟨hstOri, by linarith [ordOr.1], by linarith [ordOr.2.2]⟩, by linarith, hsideOr⟩

/-- Case B at one point: a point of band `j = i + 1` of a member, inside its contours, read through a certified test,
at or below the good contour plus collar of band `i` of the next test of a leaf `I` read through that test, is placed at
band `i` on every leaf `I'` read through that test whose narrowing has at most a quarter of `I`'s angle at band `i` and
at most half the member's, when the rates times the cosines at the sides of the test before band `i` are at most half
the angles of `I'`'s narrowing. -/
theorem CoreConfiguration.placed_of_quarter (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {i₀ : c.ι} {sign : Bool} {i j : Fin m}
    (hij : i.val + 1 = j.val) {z : ℂ}
    (inside : InsidePoint c.O far (i₀, sign, j) z)
    {C₁ : PacketCore Tag F n b} (hC₁ : C₁.logarithm = C.logarithm) {R₁ : PacketRequest m n k b}
    {Tt : PacketTest F n b R₁} {ET : PacketEvaluation C₁ Tt}
    (cert : CertifiedPointAt (c.A.test i₀) (c.seed i₀).lift Tt ET sign j z)
    {w₁ : List (ComplexDerivativeSlot (n + k))} {p₁ : Fin m} {ell₁ : Space m}
    {G₁ : SelectedCoupledPrefix (Dc.data w₁).pathSupply p₁ ell₁} {a₁ : ℝ} {last₁ : p₁.val + 1 = m}
    {e₁ : EarlierTerminalZero G₁ a₁} (I : TerminalIsolation G₁ a₁ last₁ e₁) (hip₁ : i < p₁)
    (leafI : LeafAt I Tt (c.seed i₀).lift sign j z)
    {w₂ : List (ComplexDerivativeSlot (n + k))} {p₂ : Fin m} {ell₂ : Space m}
    {G₂ : SelectedCoupledPrefix (Dc.data w₂).pathSupply p₂ ell₂} {a₂ : ℝ} {last₂ : p₂.val + 1 = m}
    {e₂ : EarlierTerminalZero G₂ a₂} (I' : TerminalIsolation G₂ a₂ last₂ e₂) (hip₂ : i < p₂)
    (leaf : LeafAt I' Tt (c.seed i₀).lift sign j z)
    (belowX : signedHeight sign z ≤ (I.next.test.geometry.room sign i).good z.re +
      (I.next.test.geometry.room sign i).collarWidth z.re)
    (angleQ : 4 * I'.narrowing.geometry.epsilon i ≤ I.narrowing.geometry.epsilon i)
    (angleB : 2 * I'.narrowing.geometry.epsilon i ≤ (c.A.test i₀).geometry.epsilon i)
    (cosT : ∀ l : Fin m, l.val + 2 ≤ j.val → Tt.path.rate l z.re * Real.cos (lateralSign sign *
      ((Tt.geometry.determination sign l).logarithm l (atHeight sign z.re ((Tt.geometry.room sign l).side z.re))).im) ≤
        I'.narrowing.geometry.epsilon l / 2) :
    SourcePointClauses (c.O.family.test i₀) (c.O.evaluation i₀) I' sign i z (prefixCoefficients ell₂ i) ∧
      TerminalPlace I' sign i z := by
  set Oa := c.A.test i₀ with hOa
  set Ro := c.O.family.test i₀ with hOr
  set N' := I'.narrowing.geometry with hN'
  obtain ⟨inputT, liftT, ratesT, -, hzT, errT, -⟩ := cert
  obtain ⟨path₁, liftX₁, -, ⟨roomsX₁, startX₁, startN₁⟩, -, -⟩ := leafI
  obtain ⟨path, liftX, window, ⟨roomsX, startX, startN⟩, errN, rawDom⟩ := leaf
  have hzOr : z ∈ (Ro.geometry.room sign j).domain := inside.1.1
  have h0 := inside.2.2.2
  have hstT : Tt.geometry.commonStart < z.re := Tt.geometry.commonStart_lt_of_mem_room hzT
  have hstTi : (Tt.geometry.room sign i).start < z.re := by rw [Tt.geometry.common_start]; exact hstT
  have hlog₁ : (Dc.packet w₁).logarithm = C₁.logarithm := (Dc.logarithm w₁).trans hC₁.symm
  have hlog₂ : (Dc.packet w₂).logarithm = C₁.logarithm := (Dc.logarithm w₂).trans hC₁.symm
  have logsTX₁ : ∀ (l : Fin m) (v : ℂ), v ∈ (Tt.geometry.room sign l).domain →
      v ∈ (I.next.test.geometry.room sign l).domain →
      (Tt.geometry.determination sign l).logarithm l v = (I.next.test.geometry.determination sign l).logarithm l v :=
    fun l v hv hv' => logarithm_eq_of_flags hlog₁ ET.flag (I.next.evaluation ()).flag sign l
      (by show ET.lift sign l = (I.next.evaluation ()).lift sign l; rw [liftT, liftX₁])
      (input_eq_of_samePacketPath path₁ v) hv hv' l
  have logsTX : ∀ (l : Fin m) (v : ℂ), v ∈ (Tt.geometry.room sign l).domain →
      v ∈ (I'.next.test.geometry.room sign l).domain →
      (Tt.geometry.determination sign l).logarithm l v = (I'.next.test.geometry.determination sign l).logarithm l v :=
    fun l v hv hv' => logarithm_eq_of_flags hlog₂ ET.flag (I'.next.evaluation ()).flag sign l
      (by show ET.lift sign l = (I'.next.evaluation ()).lift sign l; rw [liftT, liftX])
      (input_eq_of_samePacketPath path v) hv hv' l
  have logsTN : ∀ (l : Fin m) (v : ℂ), v ∈ (Tt.geometry.room sign l).domain → v ∈ (N'.room sign l).domain →
      (Tt.geometry.determination sign l).logarithm l v = (N'.determination sign l).logarithm l v := by
    intro l v hv hv'
    rw [hN', I'.narrowing.logarithms sign l]
    exact logsTX l v hv (I'.narrowing.domains sign l hv')
  have rateX₁ : I.next.test.path.rate i z.re = Tt.path.rate i z.re := (rate_eq_of_samePacketPath path₁ i _).symm
  have rateX : ∀ l : Fin m, I'.next.test.path.rate l z.re = Tt.path.rate l z.re := fun l =>
    (rate_eq_of_samePacketPath path l _).symm
  have angle : 4 * I'.next.test.geometry.epsilon i ≤ I.next.test.geometry.epsilon i := by
    rw [← I'.narrowing.inner_epsilon i hip₂, ← I.narrowing.inner_epsilon i hip₁]
    exact angleQ
  have lower : ∀ hl0 : 0 < i.val, (I'.next.test.geometry.room sign ⟨i.val - 1, by omega⟩).good z.re +
      (I'.next.test.geometry.room sign ⟨i.val - 1, by omega⟩).collarWidth z.re < signedHeight sign z := by
    intro hl0
    set l : Fin m := ⟨i.val - 1, by omega⟩ with hl
    have hlj : l.val + 2 = j.val := by simp only [hl]; omega
    have hlp : l < p₂ := Fin.lt_def.mpr (by have := Fin.lt_def.mp hip₂; simp only [hl]; omega)
    have hcol := collar_two_below_point Tt.geometry N' sign hlj hzT startN logsTN rateX errT errN
      (fun l' hl' => cosT l' (by have := Fin.le_def.mp hl'; omega))
    have hstNl : (N'.room sign l).start < z.re := by rw [N'.common_start]; exact startN
    have hstXl : (I'.next.test.geometry.room sign l).start < z.re := by
      rw [I'.next.test.geometry.common_start]; exact startX
    rw [hN', I'.narrowing.inner_joins sign l z.re hlp hstNl hstXl,
      (I'.narrowing.inner_rooms sign l z.re hlp hstNl hstXl).1] at hcol
    exact hcol
  obtain ⟨roomN, belowN, clear⟩ := source_room_of_quarter I I' Tt.geometry hip₂ belowX hstTi startX₁ startX startN
    (roomsX₁ i (Or.inr hij)) (roomsX i (Or.inr hij)) (fun v hv hv' => (logsTX₁ i v hv' hv).symm)
    (fun v hv hv' => (logsTX i v hv' hv).symm) rateX₁ (rateX i) errT angle lower (fun h => h0)
  have place := terminal_place_of_below I' sign i hip₂.le roomN belowN clear
  have hzX : z ∈ (I'.next.test.geometry.room sign i).domain := I'.narrowing.domains sign i roomN
  have rateOr : ∀ l : Fin m, Oa.path.rate l z.re = Ro.path.rate l z.re := fun l =>
    rate_eq_of_sameInputs (c.O.same_inputs i₀) l _
  refine ⟨⟨roomN, by rw [c.keeps.1 i₀ i]; exact angleB, errN,
    (input_eq_of_samePacketPath path z).symm.trans (inputT.trans (input_eq_of_sameInputs (c.O.same_inputs i₀) z)),
    fun l => (rate_eq_of_samePacketPath path l _).symm.trans ((ratesT l).trans (rateOr l)),
    liftX.trans (funext fun s => funext fun l => (c.O.lifts i₀ s l).symm), window,
    rawDom i (Or.inr hij) (terminal_belowSide_of_narrowing I' hip₂.le roomN
      (by linarith [(I'.narrowing.geometry.room sign i).collar_positive z.re roomN.1])), clear⟩, place⟩

#print axioms CertifiedPointAt.side_clause
#print axioms rateGapLevelThreshold_ready_of_at
#print axioms source_room_of_root
#print axioms CoreConfiguration.placed_of_above
#print axioms CoreConfiguration.fringe_of_below
#print axioms CoreConfiguration.placed_of_quarter

end Hilbert16.CleanRoom
