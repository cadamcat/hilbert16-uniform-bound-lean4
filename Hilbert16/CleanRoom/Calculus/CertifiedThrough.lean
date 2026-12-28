import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.SuccessorFamilies
/-! # A certified family through points of members

A packet datum is certified through points when one joinless request, an order and a side bound are fixed before the
requests; for every later request and carried family in its angular rooms, controls and one threshold list
are fixed before the points; then for every wanted distance, along any sequence of members with points of one band
eventually a fixed distance past the cuts of the members (one width fixed before the requests and twice the wanted
distance) and
far out at every rate and gap level, one certified family of selected histories of the datum within the controls,
anchored at its working anchors, runs along a subsequence with working anchors the wanted distance behind the points. Its tests have the complex inputs and the rates of the members at the points, the given lifts of the members, the points in
their rooms of the band, and small geometry errors at the points. When a point lies above the room of the band before it of
its member, the side point of the member there lies above the lower edge of the test's room of that band, with the
input of the member. These are the data from which a later geometry along the family keeps the points
(`KeptRoomPoints.mem_room_of_source`).
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,244–251,1128–1147,1211–1299,1335–1392`;
`04-calculus.tex:34–77,695–817`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The side point of a test at the band before a band `j > 0`, on the vertical line of a point. -/
def sidePointBefore {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (j : Fin m) (hj : 0 < j.val)
    (z : ℂ) : ℂ :=
  atHeight sign z.re ((T.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re)

/-- The clauses of a certified test at a point `z` of band `j` of a member `O` with lifts `lift`: the input of the
member at the point, these lifts, its rates and its reference logarithms there, the point in the test's room of the band, a
geometry error at most `1 / 10` at the point, and, when the
point lies above the member's room of the band before it, the member's side point there above the lower edge of the
test's room of that band, with the input of the member. -/
def CertifiedPointClauses {R R₀ : PacketRequest m n k b} (O : PacketTest F n b R) (lift : Bool → Fin m → Tag)
    (T : PacketTest F n b R₀) (ET : PacketEvaluation C T) (sign : Bool) (j : Fin m) (z : ℂ) :
    Prop :=
  T.input z = O.input z ∧ ET.lift = lift ∧ (∀ l : Fin m, T.path.rate l z.re = O.path.rate l z.re) ∧
    (∀ l : Fin m, T.path.referenceLog l z.re = O.path.referenceLog l z.re) ∧ z ∈ (T.geometry.room sign j).domain ∧
    T.geometry.error.value z.re ≤ 1 / 10 ∧
    ∀ hj : 0 < j.val, (O.geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z →
      (T.geometry.room sign ⟨j.val - 1, by omega⟩).lower z.re < (O.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re ∧
        T.input (sidePointBefore O sign j hj z) = O.input (sidePointBefore O sign j hj z)

/-- A clock-free rate expression reads a path at a time only through its reference logarithms and rates there. -/
theorem rateEval_eq_of_at {P Q : FreePath F} {u : ℝ} (logs : ∀ l, P.referenceLog l u = Q.referenceLog l u)
    (rates : ∀ l, P.rate l u = Q.rate l u) (e : RateExpression m) (h : e.ClockFree) : e.eval P u = e.eval Q u := by
  induction e with
  | constant c => rfl
  | logarithm j => exact logs j
  | scale j => simp only [RateExpression.eval, FreePath.scale, logs j]
  | speed j => exact rates j
  | add a c ha hc => simp only [RateExpression.eval, ha h.1, hc h.2]
  | mul a c ha hc => simp only [RateExpression.eval, ha h.1, hc h.2]
  | inv a ha => simp only [RateExpression.eval, ha h]
  | exp a ha => simp only [RateExpression.eval, ha h]
  | log a ha => simp only [RateExpression.eval, ha h]
  | sinceAnchor => exact absurd h (by simp [RateExpression.ClockFree])

/-- Readiness at a clock-free threshold passes between paths with the same reference logarithms and rates at a time. -/
theorem ready_of_logs_rates_at {P Q : FreePath F} {u : ℝ} {H : RateThreshold m}
    (clock : ∀ e ∈ H.comparisons, e.1.ClockFree) (logs : ∀ l, P.referenceLog l u = Q.referenceLog l u)
    (rates : ∀ l, P.rate l u = Q.rate l u) (h : H.Ready P u) : H.Ready Q u := by
  intro e he
  rw [← rateEval_eq_of_at logs rates e.1 (clock e he)]
  exact h e he

/-- The test of a certified point is ready there at every threshold of rates and gaps at which the member is ready. -/
theorem CertifiedPointClauses.ready {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R} {lift : Bool → Fin m → Tag}
    {T : PacketTest F n b R₀} {ET : PacketEvaluation C T} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : CertifiedPointClauses O lift T ET sign j z) {H : RateThreshold m}
    (gap : ∀ e ∈ H.comparisons, RateGapExpression e.1) (ready : H.Ready O.path z.re) : H.Ready T.path z.re := by
  obtain ⟨-, -, rates, logs, -⟩ := h
  exact ready_of_logs_rates_at (fun e he => (gap e he).clockFree) (fun l => (logs l).symm) (fun l => (rates l).symm) ready

/-- A family of selected histories within controls: its threshold list inside a given one, its common bound, small
jets and geometry error below the controls, its polylogarithmic and buffer powers at most theirs, and its side weights
at most a given bound. -/
def WithinControls {Rq : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Rq ι)
    (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m) (side : ℝ) : Prop :=
  A.threshold.comparisons ⊆ H.comparisons ∧ A.commonBound ≤ K.constant ∧
    (∀ L u, (A.smallJets L).value u ≤ (K.smallJets L).value u) ∧
    (∀ u, A.geometry_error.value u ≤ K.geometryError.value u) ∧
    ∀ i, (A.test i).geometry.polylogPower ≤ K.polylogPower ∧ (A.test i).geometry.bufferPower ≤ K.bufferPower ∧
      (A.test i).geometry.sideWeight ≤ side

/-- A datum is certified through points, with a mark function for the lifts. Before the requests: for every joinless request
`L₀` a joinless request `R₀` refining it, an open neighbourhood `N` of the ordinary point, an order, a side bound, positive
angle bounds `θ` and a width `Dfix`. Then for every request `W` with orders at least the order, side weight at least the side bound, angles at
most `θ` and its larger box inside `N` (no room of `R₀` is kept), every carried family `A` of `W` whose members have as
lifts the marks of their free logarithms, and all controls of the family (`A.WithinControls`: its angular rooms, its
slowness on the forward range, its explicit paths, the consecutive floor after the common starts, the offset of the
working anchors, the buffer powers at most eight and the rate and gap comparisons are among them), controls of the lifts
and one threshold list are fixed before the points; for every side and band `j` and every sequence of members `i q` with
points `z q` in their rooms of the band, at height at least zero on the side `sign` and at most the side of the band of
their members (band `j` reaches its own side; beyond a good contour the next band takes over), for a wanted distance `Lc`
eventually past the cuts of their members by `Dfix + 2 * max Lc 0`, and
far out at every rate and gap level: along a subsequence `ψ` one certified family of selected histories at `R₀` within the
controls, with the label growth of the extensions of `R₀` on the family and its states, slow on common strips, anchored
at its working anchors, whose
working anchors lie `Lc` behind the points, with the clauses of a certified test at the points.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,244–251,1211–1299,1335–1392`;
`04-calculus.tex:34–77,528–534,660–664,690–817`. -/
def CertifiedThrough (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ L₀ : PacketRequest m n k b, L₀.retainedJoins = ∅ →
  ∃ (R₀ : PacketRequest m n k b) (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
    IsOpen N ∧ (fun j => (b j : ℂ)) ∈ N ∧ (∀ j, 0 < θ j) ∧ L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ N →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag) (controls : FamilyControls m),
      A.WithinControls controls → D.carrier.Carries A → (∀ i, lift i = mark (A.test i).path.freeLog) →
      ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
      ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
        (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
        (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
        (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max Lc 0) ≤ (z q).re) →
        (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
          ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
        ∃ (ψ : ℕ → ℕ) (S : Hilbert16.Separation.ControlledHistoryFamily D R₀), StrictMono ψ ∧
          D.uniform_forward_anchors.certified R₀ S ∧ S.GrowthAt R₀ D.uniform_forward_anchors.growthBound ∧
          S.SlowStrips ∧ WithinControls S.family K H side ∧
          (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
          (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
          ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j
            (z (ψ q))

#print axioms CertifiedPointClauses.ready

end Hilbert16.CleanRoom
