import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.SuccessorFamilies
/-! # A certified family through points with fixed angles of the bands before

The earlier form of a datum certified through points: angles `θ` of the bands are fixed with the joinless request before
the requests, the tests of the certified family have the fixed angle of the band before at the points, and the requests
ask angles at most half those of the joinless request and at most `20 / 51` of `θ`.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,244–251,1211–1299,1335–1392`;
`04-calculus.tex:34–77,528–534,695–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The clauses of a certified test at a point `z` of band `j` of a member `O` with lifts `lift`: the input of the
member at the point, these lifts and its rates there, the point in the test's room of the band, the angle `θ` of the
band before it at that band, a geometry error at most `1 / 10` at the point, and, when the
point lies above the member's room of the band before it, the member's side point there above the lower edge of the
test's room of that band, with the input of the member. -/
def CertifiedPointClausesTheta {R R₀ : PacketRequest m n k b} (O : PacketTest F n b R) (lift : Bool → Fin m → Tag)
    (T : PacketTest F n b R₀) (ET : PacketEvaluation C T) (sign : Bool) (j : Fin m) (θ : Fin m → ℝ) (z : ℂ) :
    Prop :=
  T.input z = O.input z ∧ ET.lift = lift ∧ (∀ l : Fin m, T.path.rate l z.re = O.path.rate l z.re) ∧
    z ∈ (T.geometry.room sign j).domain ∧ T.geometry.error.value z.re ≤ 1 / 10 ∧
    ∀ hj : 0 < j.val, T.geometry.epsilon ⟨j.val - 1, by omega⟩ = θ ⟨j.val - 1, by omega⟩ ∧
      ((O.geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z →
        (T.geometry.room sign ⟨j.val - 1, by omega⟩).lower z.re <
            (O.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re ∧
          T.input (sidePointBefore O sign j hj z) = O.input (sidePointBefore O sign j hj z))

/-- A datum is certified through points with fixed angles of the bands before. Before the requests: for every joinless request `L₀` a joinless request `R₀` refining
it, angles `θ` of the bands, an order and a side bound. Then for every request `W` with orders at least the order, side weight at least the side bound, angles at most
half those of `R₀` and at most `20 / 51` of `θ` at every band, and every carried family `A` of `W` in its angular rooms
with lifts of its members, controls and one threshold list are fixed before the points; for every side and band `j`
and every sequence of members `i q` with points `z q` in their rooms of the band, at height at least zero on the side
`sign`, receding from the cuts of their members and far out at every rate and gap level: along a subsequence `ψ` one
certified family of selected histories at `R₀` within the controls, with the label growth of the extensions of `R₀` on the
family and its states, anchored at its working anchors, whose working anchors recede behind the points, with the clauses of a
certified test at the points.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,244–251,1211–1299,1335–1392`;
`04-calculus.tex:34–77,528–534,695–817`. -/
def CertifiedThroughTheta (D : PacketData C) : Prop :=
  ∀ L₀ : PacketRequest m n k b, L₀.retainedJoins = ∅ →
  ∃ (R₀ : PacketRequest m n k b) (θ : Fin m → ℝ) (jets : ℕ) (side : ℝ), L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧ (∀ l, 0 < θ l) ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, 2 * W.maximumJoinEpsilon j ≤ R₀.maximumJoinEpsilon j) → (∀ j, 51 / 20 * W.maximumJoinEpsilon j ≤ θ j) →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag),
      A.InAngularRooms → D.carrier.Carries A →
      ∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m),
      ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
        (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
        Tendsto (fun q => (z q).re - ((A.test (i q)).workingAnchor - W.backstep)) atTop atTop →
        (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
          ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
        ∃ (ψ : ℕ → ℕ) (S : Hilbert16.Separation.ControlledHistoryFamily D R₀), StrictMono ψ ∧
          D.uniform_forward_anchors.certified R₀ S ∧ S.GrowthAt R₀ D.uniform_forward_anchors.growthBound ∧
          WithinControls S.family K H side ∧
          (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
          Tendsto (fun q => (z (ψ q)).re - (S.family.test q).workingAnchor) atTop atTop ∧
          ∀ q, CertifiedPointClausesTheta (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q) sign j θ
            (z (ψ q))


#print axioms CertifiedThroughTheta

end Hilbert16.CleanRoom
