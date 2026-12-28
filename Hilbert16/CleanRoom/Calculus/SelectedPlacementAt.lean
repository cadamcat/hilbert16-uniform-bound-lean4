import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.CleanRoom.Calculus.SelectedFringePlacement
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.Separation.UniformFamilies
/-! # The placement of a point of the inner part on the selected fringe of an upgrade

A point `z` of the inner part of the fringe of band `p` of a member `O` (cosine at most `θ` over the rate, barrier at
`A₁` and the power `2` at least `-1`) at which a test `T` has the input, the lifts and the rates of `O` lies on the
selected fringe of an upgrade above its collar, with the upgrade's far threshold ready, when the selected geometry keeps
`T` at the band (its room inside that of `T` with the band logarithms of `T` there and the rate of `T`), its angle is
at least `2 θ`, the far-out conditions hold at `z`, and `A₁` exceeds the selected side weight by enough against the
later real scales. The band logarithms of `T` at `z` are those of `O` (same input and lifts), so the inner part of `O`
is the inner part of `T` at `z`.
Source: `03-separation.tex:50–56,91–112,1065–1116`; `04-calculus.tex:505–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- **The placement at a point.** See the module docstring. -/
theorem UniformChildUpgrade.placed_at {D : PacketData C} {p : Fin m} {ell : Space m}
    {P : UniformPrefixFamily D p ell} {c : ℝ} (U : UniformChildUpgrade P c) (q : ℕ) {sign : Bool}
    {R R' : PacketRequest m n k b} {O : PacketTest F n b R} (EO : PacketEvaluation C O) {T : PacketTest F n b R'}
    (ET : PacketEvaluation C T) {z : ℂ} {θ A₁ : ℝ}
    (hzO : z ∈ (O.geometry.room sign p).domain) (h0 : 0 ≤ signedHeight sign z)
    (innerO : InnerVertical O θ A₁ sign p z)
    (hzT : z ∈ (T.geometry.room sign p).domain) (hinput : T.input z = O.input z) (hlift : ET.lift = EO.lift)
    (hrate : T.path.rate p z.re = O.path.rate p z.re)
    (errT : T.geometry.error.value z.re ≤ 1 / 10) (logT : 11 ≤ T.path.referenceLog p z.re)
    (gapT : ∀ i, p < i → 4 * m * (U.upgrade q).selected.geometry.sideWeight *
      Real.exp (T.path.referenceLog i z.re - T.path.referenceLog p z.re + 1 / 5) ≤ 1)
    (hstart : (P.member q).test.geometry.commonStart < z.re)
    (hready : (U.upgrade q).far.threshold.Ready (P.member q).test.path z.re)
    (rooms : ((U.upgrade q).selected.geometry.room sign p).domain ⊆ (T.geometry.room sign p).domain)
    (logs : ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
      ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
        (T.geometry.determination sign p).logarithm l w)
    (rateX : ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).path.rate p z.re =
      T.path.rate p z.re)
    (angle : θ ≤ (U.upgrade q).selected.geometry.epsilon p / 2)
    (errX : (U.upgrade q).selected.geometry.error.value z.re ≤ 1 / 10)
    (rateεX : 2 * (U.upgrade q).selected.geometry.epsilon p ≤
      ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).path.rate p z.re)
    (large : (U.upgrade q).selected.geometry.error.value z.re + 1 <
      (A₁ - (U.upgrade q).selected.geometry.sideWeight) * ∑ i ∈ Finset.univ.filter (p < ·),
        ((T.geometry.determination sign p).scale i z).re) :
    z ∈ ((U.upgrade q).selected.geometry.room sign p).fringe ∧
      ((U.upgrade q).selected.geometry.room sign p).good z.re +
          ((U.upgrade q).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z ∧
      (U.upgrade q).far.threshold.Ready (P.member q).test.path z.re := by
  have hlogs : ∀ l, (T.geometry.determination sign p).logarithm l z = (O.geometry.determination sign p).logarithm l z :=
    logarithm_eq_of_same_input_lift EO ET hzO hzT hinput hlift
  have hstX : (U.upgrade q).selected.geometry.commonStart < z.re := by
    rw [← (U.upgrade q).selected.geometry.common_start sign p]
    exact (U.upgrade q).selected_ready z.re hstart hready sign p
  have hz := atHeight_re_signedHeight sign z
  have cosZ : Real.cos (((T.geometry.determination sign p).logarithm p
      (atHeight sign z.re (signedHeight sign z))).im) ≤ θ / T.path.rate p z.re := by
    rw [hz, hlogs p, hrate]
    exact innerO.1
  have inner : -1 ≤ ((T.geometry.determination sign p).barrier p A₁ 2
      (atHeight sign z.re (signedHeight sign z))).re := by
    rw [hz, barrier_eq_of_logarithm_eq hlogs]
    exact innerO.2
  have hzT' : atHeight sign z.re (signedHeight sign z) ∈ (T.geometry.room sign p).domain := by
    rw [hz]
    exact hzT
  have large' : (U.upgrade q).selected.geometry.error.value z.re + 1 <
      (A₁ - (U.upgrade q).selected.geometry.sideWeight) * ∑ i ∈ Finset.univ.filter (p < ·),
        ((T.geometry.determination sign p).scale i (atHeight sign z.re (signedHeight sign z))).re := by
    rw [hz]
    exact large
  obtain ⟨hfr, habove⟩ := mem_fringe_above_collar_of_inner T.geometry (U.upgrade q).selected.geometry hzT' h0
    errT logT gapT cosZ inner hstX rooms logs rateX angle errX rateεX large'
  rw [hz] at hfr
  exact ⟨hfr, habove, hready⟩

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.atHeight_re_signedHeight
#print axioms Hilbert16.CleanRoom.Cleanup.barrier_eq_of_logarithm_eq
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.placed_at
