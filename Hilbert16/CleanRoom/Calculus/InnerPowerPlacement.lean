import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BarrierVertical
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.CleanRoom.Calculus.KeptRoomPoints
import Hilbert16.CleanRoom.Calculus.PowerTermBase
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
import Hilbert16.Separation.UniformFamilies
/-! # The inner part at a power and its placement

The inner vertical part of a band at an angle `θ`, a weight `A₁` and a power `K₁` between `2` and `4`: the band phase
has cosine at most `θ` over the rate, and the barrier at `A₁` and `K₁` is at least `-1`; at `K₁ = 2` this is
`InnerVertical`. A higher power raises the barrier far out (`re_power_term_le_base`), so a point of the fringe of a test
of side power at most `K₁` lies in the inner part at `K₁`, and a point of the inner part at `K₁` lies on the fringe of a
later geometry of side power at least `K₁`, above its collar, under the conditions of
`mem_fringe_above_collar_of_inner`. So the reading family is admitted at a power at most `K₁` and the selected
geometries of the chain have power at least `K₁`.
Source: `02-flags.tex:581–634,672–690`; `03-separation.tex:50–56,1065–1116`; `04-calculus.tex:505–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

section Geometry

variable {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}

/-- **The barrier at another weight and a higher power on the inner part.** At a point of the room of a band at a
nonnegative height, far out, where the barrier at the weight `A₁` and a power `K₁` at least `2` is at least `-1`, the
barrier at a weight `A` and a power `K` between `K₁` and `4` is at least `A₁ - A` times the later real scales, minus
one. -/
theorem barrier_re_ge_weight_base (O : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hz : atHeight sign u v ∈ (O.room sign j).domain) (h0 : 0 ≤ v) (herr : O.error.value u ≤ 1 / 10)
    (hlog : 11 ≤ P.referenceLog j u) {A₁ K₁ : ℝ}
    (inner : -1 ≤ ((O.determination sign j).barrier j A₁ K₁ (atHeight sign u v)).re) (hK₁ : 2 ≤ K₁) (A K : ℝ)
    (hK₁K : K₁ ≤ K) (hK4 : K ≤ 4) :
    (A₁ - A) * ∑ i ∈ Finset.univ.filter (j < ·), ((O.determination sign j).scale i (atHeight sign u v)).re - 1 ≤
      ((O.determination sign j).barrier j A K (atHeight sign u v)).re := by
  obtain ⟨hre, him⟩ := band_logarithm_bounds O hz h0 herr hlog
  have hpow := re_power_term_le_base ((O.determination sign j).logarithm j (atHeight sign u v)) hK₁ hK₁K hK4 hre him
  unfold BandDetermination.barrier at inner ⊢
  unfold BandDetermination.scale at inner ⊢
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] at inner
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  linarith

/-- **A point of the inner part at a power on the fringe of a later geometry, above its collar.** As
`mem_fringe_above_collar_of_inner`, with the barrier of `S` at `A₁` and a power `K₁` at least `2` and at most the side
power of `X`. -/
theorem mem_fringe_above_collar_of_inner_base (S : AngularGeometry P) (X : AngularGeometry P') {sign : Bool}
    {p : Fin m} {u h θ A₁ K₁ : ℝ}
    (hzS : atHeight sign u h ∈ (S.room sign p).domain) (h0 : 0 ≤ h)
    (errS : S.error.value u ≤ 1 / 10) (logS : 11 ≤ P.referenceLog p u)
    (gapS : ∀ i, p < i →
      4 * m * X.sideWeight * Real.exp (P.referenceLog i u - P.referenceLog p u + 1 / 5) ≤ 1)
    (cosZ : Real.cos (((S.determination sign p).logarithm p (atHeight sign u h)).im) ≤ θ / P.rate p u)
    (inner : -1 ≤ ((S.determination sign p).barrier p A₁ K₁ (atHeight sign u h)).re) (hK₁ : 2 ≤ K₁)
    (powerX : K₁ ≤ X.sidePower)
    (hstX : X.commonStart < u)
    (rooms : (X.room sign p).domain ⊆ (S.room sign p).domain)
    (logs : ∀ l, ∀ w ∈ (X.room sign p).domain,
      (X.determination sign p).logarithm l w = (S.determination sign p).logarithm l w)
    (rate : P'.rate p u = P.rate p u) (angle : θ ≤ X.epsilon p / 2)
    (errX : X.error.value u ≤ 1 / 10) (rateX : 2 * X.epsilon p ≤ P'.rate p u)
    (large : X.error.value u + 1 < (A₁ - X.sideWeight) * ∑ i ∈ Finset.univ.filter (p < ·),
        ((S.determination sign p).scale i (atHeight sign u h)).re) :
    atHeight sign u h ∈ (X.room sign p).fringe ∧
      (X.room sign p).good u + (X.room sign p).collarWidth u < h := by
  have hstXp : (X.room sign p).start < u := by rw [X.common_start]; exact hstX
  have hstS : (S.room sign p).start < u := by simpa only [ec_atHeight_re] using hzS.1
  have hΛ : 0 < P.rate p u := S.rates_positive sign p u hstS
  have hgoodX := ec_good_height_mem_band (X.room sign p) (sign := sign) hstXp
  have habove : (X.room sign p).good u + (X.room sign p).collarWidth u < h := by
    refine KeptRoomPoints.good_add_collar_lt_of_wider S X sign p hzS h0 hstXp (rooms hgoodX)
      (logs p _ hgoodX) rate ?_ errS
    rw [ec_cos_phase]
    have h1 := mul_le_mul_of_nonneg_left cosZ hΛ.le
    have h2 : P.rate p u * (θ / P.rate p u) = θ := by field_simp
    linarith
  have hgs := ec_good_lt_side (X.room sign p) hstXp
  have hgood0 := ((X.room sign p).collar_small u hstXp).1
  have hbelow : h ≤ (X.room sign p).side u := by
    by_contra hnot
    have hlt := not_le.mp hnot
    have hwX := ec_side_height_mem_band (X.room sign p) (sign := sign) hstXp
    have hwS := rooms hwX
    have hl : ∀ l, (X.determination sign p).logarithm l (atHeight sign u ((X.room sign p).side u)) =
        (S.determination sign p).logarithm l (atHeight sign u ((X.room sign p).side u)) :=
      fun l => logs l _ hwX
    have hsinS : 4 / 5 ≤ Real.sin (ecPhase S sign p p u ((X.room sign p).side u)) := by
      have heq : ecPhase S sign p p u ((X.room sign p).side u) = ecPhase X sign p p u ((X.room sign p).side u) := by
        unfold ecPhase
        rw [hl p]
      rw [heq]
      exact sin_phase_ge_of_above_good X hwX hgs.le errX rateX
    have hanti := barrier_re_strictAntiOn_of S X.sideWeight X.sidePower X.sideWeight_positive.le
      X.sidePower_lower X.sidePower_upper hwS hzS (by linarith) hsinS errS logS gapS
    have hdec : ((S.determination sign p).barrier p X.sideWeight X.sidePower (atHeight sign u h)).re <
        ((S.determination sign p).barrier p X.sideWeight X.sidePower
          (atHeight sign u ((X.room sign p).side u))).re :=
      hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    have hbarw : (S.determination sign p).barrier p X.sideWeight X.sidePower
        (atHeight sign u ((X.room sign p).side u)) =
        (X.determination sign p).barrier p X.sideWeight X.sidePower
          (atHeight sign u ((X.room sign p).side u)) := by
      unfold BandDetermination.barrier BandDetermination.scale
      simp only [hl]
    rw [hbarw] at hdec
    have hside := X.side_equation sign p u hstXp
    have happ := X.side_approximation sign p _ hwX
    rw [ec_atHeight_re] at happ
    have hre := (Complex.abs_re_le_norm _).trans happ
    rw [Complex.sub_re, hside] at hre
    have h1 := (abs_le.mp hre).1
    have hlow := barrier_re_ge_weight_base S hzS h0 errS logS inner hK₁ X.sideWeight X.sidePower powerX
      X.sidePower_upper
    linarith
  have hord := (X.room sign p).ordered u hstXp
  have hc := (X.room sign p).collar_positive u hstXp
  have hsw := (X.room sign p).side_positive u hstXp
  have hdomX : atHeight sign u h ∈ (X.room sign p).domain :=
    (ec_atHeight_mem_band_iff (X.room sign p) u h).mpr
      ⟨hstXp, by linarith [hord.1], by linarith [hord.2.1, hord.2.2]⟩
  have hf1 : (X.room sign p).good (atHeight sign u h).re - (X.room sign p).collarWidth (atHeight sign u h).re <
      signedHeight sign (atHeight sign u h) := by
    rw [ec_signedHeight_atHeight, ec_atHeight_re]
    linarith
  have hf2 : signedHeight sign (atHeight sign u h) ≤ (X.room sign p).side (atHeight sign u h).re := by
    rw [ec_signedHeight_atHeight, ec_atHeight_re]
    exact hbelow
  exact ⟨⟨hdomX, hf1, hf2⟩, habove⟩

/-- **The fringe in the inner part at a power.** At a point of the fringe of a band with error at most `1 / 10` and
reference logarithm at least `11`, for an angle `θ` at least twice the band angle, a weight `A₁` at most the side weight
and a power `K₁` between the side power and `4`, the band phase has cosine at most `θ` over the rate and the barrier at
`A₁` and `K₁` is at least `-1`. -/
theorem inner_base_of_mem_fringe (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) (herr : G.error.value z.re ≤ 1 / 10) (hlog : 11 ≤ P.referenceLog j z.re)
    {θ A₁ K₁ : ℝ} (hθ : 2 * G.epsilon j ≤ θ) (hA : A₁ ≤ G.sideWeight) (hK : G.sidePower ≤ K₁) (hK4 : K₁ ≤ 4) :
    Real.cos (((G.determination sign j).logarithm j z).im) ≤ θ / P.rate j z.re ∧
      -1 ≤ ((G.determination sign j).barrier j A₁ K₁ z).re := by
  obtain ⟨hcos, hbar⟩ := inner_of_mem_fringe G hz (by linarith) hθ hA
  refine ⟨hcos, ?_⟩
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hzat := atHeight_re_signedHeight sign z
  have hdom : atHeight sign z.re (signedHeight sign z) ∈ (G.room sign j).domain := by
    rw [hzat]
    exact hz.1
  have hsmall := (G.room sign j).collar_small z.re hstart
  have h0 : 0 ≤ signedHeight sign z := by linarith [hz.2.1]
  obtain ⟨hre, him⟩ := band_logarithm_bounds G hdom h0 herr hlog
  rw [hzat] at hre him
  have hpow := re_power_term_le_base ((G.determination sign j).logarithm j z) G.sidePower_lower hK hK4 hre him
  unfold BandDetermination.barrier at hbar ⊢
  unfold BandDetermination.scale at hbar ⊢
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] at hbar
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  linarith

end Geometry

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b}

/-- The inner vertical part of a band of a test at a power: the band phase has cosine at most `θ` over the rate, and
the barrier of the band at the side weight `A₁` and the side power `K₁` is at least `-1`. -/
def InnerVerticalAt (T : PacketTest F n b R) (θ A₁ K₁ : ℝ) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  Real.cos (((T.geometry.determination sign j).logarithm j z).im) ≤ θ / T.path.rate j z.re ∧
    -1 ≤ ((T.geometry.determination sign j).barrier j A₁ K₁ z).re

/-- The inner vertical part is the inner part at the power `2`. -/
theorem innerVertical_iff_at (T : PacketTest F n b R) (θ A₁ : ℝ) (sign : Bool) (j : Fin m) (z : ℂ) :
    InnerVertical T θ A₁ sign j z ↔ InnerVerticalAt T θ A₁ 2 sign j z :=
  Iff.rfl

/-- **The fringe of a test in the inner part at a power.** At a point of the fringe of a band with error at most
`1 / 10` and reference logarithm at least `11`, a test whose band angle is at most half of `θ`, whose side weight is at
least `A₁` and whose side power is at most `K₁ ≤ 4` has the point in the inner part at `θ`, `A₁` and `K₁`. -/
theorem innerVerticalAt_of_mem_fringe (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) (herr : T.geometry.error.value z.re ≤ 1 / 10)
    (hlog : 11 ≤ T.path.referenceLog j z.re) {θ A₁ K₁ : ℝ} (hθ : 2 * T.geometry.epsilon j ≤ θ)
    (hA : A₁ ≤ T.geometry.sideWeight) (hK : T.geometry.sidePower ≤ K₁) (hK4 : K₁ ≤ 4) :
    InnerVerticalAt T θ A₁ K₁ sign j z :=
  inner_base_of_mem_fringe T.geometry hz herr hlog hθ hA hK hK4

/-- Place a point on the selected fringe of an earlier-child upgrade at a power.
The input, lift and rate comparisons are taken at that point. -/
theorem EarlierChildUpgrade.placed_at_base {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {c : ℝ} (U : EarlierChildUpgrade G c) {sign : Bool}
    {R R' : PacketRequest m n k b} {O : PacketTest F n b R} (EO : PacketEvaluation C O) {T : PacketTest F n b R'}
    (ET : PacketEvaluation C T) {z : ℂ} {θ A₁ K₁ : ℝ}
    (hzO : z ∈ (O.geometry.room sign p).domain) (h0 : 0 ≤ signedHeight sign z)
    (innerO : InnerVerticalAt O θ A₁ K₁ sign p z) (hK₁ : 2 ≤ K₁)
    (powerX : K₁ ≤ U.selected.geometry.sidePower)
    (hzT : z ∈ (T.geometry.room sign p).domain) (hinput : T.input z = O.input z) (hlift : ET.lift = EO.lift)
    (hrate : T.path.rate p z.re = O.path.rate p z.re)
    (errT : T.geometry.error.value z.re ≤ 1 / 10) (logT : 11 ≤ T.path.referenceLog p z.re)
    (gapT : ∀ i, p < i → 4 * m * U.selected.geometry.sideWeight *
      Real.exp (T.path.referenceLog i z.re - T.path.referenceLog p z.re + 1 / 5) ≤ 1)
    (hstart : G.test.geometry.commonStart < z.re)
    (hready : U.far.threshold.Ready G.test.path z.re)
    (rooms : (U.selected.geometry.room sign p).domain ⊆ (T.geometry.room sign p).domain)
    (logs : ∀ l, ∀ w ∈ (U.selected.geometry.room sign p).domain,
      (U.selected.geometry.determination sign p).logarithm l w =
        (T.geometry.determination sign p).logarithm l w)
    (rateX : ((V.state U.contourHistory).family.test ()).path.rate p z.re =
      T.path.rate p z.re)
    (angle : θ ≤ U.selected.geometry.epsilon p / 2)
    (errX : U.selected.geometry.error.value z.re ≤ 1 / 10)
    (rateεX : 2 * U.selected.geometry.epsilon p ≤
      ((V.state U.contourHistory).family.test ()).path.rate p z.re)
    (large : U.selected.geometry.error.value z.re + 1 <
      (A₁ - U.selected.geometry.sideWeight) * ∑ i ∈ Finset.univ.filter (p < ·),
        ((T.geometry.determination sign p).scale i z).re) :
    z ∈ (U.selected.geometry.room sign p).fringe ∧
      (U.selected.geometry.room sign p).good z.re +
          (U.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z ∧
      U.far.threshold.Ready G.test.path z.re := by
  have hlogs : ∀ l, (T.geometry.determination sign p).logarithm l z = (O.geometry.determination sign p).logarithm l z :=
    logarithm_eq_of_same_input_lift EO ET hzO hzT hinput hlift
  have hstX : U.selected.geometry.commonStart < z.re := by
    rw [← U.selected.geometry.common_start sign p]
    exact U.selected_ready z.re hstart hready sign p
  have hz := atHeight_re_signedHeight sign z
  have cosZ : Real.cos (((T.geometry.determination sign p).logarithm p
      (atHeight sign z.re (signedHeight sign z))).im) ≤ θ / T.path.rate p z.re := by
    rw [hz, hlogs p, hrate]
    exact innerO.1
  have inner : -1 ≤ ((T.geometry.determination sign p).barrier p A₁ K₁
      (atHeight sign z.re (signedHeight sign z))).re := by
    rw [hz, barrier_eq_of_logarithm_eq hlogs]
    exact innerO.2
  have hzT' : atHeight sign z.re (signedHeight sign z) ∈ (T.geometry.room sign p).domain := by
    rw [hz]
    exact hzT
  have large' : U.selected.geometry.error.value z.re + 1 <
      (A₁ - U.selected.geometry.sideWeight) * ∑ i ∈ Finset.univ.filter (p < ·),
        ((T.geometry.determination sign p).scale i (atHeight sign z.re (signedHeight sign z))).re := by
    rw [hz]
    exact large
  obtain ⟨hfr, habove⟩ := mem_fringe_above_collar_of_inner_base T.geometry U.selected.geometry hzT' h0
    errT logT gapT cosZ inner hK₁ powerX hstX rooms logs rateX angle errX rateεX large'
  rw [hz] at hfr
  exact ⟨hfr, habove, hready⟩

#print axioms EarlierChildUpgrade.placed_at_base
#print axioms innerVerticalAt_of_mem_fringe

/-- **The placement at a point, at a power.** As `UniformChildUpgrade.placed_at`, with the inner part at a power `K₁`
at least `2` and at most the side power of the selected geometry. -/
theorem UniformChildUpgrade.placed_at_base {D : PacketData C} {p : Fin m} {ell : Space m}
    {P : UniformPrefixFamily D p ell} {c : ℝ} (U : UniformChildUpgrade P c) (q : ℕ) {sign : Bool}
    {R R' : PacketRequest m n k b} {O : PacketTest F n b R} (EO : PacketEvaluation C O) {T : PacketTest F n b R'}
    (ET : PacketEvaluation C T) {z : ℂ} {θ A₁ K₁ : ℝ}
    (hzO : z ∈ (O.geometry.room sign p).domain) (h0 : 0 ≤ signedHeight sign z)
    (innerO : InnerVerticalAt O θ A₁ K₁ sign p z) (hK₁ : 2 ≤ K₁)
    (powerX : K₁ ≤ (U.upgrade q).selected.geometry.sidePower)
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
  exact EarlierChildUpgrade.placed_at_base (U.upgrade q) EO ET hzO h0 innerO hK₁ powerX hzT hinput hlift
    hrate errT logT gapT hstart hready rooms logs rateX angle errX rateεX large

#print axioms UniformChildUpgrade.placed_at_base

end Hilbert16.CleanRoom.Cleanup
