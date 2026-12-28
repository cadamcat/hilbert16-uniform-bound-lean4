import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CleanedLastBand
import Hilbert16.CleanRoom.Calculus.CleanedTransitionPast
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.DeletedChildUpgrades
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAlong
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroLeafAt
import Hilbert16.CleanRoom.Calculus.ZeroLeafBefore
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
import Hilbert16.CleanRoom.Calculus.ZeroLeafNested
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordsAt
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The leaf of one family on the inner part at a power

The value leaf and the leaf along every requested word, at numbers read from the chain, on the inner part at a power
`K₁` instead of the power `2`. The successors of the chain keep one power `pow0` and the family read is admitted at a
power at most `pow0`: so the leaf is taken at `K₁ = pow0`. A point of the inner part
at `K₁` lies on the selected fringes once the selected geometries have side power at least `K₁`
(`UniformChildUpgrade.placed_at_base`), a fourth number read from the chain beside the angle, the weight and the rate;
and a point of the fringe of a test of side power at most `K₁` lies in the inner part at `K₁` far out
(`innerVerticalAt_of_mem_fringe`), so the reader asks the side powers of the family read to be at most `K₁` instead of
`2`.
Source: `02-flags.tex:581–634`; `03-separation.tex:40–56,91–112,1065–1116,1336–1427`;
`04-calculus.tex:494–532,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology Nat

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The zero-subtree decay of the deleted children in value on the inner part at a power, past the distance `D₀` from
the cuts (named leaf): as `ZeroSubtreeChildValueDecayInnerPast`, at the points of the inner part at `θ`, `A₁` and the
power `K₁`. -/
def ZeroSubtreeChildValueDecayInnerPastPower (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ K₁ c₀ K₀ : ℝ) (H₀ : RateThreshold m) (D₀ : ℝ) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ t.sign t.band .fringe, (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re →
    InnerVerticalAt (A.test i) θ A₁ K₁ t.sign t.band z → ∀ a ∈ terms, a < 0 →
      ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] z‖ ≤
        K₀ * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re)

/-- The zero-subtree decay of the deleted children along every requested word on the inner part at a power, past the
distance `D₀` from the cuts (named leaf): as `ZeroSubtreeChildDecayInnerPast`, at the points of the inner part at `θ`,
`A₁` and the power `K₁`. -/
def ZeroSubtreeChildDecayInnerPastPower (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ K₁ c₀ K₀ : ℝ) (H₀ : RateThreshold m) (D₀ : ℝ) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ t.sign t.band .fringe, (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re →
    InnerVerticalAt (A.test i) θ A₁ K₁ t.sign t.band z → ∀ a ∈ terms, a < 0 → ∀ u ∈ R.derivatives,
      ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ ≤
        K₀ * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re)

/-- The decay along every requested word gives the decay in value when the empty word is requested. -/
theorem ZeroSubtreeChildDecayInnerPastPower.value {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {terms : Finset ℝ} {θ A₁ K₁ c₀ K₀ : ℝ} {H₀ : RateThreshold m} {D₀ : ℝ}
    (h : ZeroSubtreeChildDecayInnerPastPower A E t terms θ A₁ K₁ c₀ K₀ H₀ D₀) (hnil : [] ∈ R.derivatives) :
    ZeroSubtreeChildValueDecayInnerPastPower A E t terms θ A₁ K₁ c₀ K₀ H₀ D₀ :=
  fun i z hz hcut hv a ha hneg => h i z hz hcut hv a ha hneg [] hnil

/-- **The placement along a sequence at a fixed angle, weight and power.** As
`UniformChildUpgrade.placed_eventually_at`, for points of the inner parts at a power `K₁` at least `2` and at most the
side powers of the selected geometries. -/
theorem UniformChildUpgrade.placed_eventually_power {D : PacketData C} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D 0 S) {p : Fin m} (hp : p.val + 1 < m)
    {c : ℝ} (U : UniformChildUpgrade (chain.node p) c) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i)) {sign : Bool} (i : ℕ → ι)
    (z : ℕ → ℂ) (ψ : ℕ → ℕ) {θ A₁ K₁ : ℝ}
    (hzO : ∀ q, z (ψ q) ∈ ((A.test (i (ψ q))).geometry.room sign p).domain)
    (h0 : ∀ q, 0 ≤ signedHeight sign (z (ψ q)))
    (inner : ∀ q, InnerVerticalAt (A.test (i (ψ q))) θ A₁ K₁ sign p (z (ψ q)))
    (levels : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i (ψ q))).path.rate l (z (ψ q)).re) ∧
      (∀ l, L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
        (A.test (i (ψ q))).path.referenceLog l' (z (ψ q)).re)
    (far : Tendsto (fun q => (z (ψ q)).re) atTop atTop)
    (cert : ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
      sign p (z (ψ q)))
    (keeps : ∀ q, ((U.upgrade q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain ∧
      ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
        ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
          ((S.family.test q).geometry.determination sign p).logarithm l w)
    (epsUp : ∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon p ≤ e)
    (bufferUp : ∃ B : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ B)
    (start : ∀ᶠ q in atTop, ((chain.node p).member q).test.geometry.commonStart < (z (ψ q)).re)
    (ready : ∀ᶠ q in atTop, (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path (z (ψ q)).re)
    (hθ : θ ≤ U.epsilon / 2) (hA : max U.selectedBound 1 + 3 ≤ A₁) (hK₁ : 2 ≤ K₁)
    (hpow : ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower) :
    ∀ᶠ q in atTop,
      z (ψ q) ∈ ((U.upgrade q).selected.geometry.room sign p).fringe ∧
      ((U.upgrade q).selected.geometry.room sign p).good (z (ψ q)).re +
          ((U.upgrade q).selected.geometry.room sign p).collarWidth (z (ψ q)).re < signedHeight sign (z (ψ q)) ∧
      (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path (z (ψ q)).re := by
  obtain ⟨e, he⟩ := epsUp
  obtain ⟨B, hB⟩ := bufferUp
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos p
  set sb : ℝ := max U.selectedBound 1 with hsb
  have hsb1 : 1 ≤ sb := le_max_right _ _
  have hpos : 0 < 4 * (m : ℝ) * sb := by positivity
  set Lstar : ℝ := max (max 11 (Real.log (4 * m * sb) + 1 / 5))
    (max (2 * e) (max 1 (2 ^ B * ((B + 1)! : ℝ)))) with hLstar
  have herr : ∀ᶠ q in atTop, U.selectedError.value (z (ψ q)).re ≤ 1 / 10 :=
    far.eventually (U.selectedError.tends_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  filter_upwards [levels Lstar, start, ready, herr] with q hlev hst hrd herrq
  obtain ⟨hrateL, hlogL, hgapL⟩ := hlev
  obtain ⟨hin, hlift, hrates, hlogs, hzT, herrT, -⟩ := cert q
  obtain ⟨rooms, logs⟩ := keeps q
  have hL11 : 11 ≤ Lstar := (le_max_left _ _).trans (le_max_left _ _)
  have hLg : Real.log (4 * m * sb) + 1 / 5 ≤ Lstar := (le_max_right _ _).trans (le_max_left _ _)
  have hLe : 2 * e ≤ Lstar := (le_max_left _ _).trans (le_max_right _ _)
  have hL1 : 1 ≤ Lstar := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hLb : 2 ^ B * ((B + 1)! : ℝ) ≤ Lstar :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  -- the selected geometry is past its start
  have hstX : (U.upgrade q).selected.geometry.commonStart < (z (ψ q)).re := by
    rw [← (U.upgrade q).selected.geometry.common_start sign p]
    exact (U.upgrade q).selected_ready (z (ψ q)).re hst hrd sign p
  have errX : (U.upgrade q).selected.geometry.error.value (z (ψ q)).re ≤ 1 / 10 :=
    (U.selected_error q _ hstX).trans herrq
  have rateX : ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).path.rate p (z (ψ q)).re =
      (S.family.test q).path.rate p (z (ψ q)).re := by
    unfold FreePath.rate
    rw [UniformChildUpgrade.contour_referenceLog chain p U q]
  have rateεX : 2 * (U.upgrade q).selected.geometry.epsilon p ≤
      ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).path.rate p (z (ψ q)).re := by
    rw [rateX, hrates p]
    linarith [he q, hrateL p]
  have logT : 11 ≤ (S.family.test q).path.referenceLog p (z (ψ q)).re := by
    rw [hlogs p]
    linarith [hlogL p]
  have hsw : (U.upgrade q).selected.geometry.sideWeight ≤ sb := (U.selected_weight q).trans (le_max_left _ _)
  have hsw0 : 0 ≤ (U.upgrade q).selected.geometry.sideWeight :=
    (U.upgrade q).selected.geometry.sideWeight_positive.le
  have gapT : ∀ l, p < l → 4 * m * (U.upgrade q).selected.geometry.sideWeight *
      Real.exp ((S.family.test q).path.referenceLog l (z (ψ q)).re -
        (S.family.test q).path.referenceLog p (z (ψ q)).re + 1 / 5) ≤ 1 := by
    intro l hl
    rw [hlogs l, hlogs p]
    have hg := hgapL p l hl
    have hexp : Real.exp ((A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
        (A.test (i (ψ q))).path.referenceLog p (z (ψ q)).re + 1 / 5) ≤ Real.exp (-Real.log (4 * m * sb)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log hpos] at hexp
    have hE0 := Real.exp_pos ((A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
        (A.test (i (ψ q))).path.referenceLog p (z (ψ q)).re + 1 / 5)
    calc 4 * m * (U.upgrade q).selected.geometry.sideWeight *
          Real.exp ((A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
            (A.test (i (ψ q))).path.referenceLog p (z (ψ q)).re + 1 / 5)
        ≤ 4 * m * sb * (4 * m * sb)⁻¹ := by
          apply mul_le_mul (by nlinarith) hexp hE0.le hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hε := U.epsilon_positive
  have angle : θ ≤ (U.upgrade q).selected.geometry.epsilon p / 2 := by
    have h3 := U.epsilon_bound q
    linarith
  -- the later real scales of the certified test at the point
  set p1 : Fin m := ⟨p.val + 1, hp⟩ with hp1
  have hpp1 : p < p1 := Fin.lt_def.mpr (by simp [hp1])
  have hbuf : ∀ l : Fin m, p ≤ l →
      (S.family.test q).path.scale l (z (ψ q)).re /
          (1 + (S.family.test q).path.referenceLog l (z (ψ q)).re) ^ (S.family.test q).geometry.bufferPower ≤
        (((S.family.test q).geometry.determination sign p).scale l (z (ψ q))).re :=
    fun l hl => (S.family.test q).geometry.retained_buffer sign p l (z (ψ q)) hl hzT
  have hterm_nonneg : ∀ l ∈ Finset.univ.filter (p < ·),
      0 ≤ (((S.family.test q).geometry.determination sign p).scale l (z (ψ q))).re := by
    intro l hl
    have hl' : p < l := (Finset.mem_filter.mp hl).2
    have href : 1 < (S.family.test q).path.referenceLog l (z (ψ q)).re := by
      rw [hlogs l]
      linarith [hlogL l]
    refine le_trans ?_ (hbuf l hl'.le)
    unfold FreePath.scale
    positivity
  have hone : 1 ≤ (((S.family.test q).geometry.determination sign p).scale p1 (z (ψ q))).re := by
    refine le_trans ?_ (hbuf p1 hpp1.le)
    have hLq : Lstar ≤ (S.family.test q).path.referenceLog p1 (z (ψ q)).re := by
      rw [hlogs p1]
      exact hlogL p1
    set Lq := (S.family.test q).path.referenceLog p1 (z (ψ q)).re with hLqdef
    have hLq1 : 1 ≤ Lq := hL1.trans hLq
    have hpowB : (1 + Lq) ^ (S.family.test q).geometry.bufferPower ≤ (1 + Lq) ^ B :=
      pow_le_pow_right₀ (by linarith) (hB q)
    have hexpB := one_add_pow_le_exp B hLq1 (hLb.trans hLq)
    have hden : 0 < (1 + Lq) ^ (S.family.test q).geometry.bufferPower := by positivity
    unfold FreePath.scale
    rw [← hLqdef, le_div_iff₀ hden, one_mul]
    linarith
  have hsum : 1 ≤ ∑ l ∈ Finset.univ.filter (p < ·),
      (((S.family.test q).geometry.determination sign p).scale l (z (ψ q))).re :=
    hone.trans (Finset.single_le_sum hterm_nonneg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpp1⟩))
  have large : (U.upgrade q).selected.geometry.error.value (z (ψ q)).re + 1 <
      (A₁ - (U.upgrade q).selected.geometry.sideWeight) * ∑ l ∈ Finset.univ.filter (p < ·),
        (((S.family.test q).geometry.determination sign p).scale l (z (ψ q))).re := by
    have hfac : 3 ≤ A₁ - (U.upgrade q).selected.geometry.sideWeight := by linarith
    nlinarith
  exact UniformChildUpgrade.placed_at_base U q (E (i (ψ q))) (S.evaluation q) (hzO q) (h0 q) (inner q) hK₁
    (hpow q) hzT hin hlift
    (hrates p) herrT logT gapT hst hrd rooms logs rateX angle errX rateεX large

/-- **The constant of one family by contradiction, at given numbers and a power.** As
`zeroSubtreeChildValueDecayInnerPast_at_of_sequences`, on the inner parts at the power `K₁`. -/
theorem zeroSubtreeChildValueDecayInnerPastPower_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ K₁ c₀ : ℝ)
    (H : ℕ → RateThreshold m) (D₀ : ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) t.sign t.band .fringe ∧
        (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
        InnerVerticalAt (A.test (i q)) θ A₁ K₁ t.sign t.band (z q)) →
      ChildValueDecayAlongAt A E t terms i z c₀) :
    ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPastPower A E t terms θ A₁ K₁ c₀ ((q : ℝ) + 1) (H q) D₀ := by
  by_contra hno
  push_neg at hno
  have bad : ∀ q : ℕ, ∃ (i : ι) (z : ℂ), (z ∈ (A.test i).admittedRegion (H q) t.sign t.band .fringe ∧
      (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re ∧ InnerVerticalAt (A.test i) θ A₁ K₁ t.sign t.band z) ∧
      ∃ a ∈ terms, a < 0 ∧ ((q : ℝ) + 1) * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re) <
        ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] z‖ := by
    intro q
    have hq := hno q
    unfold ZeroSubtreeChildValueDecayInnerPastPower at hq
    push_neg at hq
    obtain ⟨i, z, hz, hcut, hv, a, ha, hneg, hlt⟩ := hq
    exact ⟨i, z, ⟨hz, hcut, hv⟩, a, ha, hneg, hlt⟩
  choose i z hz a ha hneg hlt using bad
  obtain ⟨ψ, hψ, K, hbound⟩ := along i z hz
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨q, hq, hlq⟩ := (hbound.and (hreal.eventually_ge_atTop K)).exists
  have hup := hq (a (ψ q)) (ha (ψ q)) (hneg (ψ q))
  have hlow := hlt (ψ q)
  have hK : K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) ≤
      (((ψ q : ℕ) : ℝ) + 1) * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

/-- **The constant of one family along every requested word by contradiction, at given numbers and a power.** As
`zeroSubtreeChildDecayInnerPast_at_of_sequences`, on the inner parts at the power `K₁`. -/
theorem zeroSubtreeChildDecayInnerPastPower_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ K₁ c₀ : ℝ)
    (H : ℕ → RateThreshold m) (D₀ : ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) t.sign t.band .fringe ∧
        (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
        InnerVerticalAt (A.test (i q)) θ A₁ K₁ t.sign t.band (z q)) →
      ChildDecayAlongWordsAt A E t terms i z c₀) :
    ∃ q : ℕ, ZeroSubtreeChildDecayInnerPastPower A E t terms θ A₁ K₁ c₀ ((q : ℝ) + 1) (H q) D₀ := by
  by_contra hno
  push_neg at hno
  have bad : ∀ q : ℕ, ∃ (i : ι) (z : ℂ), (z ∈ (A.test i).admittedRegion (H q) t.sign t.band .fringe ∧
      (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re ∧ InnerVerticalAt (A.test i) θ A₁ K₁ t.sign t.band z) ∧
      ∃ a ∈ terms, a < 0 ∧ ∃ u ∈ R.derivatives,
        ((q : ℝ) + 1) * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re) <
          ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ := by
    intro q
    have hq := hno q
    unfold ZeroSubtreeChildDecayInnerPastPower at hq
    push_neg at hq
    obtain ⟨i, z, hz, hcut, hv, a, ha, hneg, u, hu, hlt⟩ := hq
    exact ⟨i, z, ⟨hz, hcut, hv⟩, a, ha, hneg, u, hu, hlt⟩
  choose i z hz a ha hneg u hu hlt using bad
  obtain ⟨ψ, hψ, K, hbound⟩ := along i z hz
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨q, hq, hlq⟩ := (hbound.and (hreal.eventually_ge_atTop K)).exists
  have hup := hq (a (ψ q)) (ha (ψ q)) (hneg (ψ q)) (u (ψ q)) (hu (ψ q))
  have hlow := hlt (ψ q)
  have hK : K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) ≤
      (((ψ q : ℕ) : ℝ) + 1) * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

/-- **The deleted children of one family on the inner part at a power, at numbers read from the chain.** As
`zeroSubtreeChildValueDecayInnerPast_at_of_chain_reads`, at a power `K₁` at least `2` at most the side powers of the
selected geometries of every upgrade of every zero-leaf chain on the certified families at the band. -/
theorem zeroSubtreeChildValueDecayInnerPastPower_of_chain_reads (D : PacketData C)
    (positive : C.tree.array.IsPositive) (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0)
    (successors : PacketSuccessorFamilies D) {R₀ : PacketRequest m n k b} (no_joins : R₀.retainedJoins = ∅)
    (rootItems : ∀ U, PacketRequest.NewItemDomain C R₀
      (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U)
    (fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
      R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
        c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
        ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
          BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε))
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (hp : t.band.val + 1 < m) (hzero : t.prefixValues = 0) (D₀ Lc θ A₁ K₁ c₀ : ℝ) (hK₁ : 2 ≤ K₁)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room t.sign t.band).domain) →
      (∀ q, 0 ≤ signedHeight t.sign (z q)) →
      (∀ q, signedHeight t.sign (z q) ≤ ((A.test (i q)).geometry.room t.sign t.band).side (z q).re) →
      (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧
        D.uniform_forward_anchors.certified R₀ S ∧
        (∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m) (side : ℝ),
          WithinControls S.family K H side) ∧
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
        (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          t.sign t.band (z (ψ q)))
    (reads : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
      (U : UniformChildUpgrade (chain.node t.band) c),
      (∀ q, ((U.upgrade q).selected.geometry.room t.sign t.band).domain ⊆
          ((S.family.test q).geometry.room t.sign t.band).domain ∧
        ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room t.sign t.band).domain,
          ((U.upgrade q).selected.geometry.determination t.sign t.band).logarithm l w =
            ((S.family.test q).geometry.determination t.sign t.band).logarithm l w) ∧
      (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon t.band ≤ e) ∧
      ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
        (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
        (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
          (S.family.test q).path.referenceLog l' u) →
        (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
        ((chain.node t.band).member q).test.geometry.commonStart < u ∧
          (U.upgrade q).far.threshold.Ready ((chain.node t.band).member q).test.path u)
    (numbers : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
      (U : UniformChildUpgrade (chain.node t.band) c),
      θ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision ∧
        ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower) :
    ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPastPower A E t (B.transition t ht).truncation.terms
      θ A₁ K₁ c₀ ((q : ℝ) + 1) (leafThreshold B.threshold q) D₀ := by
  classical
  apply zeroSubtreeChildValueDecayInnerPastPower_of_sequences A E t _ θ A₁ K₁ c₀ (leafThreshold B.threshold) D₀
  intro i z hz
  have hzB : ∀ q, z q ∈ (A.test (i q)).admittedRegion B.threshold t.sign t.band .fringe := fun q =>
    ⟨(hz q).1.1, (hz q).1.2.1, fun e he => (hz q).1.2.2 e (List.mem_append_left _ he)⟩
  have hlev : ∀ q : ℕ, (fullLevels (m := m) (q : ℝ)).Ready (A.test (i q)).path (z q).re := fun q e he =>
    (hz q).1.2.2 e (List.mem_append_right _ he)
  have hdomA : ∀ q, z q ∈ ((A.test (i q)).geometry.room t.sign t.band).domain := fun q => (hz q).1.1.1
  have hside : ∀ q, signedHeight t.sign (z q) ≤ ((A.test (i q)).geometry.room t.sign t.band).side (z q).re :=
    fun q => (hz q).1.1.2.2
  have h0 : ∀ q, 0 ≤ signedHeight t.sign (z q) := by
    intro q
    have hst : ((A.test (i q)).geometry.room t.sign t.band).start < (z q).re := (hdomA q).1
    have hsmall := ((A.test (i q)).geometry.room t.sign t.band).collar_small (z q).re hst
    have := (hz q).1.1.2.1
    linarith
  have hH' : ∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re := by
    intro H' hgap
    obtain ⟨L₀, hL₀⟩ := exists_comparison_bound H'.comparisons
    have hnat : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually_ge_atTop L₀] with q hq
    obtain ⟨l1, l2, l3, l4⟩ := fullLevels_ready (hlev q)
    exact ready_of_levels hgap (fun e he => (hL₀ e he).trans hq) l1 l2 l3 l4
  obtain ⟨ψ, S, hψ, hcert, hW, hanch, hLc, hcl⟩ :=
    through i z hdomA h0 hside (Filter.Eventually.of_forall fun q => (hz q).2.1) hH'
  obtain ⟨chain, hU⟩ := exists_zeroLeaf_chain D positive paired successors R₀ S hcert no_joins hanch rootItems fits
  have hpre : prefixCoefficients (exponentCoordinates m 0) t.band = t.prefixValues := by
    rw [hzero, exponentCoordinates_zero_exponent]
    exact funext fun _ => rfl
  let upgrades : ∀ c, c ∈ C.tree.children t.sign t.band t.prefixValues → c < 0 →
      UniformChildUpgrade (chain.node t.band) c := fun c hc hneg =>
    Classical.choice (hU t.band hp t.sign c (by rw [← hzero]; exact hc) hneg)
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have levels4 : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i (ψ q))).path.rate l (z (ψ q)).re) ∧
      (∀ l, L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re) ∧
      (∀ l l' : Fin m, l < l' → L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
        (A.test (i (ψ q))).path.referenceLog l' (z (ψ q)).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i (ψ q))).path.rate l (z (ψ q)).re -
        (A.test (i (ψ q))).path.rate l' (z (ψ q)).re := by
    intro L
    filter_upwards [hreal.eventually_ge_atTop L] with q hq
    obtain ⟨l1, l2, l3, l4⟩ := fullLevels_ready (hlev (ψ q))
    exact ⟨fun l => hq.trans (l1 l), fun l => hq.trans (l2 l), fun l l' h => hq.trans (l3 l l' h),
      fun l l' h => hq.trans (l4 l l' h)⟩
  have farψ : Tendsto (fun q => (z (ψ q)).re) atTop atTop :=
    tendsto_atTop_mono hLc (tendsto_atTop_add_const_right _ Lc S.anchors_far)
  obtain ⟨Kc, Hc, sidec, hWc⟩ := hW
  have bufferUp : ∃ Bf : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ Bf :=
    ⟨Kc.bufferPower, fun q => (hWc.2.2.2.2 q).2.1⟩
  refine childValueDecayAlongAt_of_chain chain A E t _ i z ψ hψ hp hpre hcl ?_ ?_ upgrades
    (fun c hc hneg => (numbers S chain c (upgrades c hc hneg)).2.2.1) ?_
  · intro q a ha _
    exact ((B.transition t ht).evaluation (i (ψ q))).atom_domains _
      (mem_atoms_transition_child t.sign t.band t.prefixValues _ (Finset.mem_toList.mpr ha)) (hzB (ψ q))
  · exact fun q => joinCost_nonneg_of_mem_room _ (hdomA (ψ q))
  · intro c hc hneg
    obtain ⟨keeps, epsUp, L, hL⟩ := reads S chain c (upgrades c hc hneg)
    have key : ∀ᶠ q in atTop,
        ((chain.node t.band).member q).test.geometry.commonStart < (z (ψ q)).re ∧
        ((upgrades c hc hneg).upgrade q).far.threshold.Ready ((chain.node t.band).member q).test.path
          (z (ψ q)).re := by
      filter_upwards [farψ.eventually_ge_atTop L, levels4 L] with q hu hlv
      obtain ⟨-, -, hrates, hlogs, -⟩ := hcl q
      obtain ⟨v1, v2, v3, v4⟩ := hlv
      exact hL q _ (hLc q) hu (fun l => by rw [hrates l]; exact v1 l) (fun l => by rw [hlogs l]; exact v2 l)
        (fun l l' h => by rw [hlogs l, hlogs l']; exact v3 l l' h)
        (fun l l' h => by rw [hrates l, hrates l']; exact v4 l l' h)
    exact UniformChildUpgrade.placed_eventually_power chain hp (upgrades c hc hneg) A E i z ψ
      (fun q => hdomA (ψ q)) (fun q => h0 (ψ q)) (fun q => (hz (ψ q)).2.2)
      (fun L => (levels4 L).mono fun q h => ⟨h.1, h.2.1, h.2.2.1⟩) farψ hcl keeps epsUp bufferUp
      (key.mono fun q h => h.1) (key.mono fun q h => h.2) (numbers S chain c (upgrades c hc hneg)).1
      (numbers S chain c (upgrades c hc hneg)).2.1 hK₁ (numbers S chain c (upgrades c hc hneg)).2.2.2

/-- **The value leaf of one family from the certificate through points, at numbers and a power read from the chain.**
As `zeroSubtreeChildValueDecayInnerPast_at_of_certifiedThrough`, on the inner part at a power `K₁` at least `2` at most
the side powers of the selected geometries of the upgrades. -/
theorem zeroSubtreeChildValueDecayInnerPastPower_of_certifiedThrough (D : PacketData C)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (hCT : CertifiedThrough D mark)
    (positive : C.tree.array.IsPositive) (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0)
    (successors : PacketSuccessorFamilies D) (L₀ : PacketRequest m n k b) (hL₀ : L₀.retainedJoins = ∅) :
    ∃ (R₀ : PacketRequest m n k b) (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
      IsOpen N ∧ (fun j => (b j : ℂ)) ∈ N ∧ (∀ j, 0 < θ j) ∧ L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧
      ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ N →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
        (controls : FamilyControls m), A.WithinControls controls → D.carrier.Carries A →
        (∀ i, (E i).lift = mark (A.test i).path.freeLog) →
      ∀ (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ W.transitions)
        (_hp : t.band.val + 1 < m) (_hzero : t.prefixValues = 0) (Lc θ₁ A₁ K₁ c₀ : ℝ) (_hK₁ : 2 ≤ K₁)
        (_rootItems : ∀ U, PacketRequest.NewItemDomain C R₀
          (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U)
        (_fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
          R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
            c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
            ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
          BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε))
        (_reads : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
          (U : UniformChildUpgrade (chain.node t.band) c),
          (∀ q, ((U.upgrade q).selected.geometry.room t.sign t.band).domain ⊆
              ((S.family.test q).geometry.room t.sign t.band).domain ∧
            ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room t.sign t.band).domain,
              ((U.upgrade q).selected.geometry.determination t.sign t.band).logarithm l w =
                ((S.family.test q).geometry.determination t.sign t.band).logarithm l w) ∧
          (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon t.band ≤ e) ∧
          ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
            (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
            (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
              (S.family.test q).path.referenceLog l' u) →
            (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
            ((chain.node t.band).member q).test.geometry.commonStart < u ∧
              (U.upgrade q).far.threshold.Ready ((chain.node t.band).member q).test.path u)
        (_numbers : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
          (U : UniformChildUpgrade (chain.node t.band) c),
          θ₁ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision ∧
        ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower),
      ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPastPower A E t (B.transition t ht).truncation.terms
        θ₁ A₁ K₁ c₀ ((q : ℝ) + 1) (leafThreshold B.threshold q) (Dfix + 2 * max Lc 0) := by
  obtain ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, hW⟩ := hCT L₀ hL₀
  refine ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, ?_⟩
  intro W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B t ht hp hzero Lc θ₁ A₁ K₁ c₀ hK₁ rootItems fits reads
    numbers
  obtain ⟨K, H, hKH⟩ := hW W hj1 hj2 hs hε hNW ι A (fun i => (E i).lift) controls hctrl hcarry hlift
  refine zeroSubtreeChildValueDecayInnerPastPower_of_chain_reads D positive paired successors hjoin rootItems fits A E B
    ht hp hzero (Dfix + 2 * max Lc 0) Lc θ₁ A₁ K₁ c₀ hK₁ ?_ reads numbers
  intro i z h1 h2 h3 h4 h5
  obtain ⟨ψ, S, hψ, hc, -, -, hWS, hanch, hLc, hcl⟩ := hKH Lc t.sign t.band i z h1 h2 h3 h4 h5
  exact ⟨ψ, S, hψ, hc, ⟨K, H, side, hWS⟩, hanch, hLc, hcl⟩

/-- **The value leaf of one family from the certificate and nested rooms of the chain, at numbers and a power read
from the chain.** As `zeroSubtreeChildValueDecayInnerPastPower_of_certifiedThrough`, with `NestedChainReads` at the
band. -/
theorem zeroSubtreeChildValueDecayInnerPastPower_of_nested (D : PacketData C)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (hCT : CertifiedThrough D mark)
    (positive : C.tree.array.IsPositive) (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0)
    (successors : PacketSuccessorFamilies D) (L₀ : PacketRequest m n k b) (hL₀ : L₀.retainedJoins = ∅) :
    ∃ (R₀ : PacketRequest m n k b) (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
      IsOpen N ∧ (fun j => (b j : ℂ)) ∈ N ∧ (∀ j, 0 < θ j) ∧ L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧
      ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ N →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
        (controls : FamilyControls m), A.WithinControls controls → D.carrier.Carries A →
        (∀ i, (E i).lift = mark (A.test i).path.freeLog) →
      ∀ (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ W.transitions)
        (_hp : t.band.val + 1 < m) (_hzero : t.prefixValues = 0) (Lc θ₁ A₁ K₁ c₀ : ℝ) (_hK₁ : 2 ≤ K₁)
        (_rootItems : ∀ U, PacketRequest.NewItemDomain C R₀
          (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U)
        (_fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
          R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
            c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
            ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
          BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε))
        (_reads : NestedChainReads D R₀ t.sign t.band Lc)
        (_numbers : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (c : ℝ)
          (U : UniformChildUpgrade (chain.node t.band) c),
          θ₁ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision ∧
        ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower),
      ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPastPower A E t (B.transition t ht).truncation.terms
        θ₁ A₁ K₁ c₀ ((q : ℝ) + 1) (leafThreshold B.threshold q) (Dfix + 2 * max Lc 0) := by
  obtain ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, hW⟩ :=
    zeroSubtreeChildValueDecayInnerPastPower_of_certifiedThrough D mark hCT positive paired successors L₀ hL₀
  refine ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, ?_⟩
  intro W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B t ht hp hzero Lc θ₁ A₁ K₁ c₀ hK₁ rootItems fits reads
    numbers
  exact hW W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B ht hp hzero Lc θ₁ A₁ K₁ c₀ hK₁ rootItems fits
    reads.reads
    numbers

/-- **The value leaf of one family at a power with its reads before the requests.** As
`zeroSubtreeChildValueDecayInnerPast_before`, on the inner part at a power `K₁` at least `2` which is at most the side
powers of the selected geometries of every upgrade of every zero-leaf chain on the certified families at `R₀`: the
power is a number read from the chains at `R₀`, fixed before the request of the family read. -/
theorem zeroSubtreeChildValueDecayInnerPastPower_before (D : PacketData C)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (hCT : CertifiedThrough D mark)
    (positive : C.tree.array.IsPositive) (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0)
    (successors : PacketSuccessorFamilies D) (L₀ : PacketRequest m n k b) (hL₀ : L₀.retainedJoins = ∅) :
    ∃ (R₀ : PacketRequest m n k b) (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
      IsOpen N ∧ (fun j => (b j : ℂ)) ∈ N ∧ (∀ j, 0 < θ j) ∧ L₀.Refines R₀ ∧ R₀.retainedJoins = ∅ ∧
      ∀ (Lc θ₁ A₁ K₁ c₀ : ℝ), 2 ≤ K₁ →
        (∀ U, PacketRequest.NewItemDomain C R₀
          (firstLeafRootRequest F R₀ (exponentCoordinates m 0)) U → closure R₀.ordinary.larger ⊆ U) →
        (∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
          R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
            c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
            ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
          BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε)) →
        (∀ sign (p : Fin m), NestedChainReads D R₀ sign p Lc) →
        (∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D 0 S) (p : Fin m) (c : ℝ)
          (U : UniformChildUpgrade (chain.node p) c),
          θ₁ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision ∧
        ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower) →
      ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ N →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
        (controls : FamilyControls m), A.WithinControls controls → D.carrier.Carries A →
        (∀ i, (E i).lift = mark (A.test i).path.freeLog) →
      ∀ (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ W.transitions),
        t.band.val + 1 < m → t.prefixValues = 0 →
      ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPastPower A E t (B.transition t ht).truncation.terms
        θ₁ A₁ K₁ c₀ ((q : ℝ) + 1) (leafThreshold B.threshold q) (Dfix + 2 * max Lc 0) := by
  obtain ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, hW⟩ :=
    zeroSubtreeChildValueDecayInnerPastPower_of_nested D mark hCT positive paired successors L₀ hL₀
  refine ⟨R₀, N, jets, side, θ, Dfix, hN, hb, hθ, href, hjoin, ?_⟩
  intro Lc θ₁ A₁ K₁ c₀ hK₁ rootItems fits reads numbers W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B t ht hp
    hzero
  exact hW W hj1 hj2 hs hε hNW ι A E controls hctrl hcarry hlift B ht hp hzero Lc θ₁ A₁ K₁ c₀ hK₁ rootItems fits
    (reads t.sign t.band) (fun S chain c U => numbers S chain t.band c U)

/-- In a controlled family one threshold in the logarithm expressions of the family puts the reference logarithms of
every band at least `L`. -/
theorem exists_far_log_ge (A : ControlledPacketTests F b R ι) (L : ℝ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ i u, H.Ready (A.test i).path u → ∀ j, L ≤ (A.test i).path.referenceLog j u := by
  refine ⟨⟨(List.finRange m).map fun j => (RateExpression.logarithm j, L)⟩, fun e he => ?_, fun i u ready j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨d, hd, same⟩ := A.logarithm_comparisons j
    exact ⟨d, hd, same.symm⟩
  · have h := ready _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    change L ≤ (A.test i).path.referenceLog j u at h
    exact h

/-- In a controlled family one logarithm threshold puts the points of the forward range where the common flag error is
below a given positive number. -/
theorem exists_far_error_lt (A : ControlledPacketTests F b R ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).fringe →
      (A.test i).workingAnchor - R.backstep ≤ z.re → H.Ready (A.test i).path z.re →
      (A.test i).geometry.error.value z.re < ε := by
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (eventually_lt_nhds hε))
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨⟨[]⟩, fun e he => by simp at he, fun i sign j => j.elim0⟩
  let s : Fin m := ⟨m - 1, by omega⟩
  refine ⟨⟨[(RateExpression.logarithm s, Real.exp U)]⟩, fun e he => ?_, fun i sign j z hz hback ready => ?_⟩
  · rw [List.mem_singleton] at he
    subst he
    obtain ⟨d, hd, same⟩ := A.logarithm_comparisons s
    exact ⟨d, hd, same.symm⟩
  have h1 := ready _ (List.mem_singleton_self _)
  change Real.exp U ≤ (A.test i).path.referenceLog s z.re at h1
  have hsmall : (A.test i).path.smallestNode = s := by
    have := (A.test i).path.smallest_last
    exact Fin.ext (by simp only [s]; omega)
  have hstart : (A.test i).path.start < z.re := by
    have := hz.1.1
    rw [(A.test i).geometry.common_start sign j] at this
    exact lt_of_le_of_lt (A.test i).geometry.path_start this
  rw [← hsmall, (A.test i).path.smallest_log z.re hstart] at h1
  have hU' : U ≤ z.re := Real.exp_le_exp.mp h1
  exact (A.geometry_error_bound i z.re hback).trans_lt (hU z.re hU')

/-- **The cleaned transition past a distance from the cut, from the leaf on the inner part at a power.** As
`cleanedTransitionPast_of_inner`, with the leaf on the inner part at `θ`, `A₁` and a power `K₁ ≤ 4`, once the side
powers of the family are at most `K₁` instead of `2`. -/
theorem cleanedTransitionPast_of_inner_power {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) {θ A₁ K₁ c₀ K₀ θ' κ D₀ : ℝ} {H₀ : RateThreshold m} (hc₀ : 0 ≤ c₀) (hK₀ : 0 ≤ K₀)
    (H₀_expressions : ∀ e ∈ H₀.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (decay : ZeroSubtreeChildDecayInnerPastPower A E t (B.transition t ht).truncation.terms θ A₁ K₁ c₀ K₀ H₀ D₀)
    (hκ : ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 → t.budget + 1 - a ≤ κ)
    (angles : ∀ i, (A.test i).geometry.epsilon t.band ≤ θ') (hθθ : 2 * θ' ≤ θ) (hθ : 2 * θ' * κ ≤ c₀)
    (weights : ∀ i, A₁ ≤ (A.test i).geometry.sideWeight) (powers : ∀ i, (A.test i).geometry.sidePower ≤ K₁)
    (hK4 : K₁ ≤ 4) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      CleanedTransitionPast A E t (B.transition t ht).truncation.terms K H D₀ := by
  obtain ⟨He, He_expr, herr⟩ := exists_far_error_lt A (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨Hl, Hl_expr, hlog⟩ := exists_far_log_ge A 11
  let H₁ : RateThreshold m := ⟨H₀.comparisons ++ (He.comparisons ++ Hl.comparisons)⟩
  refine cleanedTransitionPast_of_childDecay B ht (H₀ := H₁) hc₀ hK₀ ?_ D₀ ?_ hκ angles hθ
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact H₀_expressions e h1
    · rcases List.mem_append.mp h2 with h3 | h4
      · exact He_expr e h3
      · exact Hl_expr e h4
  · intro i z hz hpast a ha hneg u hu
    obtain ⟨fringe, back, ready⟩ := hz
    have r0 : H₀.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
    have re : He.Ready (A.test i).path z.re := fun e he =>
      ready e (List.mem_append_right _ (List.mem_append_left _ he))
    have rl : Hl.Ready (A.test i).path z.re := fun e he =>
      ready e (List.mem_append_right _ (List.mem_append_right _ he))
    have hlt := herr i t.sign t.band z fringe back re
    have hinner : InnerVerticalAt (A.test i) θ A₁ K₁ t.sign t.band z :=
      innerVerticalAt_of_mem_fringe (A.test i) fringe hlt.le (hlog i z.re rl t.band) (by linarith [angles i])
        (weights i) (powers i) hK4
    exact decay i z ⟨fringe, back, r0⟩ hpast hinner a ha hneg u hu

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.exists_far_log_ge
#print axioms Hilbert16.CleanRoom.Cleanup.exists_far_error_lt
#print axioms Hilbert16.CleanRoom.Cleanup.cleanedTransitionPast_of_inner_power
#print axioms Hilbert16.CleanRoom.Cleanup.ZeroSubtreeChildValueDecayInnerPastPower
#print axioms Hilbert16.CleanRoom.Cleanup.ZeroSubtreeChildDecayInnerPastPower
#print axioms Hilbert16.CleanRoom.Cleanup.ZeroSubtreeChildDecayInnerPastPower.value
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.placed_eventually_power
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPastPower_of_sequences
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildDecayInnerPastPower_of_sequences
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPastPower_of_chain_reads
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPastPower_of_certifiedThrough
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPastPower_of_nested
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPastPower_before
