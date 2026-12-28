import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveZeroLeafChain
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAlong
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafPower
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The value leaf of one family at a label under a negative prefix

The values part of the premise of the induction on words asks the raw values at the read first-negative labels of the
band, not only at the deleted children of the zero prefix. A first-negative label `α` at the level `p + 1` is the child
`α p` of its prefix at band `p`. Take a vector `x` of the flag exponents which is first-negative, has the prefix of `α`
before `p` and exceeds `α p` at `p`. In a packet whose coefficients vanish at the exponents below zero, every earlier
child of every prefix of `x` has a zero subtree (`earlier_zeroSubtree_of_firstNegative`): its exponents are below zero.
So the uniform leaf chain along `x` exists on every certified family (`exists_uniform_leaf_chain_of_zero_earlier`),
and its node at band `p` upgrades the earlier child `α p`. The placement on the selected fringes of that upgrade is the
one of the zero-leaf chain, at any exponent (`UniformChildUpgrade.placed_eventually_exponent`); then the value at `α`
decays at the precision of the upgrade along the sequences, and by contradiction one level serves the family
(`labelValueDecayInnerPastPower_of_chain_reads`). The reads are those of the zero leaf, on the chains along `x`.
Source: `03-separation.tex:1065–1116,1211–1299,1336–1427`; `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology Nat

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The contour state of an upgrade along a leaf chain at any exponent has the reference logarithms of the certified
test. -/
theorem UniformChildUpgrade.contour_referenceLog_at_node {D : PacketData C} {p : Fin m} {ell : Space m}
    {R₀ : PacketRequest m n k b} {S : ControlledHistoryFamily D R₀} (P : UniformPrefixFamily D p ell)
    {c : ℝ} (U : UniformChildUpgrade P c) (q : ℕ)
    (same : SamePacketPath (S.family.test q) (P.source.family.test q)) :
    ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).path.referenceLog =
      (S.family.test q).path.referenceLog := by
  have h1 := (U.upgrade q).contour_path.2.1
  rw [← h1, UniformPrefixFamily.member_path]
  exact same.2.1.symm

theorem UniformChildUpgrade.contour_referenceLog_exponent {D : PacketData C} {ν : Retest.FlagExponent m}
    {R₀ : PacketRequest m n k b} {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D ν S) (p : Fin m)
    {c : ℝ} (U : UniformChildUpgrade (chain.node p) c) (q : ℕ) :
    ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).path.referenceLog =
      (S.family.test q).path.referenceLog :=
  UniformChildUpgrade.contour_referenceLog_at_node (S := S) (chain.node p) U q (chain.same_path p q)

/-- Place points on a sequence of selected earlier-child fringes using
the certified determinations and the uniform bounds of those fringes. -/
theorem EarlierChildUpgrade.placed_eventually_at_points {D : PacketData C} {p : Fin m} {ell : Space m}
    {R₀ : PacketRequest m n k b} {S : ControlledHistoryFamily D R₀}
    (member : ℕ → SelectedCoupledPrefix D.pathSupply p ell) (hp : p.val + 1 < m)
    {c : ℝ} (U : ∀ q, EarlierChildUpgrade (member q) c)
    (reference : ∀ q, (member q).test.path.referenceLog = (S.family.test q).path.referenceLog)
    (error : VanishingModulus)
    (selectedError : ∀ q u, (U q).selected.geometry.commonStart < u →
      (U q).selected.geometry.error.value u ≤ error.value u)
    (weight : ℝ) (selectedWeight : ∀ q, (U q).selected.geometry.sideWeight ≤ weight)
    {W : PacketRequest m n k b} {ι : Type}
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
    (cert : ∀ q, CertifiedValuePointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
      sign p (z (ψ q)))
    (keeps : ∀ q, ((U q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain ∧
      ∀ l, ∀ w ∈ ((U q).selected.geometry.room sign p).domain,
        ((U q).selected.geometry.determination sign p).logarithm l w =
          ((S.family.test q).geometry.determination sign p).logarithm l w)
    (epsUp : ∃ e : ℝ, ∀ q, (U q).selected.geometry.epsilon p ≤ e)
    (bufferUp : ∃ B : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ B)
    (start : ∀ᶠ q in atTop, (member q).test.geometry.commonStart < (z (ψ q)).re)
    (ready : ∀ᶠ q in atTop, (U q).far.threshold.Ready (member q).test.path (z (ψ q)).re)
    (hθ : ∀ q, θ ≤ (U q).selected.geometry.epsilon p / 2) (hA : ∀ q, (U q).selected.geometry.sideWeight + 3 ≤ A₁) (hK₁ : 2 ≤ K₁)
    (hpow : ∀ q, K₁ ≤ (U q).selected.geometry.sidePower) :
    ∀ᶠ q in atTop,
      z (ψ q) ∈ ((U q).selected.geometry.room sign p).fringe ∧
      ((U q).selected.geometry.room sign p).good (z (ψ q)).re +
          ((U q).selected.geometry.room sign p).collarWidth (z (ψ q)).re < signedHeight sign (z (ψ q)) ∧
      (U q).far.threshold.Ready (member q).test.path (z (ψ q)).re := by
  obtain ⟨e, he⟩ := epsUp
  obtain ⟨B, hB⟩ := bufferUp
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos p
  set sb : ℝ := max weight 1 with hsb
  have hsb1 : 1 ≤ sb := le_max_right _ _
  have hpos : 0 < 4 * (m : ℝ) * sb := by positivity
  set Lstar : ℝ := max (max 11 (Real.log (4 * m * sb) + 1 / 5))
    (max (2 * e) (max 1 (2 ^ B * ((B + 1)! : ℝ)))) with hLstar
  have herr : ∀ᶠ q in atTop, error.value (z (ψ q)).re ≤ 1 / 10 :=
    far.eventually (error.tends_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  filter_upwards [levels Lstar, start, ready, herr] with q hlev hst hrd herrq
  obtain ⟨hrateL, hlogL, hgapL⟩ := hlev
  obtain ⟨hin, hlift, hrates, hlogs, hzT, herrT⟩ := cert q
  obtain ⟨rooms, logs⟩ := keeps q
  have hL11 : 11 ≤ Lstar := (le_max_left _ _).trans (le_max_left _ _)
  have hLg : Real.log (4 * m * sb) + 1 / 5 ≤ Lstar := (le_max_right _ _).trans (le_max_left _ _)
  have hLe : 2 * e ≤ Lstar := (le_max_left _ _).trans (le_max_right _ _)
  have hL1 : 1 ≤ Lstar := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hLb : 2 ^ B * ((B + 1)! : ℝ) ≤ Lstar :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  -- the selected geometry is past its start
  have hstX : (U q).selected.geometry.commonStart < (z (ψ q)).re := by
    rw [← (U q).selected.geometry.common_start sign p]
    exact (U q).selected_ready (z (ψ q)).re hst hrd sign p
  have errX : (U q).selected.geometry.error.value (z (ψ q)).re ≤ 1 / 10 :=
    (selectedError q _ hstX).trans herrq
  have rateX : ((D.pathSupply.state (U q).contourHistory).family.test ()).path.rate p (z (ψ q)).re =
      (S.family.test q).path.rate p (z (ψ q)).re := by
    unfold FreePath.rate
    rw [← (U q).contour_path.2.1, reference q]
  have rateεX : 2 * (U q).selected.geometry.epsilon p ≤
      ((D.pathSupply.state (U q).contourHistory).family.test ()).path.rate p (z (ψ q)).re := by
    rw [rateX, hrates p]
    linarith [he q, hrateL p]
  have logT : 11 ≤ (S.family.test q).path.referenceLog p (z (ψ q)).re := by
    rw [hlogs p]
    linarith [hlogL p]
  have hsw : (U q).selected.geometry.sideWeight ≤ sb := (selectedWeight q).trans (le_max_left _ _)
  have hsw0 : 0 ≤ (U q).selected.geometry.sideWeight :=
    (U q).selected.geometry.sideWeight_positive.le
  have gapT : ∀ l, p < l → 4 * m * (U q).selected.geometry.sideWeight *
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
    calc 4 * m * (U q).selected.geometry.sideWeight *
          Real.exp ((A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
            (A.test (i (ψ q))).path.referenceLog p (z (ψ q)).re + 1 / 5)
        ≤ 4 * m * sb * (4 * m * sb)⁻¹ := by
          apply mul_le_mul (by nlinarith) hexp hE0.le hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'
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
  have large : (U q).selected.geometry.error.value (z (ψ q)).re + 1 <
      (A₁ - (U q).selected.geometry.sideWeight) * ∑ l ∈ Finset.univ.filter (p < ·),
        (((S.family.test q).geometry.determination sign p).scale l (z (ψ q))).re := by
    have hfac : 3 ≤ A₁ - (U q).selected.geometry.sideWeight := by linarith [hA q]
    nlinarith
  exact EarlierChildUpgrade.placed_at_base (U q) (E (i (ψ q))) (S.evaluation q) (hzO q) (h0 q) (inner q) hK₁
    (hpow q) hzT hin hlift
    (hrates p) herrT logT gapT hst hrd rooms logs rateX (hθ q) errX rateεX large

/-- **The placement along a sequence along a leaf chain at any exponent.** As
`UniformChildUpgrade.placed_eventually_power`, for an upgrade at a node of a leaf chain at an exponent `ν`. -/
theorem UniformChildUpgrade.placed_eventually_at_node {D : PacketData C} {p : Fin m} {ell : Space m}
    {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (P : UniformPrefixFamily D p ell)
    (same : ∀ q, SamePacketPath (S.family.test q) (P.source.family.test q)) (hp : p.val + 1 < m)
    {c : ℝ} (U : UniformChildUpgrade P c) {W : PacketRequest m n k b} {ι : Type}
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
    (start : ∀ᶠ q in atTop, (P.member q).test.geometry.commonStart < (z (ψ q)).re)
    (ready : ∀ᶠ q in atTop, (U.upgrade q).far.threshold.Ready (P.member q).test.path (z (ψ q)).re)
    (hθ : θ ≤ U.epsilon / 2) (hA : ∀ q, (U.upgrade q).selected.geometry.sideWeight + 3 ≤ A₁) (hK₁ : 2 ≤ K₁)
    (hpow : ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower) :
    ∀ᶠ q in atTop,
      z (ψ q) ∈ ((U.upgrade q).selected.geometry.room sign p).fringe ∧
      ((U.upgrade q).selected.geometry.room sign p).good (z (ψ q)).re +
          ((U.upgrade q).selected.geometry.room sign p).collarWidth (z (ψ q)).re < signedHeight sign (z (ψ q)) ∧
      (U.upgrade q).far.threshold.Ready (P.member q).test.path (z (ψ q)).re := by
  refine EarlierChildUpgrade.placed_eventually_at_points (S := S) P.member hp U.upgrade
    (fun q => ?_) U.selectedError U.selected_error U.selectedBound U.selected_weight
    A E i z ψ hzO h0 inner levels far (fun q => (cert q).valueClauses) keeps epsUp bufferUp start ready
    (fun q => hθ.trans (div_le_div_of_nonneg_right (U.epsilon_bound q) two_pos.le)) hA hK₁ hpow
  rw [UniformPrefixFamily.member_path]
  exact (same q).2.1.symm

theorem UniformChildUpgrade.placed_eventually_exponent {D : PacketData C} {ν : Retest.FlagExponent m}
    {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D ν S) {p : Fin m} (hp : p.val + 1 < m)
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
    (hθ : θ ≤ U.epsilon / 2) (hA : ∀ q, (U.upgrade q).selected.geometry.sideWeight + 3 ≤ A₁) (hK₁ : 2 ≤ K₁)
    (hpow : ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower) :
    ∀ᶠ q in atTop,
      z (ψ q) ∈ ((U.upgrade q).selected.geometry.room sign p).fringe ∧
      ((U.upgrade q).selected.geometry.room sign p).good (z (ψ q)).re +
          ((U.upgrade q).selected.geometry.room sign p).collarWidth (z (ψ q)).re < signedHeight sign (z (ψ q)) ∧
      (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path (z (ψ q)).re :=
  UniformChildUpgrade.placed_eventually_at_node (S := S) (chain.node p) (chain.same_path p) hp U
    A E i z ψ hzO h0 inner levels far cert keeps epsUp bufferUp start ready hθ hA hK₁ hpow

/-- **The constant of one family at one label by contradiction.** If along every sequence of members and points of the
inner parts at `θ`, `A₁` and `K₁`, past the levels `H q` and at least `D₀` past the cuts, the raw at the label decays in
value at the rate `c₀` along a subsequence, then one level `q` serves the family with the constant `q + 1`. -/
theorem labelValueDecayInnerPastPowerFrom_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (sign : Bool) (p : Fin m) (label : PacketLabel m) (θ A₁ K₁ c₀ : ℝ)
    (H : ℕ → RateThreshold m) (cut : ι → ℝ) (D₀ : ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) sign p .fringe ∧
        cut (i q) + D₀ ≤ (z q).re ∧
        InnerVerticalAt (A.test (i q)) θ A₁ K₁ sign p (z q)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : ℝ, ∀ᶠ q in atTop,
        ‖((E (i (ψ q))).raw sign label).jet [] (z (ψ q))‖ ≤
          K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom A E sign p label θ A₁ K₁ c₀ ((q : ℝ) + 1) (H q) cut D₀ := by
  by_contra hno
  push_neg at hno
  have bad : ∀ q : ℕ, ∃ (i : ι) (z : ℂ), (z ∈ (A.test i).admittedRegion (H q) sign p .fringe ∧
      cut i + D₀ ≤ z.re ∧ InnerVerticalAt (A.test i) θ A₁ K₁ sign p z) ∧
      ((q : ℝ) + 1) * Real.exp (-c₀ * (A.test i).path.joinCost p z.re) < ‖((E i).raw sign label).jet [] z‖ := by
    intro q
    have hq := hno q
    unfold LabelValueDecayInnerPastPowerFrom at hq
    push_neg at hq
    obtain ⟨i, z, hz, hcut, hv, hlt⟩ := hq
    exact ⟨i, z, ⟨hz, hcut, hv⟩, hlt⟩
  choose i z hz hlt using bad
  obtain ⟨ψ, hψ, K, hbound⟩ := along i z hz
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨q, hq, hlq⟩ := (hbound.and (hreal.eventually_ge_atTop K)).exists
  have hlow := hlt (ψ q)
  have hK : K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re) ≤
      (((ψ q : ℕ) : ℝ) + 1) * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

/-- The estimate measured from the cuts of the evaluated family. -/
theorem labelValueDecayInnerPastPower_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (sign : Bool) (p : Fin m) (label : PacketLabel m) (θ A₁ K₁ c₀ : ℝ)
    (H : ℕ → RateThreshold m) (D₀ : ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) sign p .fringe ∧
        (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
        InnerVerticalAt (A.test (i q)) θ A₁ K₁ sign p (z q)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : ℝ, ∀ᶠ q in atTop,
        ‖((E (i (ψ q))).raw sign label).jet [] (z (ψ q))‖ ≤
          K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPower A E sign p label θ A₁ K₁ c₀ ((q : ℝ) + 1) (H q) D₀ :=
  labelValueDecayInnerPastPowerFrom_of_sequences A E sign p label θ A₁ K₁ c₀ H
    (fun i => (A.test i).workingAnchor - R.backstep) D₀ along

/-- At the chosen upgrade the selected room lies inside the certified room with the same logarithms. The angles
are bounded above, and the member starts and far thresholds are passed once the levels and the lead are large enough.
Source: `03-separation.tex:91–112,1065–1116,1211–1299,1336–1427`; `04-calculus.tex:494–532`. -/
def LabelUpgradeReadsOnNode {D : PacketData C} {p : Fin m} {ell : Space m} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (P : UniformPrefixFamily D p ell) {c : ℝ}
    (U : UniformChildUpgrade P c) (sign : Bool) (Lc : ℝ) : Prop :=
  (∀ q, ((U.upgrade q).selected.geometry.room sign p).domain ⊆
      ((S.family.test q).geometry.room sign p).domain ∧
    ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
      ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
        ((S.family.test q).geometry.determination sign p).logarithm l w) ∧
  (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon p ≤ e) ∧
  ∃ L : ℝ, ∀ᶠ q in atTop, ∀ u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
    (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
    (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
      (S.family.test q).path.referenceLog l' u) →
    (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
    (P.member q).test.geometry.commonStart < u ∧
      (U.upgrade q).far.threshold.Ready (P.member q).test.path u

def LabelUpgradeReads {D : PacketData C} {ν : Retest.FlagExponent m} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D ν S) {p : Fin m} {c : ℝ}
    (U : UniformChildUpgrade (chain.node p) c) (sign : Bool) (Lc : ℝ) : Prop :=
  (∀ q, ((U.upgrade q).selected.geometry.room sign p).domain ⊆
      ((S.family.test q).geometry.room sign p).domain ∧
    ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
      ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
        ((S.family.test q).geometry.determination sign p).logarithm l w) ∧
  (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon p ≤ e) ∧
  ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
    (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
    (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
      (S.family.test q).path.referenceLog l' u) →
    (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
    ((chain.node p).member q).test.geometry.commonStart < u ∧
      (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path u

/-- The value bound at the labeled child of the selected leaf chain, past the certified distance and on the inner
fringe. The upper bound on the side weight is used to place the point inside the selected fringe. The geometry
constant of the chosen upgrade enters the far threshold for that family.
Source: `03-separation.tex:1065–1116,1211–1299,1336–1427`; `04-calculus.tex:494–532`. -/
theorem labelValueDecayInnerPastPower_of_cofinal_node (D : PacketData C) (ν : Retest.FlagExponent m)
    {R₀ : PacketRequest m n k b} (Seed : ControlledHistoryFamily D R₀ → Prop)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) (H₀ : RateThreshold m)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) {c : ℝ}
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (covers : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c))
    (D₀ Lc θ A₁ K₁ c₀ : ℝ) (hK₁ : 2 ≤ K₁)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
      (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧
        D.uniform_forward_anchors.certified R₀ S ∧ Seed S ∧
        (∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m) (side : ℝ),
          WithinControls S.family K H side) ∧
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
        (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          sign p (z (ψ q)))
    (select : ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
      ∃ (N : ℕ) (P : UniformPrefixFamily D p (exponentCoordinates m ν))
        (U : UniformChildUpgrade P c),
        let T := S.reindexCofinal (fun q => q + N) (tendsto_add_atTop_nat N)
        (∀ q, SamePacketPath (T.family.test q) (P.source.family.test q)) ∧
        (∀ q, (P.source.evaluation q).lift = (T.evaluation q).lift) ∧
        LabelUpgradeReadsOnNode (S := T) P U sign Lc ∧ θ ≤ U.epsilon / 2 ∧
        (∀ q, (U.upgrade q).selected.geometry.sideWeight + 3 ≤ A₁) ∧ c₀ ≤ U.precision ∧
        ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower) :
    ∃ q : ℕ, LabelValueDecayInnerPastPower A E sign p
      (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)
      θ A₁ K₁ c₀ ((q : ℝ) + 1) (leafThreshold H₀ q) D₀ := by
  classical
  apply labelValueDecayInnerPastPower_of_sequences A E sign p _ θ A₁ K₁ c₀ (leafThreshold H₀) D₀
  intro i z hz
  have hzB : ∀ q, z q ∈ (A.test (i q)).admittedRegion H₀ sign p .fringe := fun q =>
    ⟨(hz q).1.1, (hz q).1.2.1, fun e he => (hz q).1.2.2 e (List.mem_append_left _ he)⟩
  have hlev : ∀ q : ℕ, (fullLevels (m := m) (q : ℝ)).Ready (A.test (i q)).path (z q).re := fun q e he =>
    (hz q).1.2.2 e (List.mem_append_right _ he)
  have hdomA : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain := fun q => (hz q).1.1.1
  have hside : ∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re :=
    fun q => (hz q).1.1.2.2
  have h0 : ∀ q, 0 ≤ signedHeight sign (z q) := by
    intro q
    have hst : ((A.test (i q)).geometry.room sign p).start < (z q).re := (hdomA q).1
    have hsmall := ((A.test (i q)).geometry.room sign p).collar_small (z q).re hst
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
  obtain ⟨ψ₀, S₀, hψ₀, hcert, seed, hW, hanch, hLc₀, hcl₀⟩ :=
    through i z hdomA h0 hside (Filter.Eventually.of_forall fun q => (hz q).2.1) hH'
  obtain ⟨N, P, U, same, lifts, hchain⟩ := select S₀ hcert seed hanch
  let S := S₀.reindexCofinal (fun q => q + N) (tendsto_add_atTop_nat N)
  let ψ := fun q => ψ₀ (q + N)
  have hψ : StrictMono ψ := hψ₀.comp (show StrictMono (fun q : ℕ => q + N) from
    fun _ _ h => Nat.add_lt_add_right h N)
  have hLc (q : ℕ) : (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re := hLc₀ (q + N)
  have hcl (q : ℕ) : CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift
      (S.family.test q) (S.evaluation q) sign p (z (ψ q)) := hcl₀ (q + N)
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
    ⟨Kc.bufferPower, fun q => (hWc.2.2.2.2 (q + N)).2.1⟩
  obtain ⟨⟨keeps, epsUp, L, hL⟩, hθ, hA, hprec, hpow⟩ := hchain
  have key : ∀ᶠ q in atTop,
      (P.member q).test.geometry.commonStart < (z (ψ q)).re ∧
      (U.upgrade q).far.threshold.Ready (P.member q).test.path (z (ψ q)).re := by
    filter_upwards [hL, farψ.eventually_ge_atTop L, levels4 L] with q ready hu hlv
    obtain ⟨-, -, hrates, hlogs, -⟩ := hcl q
    obtain ⟨v1, v2, v3, v4⟩ := hlv
    exact ready _ (hLc q) hu (fun l => by rw [hrates l]; exact v1 l) (fun l => by rw [hlogs l]; exact v2 l)
      (fun l l' h => by rw [hlogs l, hlogs l']; exact v3 l l' h)
      (fun l l' h => by rw [hrates l, hrates l']; exact v4 l l' h)
  have placed := UniformChildUpgrade.placed_eventually_at_node (S := S) P same hp U A E i z ψ
    (fun q => hdomA (ψ q)) (fun q => h0 (ψ q)) (fun q => (hz (ψ q)).2.2)
    (fun L => (levels4 L).mono fun q h => ⟨h.1, h.2.1, h.2.2.1⟩) farψ hcl keeps epsUp bufferUp
    (key.mono fun q h => h.1) (key.mono fun q h => h.2) hθ hA hK₁ hpow
  refine ⟨ψ, hψ, max U.constant 0, ?_⟩
  filter_upwards [placed] with q hq
  obtain ⟨hzf, hheight, hready⟩ := hq
  obtain ⟨hin, hlift, hlogs, hrates⟩ :=
    UniformPrefixFamily.member_at_certified (S := S) P q (same q) (lifts q) (E (i (ψ q))) (hcl q)
  have hcost : 0 ≤ (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re := joinCost_nonneg_of_mem_room _ (hdomA (ψ q))
  have h := UniformChildUpgrade.value_le_at U hp q sign (E (i (ψ q))) hin hlift (hlogs p) (hrates p)
    (covers (i (ψ q)) (hzB (ψ q))) hzf hheight hready hcost
  have hexp : Real.exp (-U.precision * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re) ≤
      Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re) :=
    Real.exp_le_exp.mpr (by nlinarith [hcost, hprec])
  calc ‖((E (i (ψ q))).raw sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)).jet []
        (z (ψ q))‖
      ≤ U.constant * Real.exp (-U.precision * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re) := h
    _ ≤ max U.constant 0 * Real.exp (-U.precision * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max U.constant 0 * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re) :=
        mul_le_mul_of_nonneg_left hexp (le_max_right _ _)

theorem labelValueDecayInnerPastPower_of_selected_chain (D : PacketData C) (ν : Retest.FlagExponent m)
    {R₀ : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) (H₀ : RateThreshold m)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) {c : ℝ}
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (covers : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c))
    (D₀ Lc θ A₁ K₁ c₀ : ℝ) (hK₁ : 2 ≤ K₁)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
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
          sign p (z (ψ q)))
    (select : ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S →
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
      ∃ chain : UniformFirstLeafChain D ν S,
        LabelUpgradeReads chain (chain.earlier p hp c hc) sign Lc ∧
        θ ≤ (chain.earlier p hp c hc).epsilon / 2 ∧
        (∀ q, ((chain.earlier p hp c hc).upgrade q).selected.geometry.sideWeight + 3 ≤ A₁) ∧
        c₀ ≤ (chain.earlier p hp c hc).precision ∧
        ∀ q, K₁ ≤ ((chain.earlier p hp c hc).upgrade q).selected.geometry.sidePower) :
    ∃ q : ℕ, LabelValueDecayInnerPastPower A E sign p
      (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)
      θ A₁ K₁ c₀ ((q : ℝ) + 1) (leafThreshold H₀ q) D₀ := by
  apply labelValueDecayInnerPastPower_of_cofinal_node D ν (fun _ => True) A E H₀ sign p hp hc covers D₀ Lc θ A₁ K₁ c₀ hK₁
  · intro i z hroom hheight hside hlead hfar
    obtain ⟨ψ, S, mono, certified, reads⟩ := through i z hroom hheight hside hlead hfar
    exact ⟨ψ, S, mono, certified, trivial, reads⟩
  · intro S certified _ anchored
    obtain ⟨chain, reads⟩ := select S certified anchored
    obtain ⟨⟨keeps, eps, L, ready⟩, angle, side, rate, power⟩ := reads
    exact ⟨0, chain.node p, chain.earlier p hp c hc, chain.same_path p, chain.lifts p,
      ⟨keeps, eps, L, Filter.Eventually.of_forall ready⟩, angle, side, rate, power⟩

/-- **The value leaf of one family at an earlier child of a leaf chain, at numbers read from the chain.** For an
exponent `ν` whose earlier children have zero subtrees, an earlier child `c` of its prefix at band `p` before the last
band, a family whose admitted fringe past `H₀` lies in the domains of the raw at that label, certified families at
`R₀` through the sequences of the family, and the reads and numbers of the zero leaf on the leaf chains along `ν` at
`c`: one level `q` serves the family at the label with the constant `q + 1` at `θ`, `A₁`, `K₁` and `c₀`. -/
theorem labelValueDecayInnerPastPower_of_chain_reads (D : PacketData C) (ν : Retest.FlagExponent m)
    (earlierZero : ∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a))
    (successors : PacketSuccessorFamilies D) {R₀ : PacketRequest m n k b} (no_joins : R₀.retainedJoins = ∅)
    (rootItems : ∀ U, PacketRequest.NewItemDomain C R₀
      (firstLeafRootRequest F R₀ (exponentCoordinates m ν)) U → closure R₀.ordinary.larger ⊆ U)
    (fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
      R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m ν p ∨
        c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p)) →
        ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m ν) c ε hε) ∧
          BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m ν) c ε hε))
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) (H₀ : RateThreshold m)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) {c : ℝ}
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (covers : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c))
    (D₀ Lc θ A₁ K₁ c₀ : ℝ) (hK₁ : 2 ≤ K₁)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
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
          sign p (z (ψ q)))
    (reads : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D ν S)
      (U : UniformChildUpgrade (chain.node p) c),
      (∀ q, ((U.upgrade q).selected.geometry.room sign p).domain ⊆
          ((S.family.test q).geometry.room sign p).domain ∧
        ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
          ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
            ((S.family.test q).geometry.determination sign p).logarithm l w) ∧
      (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon p ≤ e) ∧
      ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
        (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
        (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
          (S.family.test q).path.referenceLog l' u) →
        (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
        ((chain.node p).member q).test.geometry.commonStart < u ∧
          (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path u)
    (numbers : ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D ν S)
      (U : UniformChildUpgrade (chain.node p) c),
      θ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision ∧
        ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower) :
    ∃ q : ℕ, LabelValueDecayInnerPastPower A E sign p
      (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)
      θ A₁ K₁ c₀ ((q : ℝ) + 1) (leafThreshold H₀ q) D₀ := by
  refine labelValueDecayInnerPastPower_of_selected_chain D ν A E H₀ sign p hp hc covers D₀ Lc θ A₁ K₁ c₀ hK₁ through ?_
  intro S hcert hanch
  obtain ⟨chain⟩ := Hilbert16.CleanRoom.exists_uniform_leaf_chain_of_zero_earlier D ν earlierZero successors R₀ S
    hcert no_joins hanch rootItems fits
  let U := chain.earlier p hp c hc
  obtain ⟨hθ, hA, hprec, hpow⟩ := numbers S chain U
  exact ⟨chain, reads S chain U, hθ, fun q => by linarith [U.selected_weight q, le_max_left U.selectedBound 1],
    hprec, hpow⟩

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.earlier_zeroSubtree_of_firstNegative
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.contour_referenceLog_exponent
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.placed_eventually_exponent
#print axioms Hilbert16.CleanRoom.Cleanup.LabelValueDecayInnerPastPower
#print axioms Hilbert16.CleanRoom.Cleanup.labelValueDecayInnerPastPower_of_sequences
#print axioms Hilbert16.CleanRoom.Cleanup.LabelUpgradeReads
#print axioms Hilbert16.CleanRoom.Cleanup.labelValueDecayInnerPastPower_of_selected_chain
#print axioms Hilbert16.CleanRoom.Cleanup.labelValueDecayInnerPastPower_of_chain_reads

#print axioms Hilbert16.CleanRoom.Cleanup.labelValueDecayInnerPastPower_of_cofinal_node

#print axioms Hilbert16.CleanRoom.Cleanup.EarlierChildUpgrade.placed_eventually_at_points
