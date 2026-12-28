import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.DeletedChildUpgrades
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAlong
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAt
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The deleted children of one family at numbers read from the chain

The value leaf of `ZeroLeafFamily` at a given angle `θ`, weight `A₁` and rate `c₀` instead of the levels `1 / (q + 1)`
and `q + 1` chosen with the family. Along a sequence, the zero-leaf chain bounds the deleted children at every rate at
most the precisions of its upgrades; the points of the inner part at `θ` and `A₁` lie on the selected fringes once `θ` is
at most half the lower angle bound of the upgrades and `A₁` is at least three above their bound of the side weights. So
when these numbers of the chain are bounded by `θ`, `A₁` and `c₀`, which are then fixed before the family (the numbers of the returned states are functions of the answer and the request), only the constant and the threshold
are chosen with the family, by contradiction.
Source: `03-separation.tex:40–56,91–112,1065–1116,1336–1427`; `04-calculus.tex:494–532,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology Nat

/-- Finitely many eventual bounds `K g` by one nonnegative sequence `g` give one constant for all of them. -/
theorem eventually_finset_bound_at {s : Finset ℝ} {f : ℝ → ℕ → ℝ} {g : ℕ → ℝ} (hg : ∀ q, 0 ≤ g q)
    (h : ∀ a ∈ s, ∃ K : ℝ, ∀ᶠ q in atTop, f a q ≤ K * g q) :
    ∃ K : ℝ, ∀ᶠ q in atTop, ∀ a ∈ s, f a q ≤ K * g q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun q a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a s _ ih =>
    obtain ⟨K₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨K₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨max K₁ K₂, ?_⟩
    filter_upwards [h₁, h₂] with q hq₁ hq₂ b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hq₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg q))
    · exact (hq₂ b hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg q))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The deleted children decay in value at the rate `c₀` along a sequence of members and points: along a subsequence,
eventually, every negative child among the terms has value at most `K exp (-c₀ V_j)`. -/
def ChildValueDecayAlongAt (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (i : ℕ → ι) (z : ℕ → ℂ) (c₀ : ℝ) : Prop :=
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : ℝ, ∀ᶠ q in atTop, ∀ a ∈ terms, a < 0 →
    ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] (z (ψ q))‖ ≤
      K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)

/-- **The deleted children along a sequence at a rate, from the zero-leaf chain.** As `childValueDecayAlong_of_chain`,
at every rate `c₀` at most the precisions of the upgrades. -/
theorem childValueDecayAlongAt_of_chain {D : PacketData C} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D 0 S)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (i : ℕ → ι)
    (z : ℕ → ℂ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (hp : t.band.val + 1 < m)
    (hpre : prefixCoefficients (exponentCoordinates m 0) t.band = t.prefixValues)
    (cert : ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
      t.sign t.band (z (ψ q)))
    (dom : ∀ q, ∀ a ∈ terms, a < 0 →
      z (ψ q) ∈ (E (i (ψ q))).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (cost : ∀ q, 0 ≤ (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)
    (upgrades : ∀ c, c ∈ C.tree.children t.sign t.band t.prefixValues → c < 0 →
      UniformChildUpgrade (chain.node t.band) c) {c₀ : ℝ}
    (hprec : ∀ c (hc : c ∈ C.tree.children t.sign t.band t.prefixValues) (hneg : c < 0),
      c₀ ≤ (upgrades c hc hneg).precision)
    (placed : ∀ c (hc : c ∈ C.tree.children t.sign t.band t.prefixValues) (hneg : c < 0), ∀ᶠ q in atTop,
      z (ψ q) ∈ (((upgrades c hc hneg).upgrade q).selected.geometry.room t.sign t.band).fringe ∧
      (((upgrades c hc hneg).upgrade q).selected.geometry.room t.sign t.band).good (z (ψ q)).re +
          (((upgrades c hc hneg).upgrade q).selected.geometry.room t.sign t.band).collarWidth (z (ψ q)).re <
        signedHeight t.sign (z (ψ q)) ∧
      ((upgrades c hc hneg).upgrade q).far.threshold.Ready ((chain.node t.band).member q).test.path
        (z (ψ q)).re) :
    ChildValueDecayAlongAt A E t terms i z c₀ := by
  classical
  refine ⟨ψ, hψ, ?_⟩
  have hall : ∀ a ∈ terms.filter (· < 0), ∃ K : ℝ, ∀ᶠ q in atTop,
      ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] (z (ψ q))‖ ≤
        K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) := by
    intro a ha
    obtain ⟨haT, hneg⟩ := Finset.mem_filter.mp ha
    by_cases hch : a ∈ C.tree.children t.sign t.band t.prefixValues
    · refine ⟨max (upgrades a hch hneg).constant 0, ?_⟩
      filter_upwards [placed a hch hneg] with q hq
      obtain ⟨hz, hheight, hready⟩ := hq
      obtain ⟨hin, hlift, hlogs, hrates⟩ :=
        UniformFirstLeafChain.member_at_certified chain t.band q (E (i (ψ q))) (cert q)
      have hzO : z (ψ q) ∈ (E (i (ψ q))).domain t.sign
          (PacketLabel.child t.band (prefixCoefficients (exponentCoordinates m 0) t.band) a) := by
        rw [hpre]
        exact dom q a haT hneg
      have h := UniformChildUpgrade.value_le_at (upgrades a hch hneg) hp q t.sign (E (i (ψ q))) hin hlift
        (hlogs t.band) (hrates t.band) hzO hz hheight hready (cost q)
      rw [hpre] at h
      have hexp : Real.exp (-(upgrades a hch hneg).precision * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) ≤
          Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) :=
        Real.exp_le_exp.mpr (by nlinarith [cost q, hprec a hch hneg])
      calc ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] (z (ψ q))‖
          ≤ (upgrades a hch hneg).constant *
              Real.exp (-(upgrades a hch hneg).precision * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) := h
        _ ≤ max (upgrades a hch hneg).constant 0 *
              Real.exp (-(upgrades a hch hneg).precision * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ max (upgrades a hch hneg).constant 0 *
              Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) :=
            mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
    · refine ⟨0, Filter.Eventually.of_forall fun q => ?_⟩
      have h0 := absentChild_value_eq_zero (E (i (ψ q))) t.sign t.band t.prefixValues hch (dom q a haT hneg)
      simp [h0]
  obtain ⟨K, hev⟩ := eventually_finset_bound_at
    (f := fun a q => ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] (z (ψ q))‖)
    (g := fun q => Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re))
    (fun q => (Real.exp_pos _).le) hall
  refine ⟨K, ?_⟩
  filter_upwards [hev] with q hq a ha hneg
  exact hq a (Finset.mem_filter.mpr ⟨ha, hneg⟩)

/-- **The placement along a sequence at a fixed angle and weight.** As `UniformChildUpgrade.placed_eventually`, for
points of the inner parts at one angle `θ` at most half the upgrade's lower angle bound and one weight `A₁` at least
three above its bound of the side weights. -/
theorem UniformChildUpgrade.placed_eventually_at {D : PacketData C} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D 0 S) {p : Fin m} (hp : p.val + 1 < m)
    {c : ℝ} (U : UniformChildUpgrade (chain.node p) c) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i)) {sign : Bool} (i : ℕ → ι)
    (z : ℕ → ℂ) (ψ : ℕ → ℕ) {θ A₁ : ℝ}
    (hzO : ∀ q, z (ψ q) ∈ ((A.test (i (ψ q))).geometry.room sign p).domain)
    (h0 : ∀ q, 0 ≤ signedHeight sign (z (ψ q)))
    (inner : ∀ q, InnerVertical (A.test (i (ψ q))) θ A₁ sign p (z (ψ q)))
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
    (hθ : θ ≤ U.epsilon / 2) (hA : max U.selectedBound 1 + 3 ≤ A₁) :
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
  exact UniformChildUpgrade.placed_at U q (E (i (ψ q))) (S.evaluation q) (hzO q) (h0 q) (inner q) hzT hin hlift
    (hrates p) herrT logT gapT hst hrd rooms logs rateX angle errX rateεX large


/-- **The constant of one family by contradiction, at given numbers.** If along every sequence of members and points of
the inner parts at `θ` and `A₁`, past the levels `H q` and at least `D₀` past the cuts, the deleted children decay in
value at the rate `c₀` along a subsequence, then one level `q` serves the family with the constant `q + 1` at `θ`, `A₁`
and `c₀`. -/
theorem zeroSubtreeChildValueDecayInnerPast_at_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ c₀ : ℝ)
    (H : ℕ → RateThreshold m) (D₀ : ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) t.sign t.band .fringe ∧
        (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
        InnerVertical (A.test (i q)) θ A₁ t.sign t.band (z q)) →
      ChildValueDecayAlongAt A E t terms i z c₀) :
    ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPast A E t terms θ A₁ c₀ ((q : ℝ) + 1) (H q) D₀ := by
  by_contra hno
  push_neg at hno
  have bad : ∀ q : ℕ, ∃ (i : ι) (z : ℂ), (z ∈ (A.test i).admittedRegion (H q) t.sign t.band .fringe ∧
      (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re ∧ InnerVertical (A.test i) θ A₁ t.sign t.band z) ∧
      ∃ a ∈ terms, a < 0 ∧ ((q : ℝ) + 1) * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re) <
        ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] z‖ := by
    intro q
    have hq := hno q
    unfold ZeroSubtreeChildValueDecayInnerPast at hq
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

/-- **The deleted children of one family on the inner part, at numbers read from the chain.** As
`zeroSubtreeChildValueDecayInnerPast_of_chain_reads`, at a given angle `θ`, weight `A₁` and rate `c₀` such that every
upgrade of every zero-leaf chain on the certified families at the band has its lower angle bound at least `2 θ`, its
bound of the side weights at most `A₁ - 3` and its precision at least `c₀`: then one level `q` serves the family with
the constant `q + 1` at `θ`, `A₁` and `c₀`. -/
theorem zeroSubtreeChildValueDecayInnerPast_at_of_chain_reads (D : PacketData C)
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
    (hp : t.band.val + 1 < m) (hzero : t.prefixValues = 0) (D₀ Lc θ A₁ c₀ : ℝ)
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
      θ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision) :
    ∃ q : ℕ, ZeroSubtreeChildValueDecayInnerPast A E t (B.transition t ht).truncation.terms
      θ A₁ c₀ ((q : ℝ) + 1) (leafThreshold B.threshold q) D₀ := by
  classical
  apply zeroSubtreeChildValueDecayInnerPast_at_of_sequences A E t _ θ A₁ c₀ (leafThreshold B.threshold) D₀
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
    (fun c hc hneg => (numbers S chain c (upgrades c hc hneg)).2.2) ?_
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
    exact UniformChildUpgrade.placed_eventually_at chain hp (upgrades c hc hneg) A E i z ψ
      (fun q => hdomA (ψ q)) (fun q => h0 (ψ q)) (fun q => (hz (ψ q)).2.2)
      (fun L => (levels4 L).mono fun q h => ⟨h.1, h.2.1, h.2.2.1⟩) farψ hcl keeps epsUp bufferUp
      (key.mono fun q h => h.1) (key.mono fun q h => h.2) (numbers S chain c (upgrades c hc hneg)).1
      (numbers S chain c (upgrades c hc hneg)).2.1

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.eventually_finset_bound_at
#print axioms Hilbert16.CleanRoom.Cleanup.ChildValueDecayAlongAt
#print axioms Hilbert16.CleanRoom.Cleanup.childValueDecayAlongAt_of_chain
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.placed_eventually_at
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPast_at_of_sequences
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInnerPast_at_of_chain_reads
