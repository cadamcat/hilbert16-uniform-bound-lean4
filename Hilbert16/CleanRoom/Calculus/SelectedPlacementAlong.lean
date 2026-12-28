import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAt
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The placement on the selected fringes along a sequence

Along a sequence of members and points of the inner parts at the angles `1 / (ψ q + 1)` and the weights `ψ q + 1`,
far out at every level of the rates, the reference logarithms and their gaps, with a certified family through the
points and the zero-leaf chain on it, the points eventually lie on the selected fringe of an upgrade above its collar,
with its far threshold ready, once the selected geometries keep the certified tests at the band (rooms inside, with
their logarithms), their angles at the band are bounded above, the buffer powers of the certified tests are bounded,
and the members' starts and the far thresholds are eventually passed. The angles of the inner parts go to zero below
the upgrade's lower angle bound, and the weights go to infinity above its bound of the side weights.
Source: `03-separation.tex:50–56,91–112,1065–1116,1336–1427`; `04-calculus.tex:505–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology Nat

/-- `(1 + L) ^ b ≤ exp L` once `L ≥ 1` and `L ≥ 2 ^ b (b + 1)!`. -/
theorem one_add_pow_le_exp {L : ℝ} (b : ℕ) (hL1 : 1 ≤ L) (hL : 2 ^ b * ((b + 1)! : ℝ) ≤ L) :
    (1 + L) ^ b ≤ Real.exp L := by
  have hL0 : 0 ≤ L := by linarith
  have hfac : (0 : ℝ) < ((b + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : (1 + L) ^ b ≤ (2 * L) ^ b := pow_le_pow_left₀ (by linarith) (by linarith) b
  have h2 := Real.pow_div_factorial_le_exp L hL0 (b + 1)
  have h3 : (2 * L) ^ b = 2 ^ b * L ^ b := mul_pow 2 L b
  have h4 : 2 ^ b * L ^ b ≤ L ^ (b + 1) / ((b + 1)! : ℝ) := by
    rw [le_div_iff₀ hfac, pow_succ]
    have hLb : 0 ≤ L ^ b := pow_nonneg hL0 b
    nlinarith [mul_le_mul_of_nonneg_left hL hLb]
  linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The contour state of an upgrade along the zero-leaf chain has the reference logarithms of the certified test. -/
theorem UniformChildUpgrade.contour_referenceLog {D : PacketData C} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D 0 S) (p : Fin m) {c : ℝ}
    (U : UniformChildUpgrade (chain.node p) c) (q : ℕ) :
    ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).path.referenceLog =
      (S.family.test q).path.referenceLog := by
  have h1 := (U.upgrade q).contour_path.2.1
  rw [← h1, UniformPrefixFamily.member_path]
  exact (chain.same_path p q).2.1.symm

/-- **The placement along a sequence.** See the module docstring. -/
theorem UniformChildUpgrade.placed_eventually {D : PacketData C} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D 0 S) {p : Fin m} (hp : p.val + 1 < m)
    {c : ℝ} (U : UniformChildUpgrade (chain.node p) c) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i)) {sign : Bool} (i : ℕ → ι)
    (z : ℕ → ℂ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (hzO : ∀ q, z (ψ q) ∈ ((A.test (i (ψ q))).geometry.room sign p).domain)
    (h0 : ∀ q, 0 ≤ signedHeight sign (z (ψ q)))
    (inner : ∀ q, InnerVertical (A.test (i (ψ q))) (1 / ((ψ q : ℝ) + 1)) ((ψ q : ℝ) + 1) sign p (z (ψ q)))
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
    (ready : ∀ᶠ q in atTop, (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path (z (ψ q)).re) :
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
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have hθ : ∀ᶠ q in atTop, 2 / U.epsilon ≤ ((ψ q : ℕ) : ℝ) := hreal.eventually_ge_atTop _
  have hA : ∀ᶠ q in atTop, sb + 3 ≤ ((ψ q : ℕ) : ℝ) := hreal.eventually_ge_atTop _
  have herr : ∀ᶠ q in atTop, U.selectedError.value (z (ψ q)).re ≤ 1 / 10 :=
    far.eventually (U.selectedError.tends_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  filter_upwards [levels Lstar, start, ready, hθ, hA, herr] with q hlev hst hrd hθq hAq herrq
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
  have angle : 1 / ((ψ q : ℝ) + 1) ≤ (U.upgrade q).selected.geometry.epsilon p / 2 := by
    have h1 : U.epsilon * (2 / U.epsilon) = 2 := by field_simp
    have h2 : 2 ≤ U.epsilon * ((ψ q : ℕ) : ℝ) := by nlinarith
    have h3 := U.epsilon_bound q
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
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
      ((ψ q : ℝ) + 1 - (U.upgrade q).selected.geometry.sideWeight) * ∑ l ∈ Finset.univ.filter (p < ·),
        (((S.family.test q).geometry.determination sign p).scale l (z (ψ q))).re := by
    have hfac : 3 ≤ (ψ q : ℝ) + 1 - (U.upgrade q).selected.geometry.sideWeight := by linarith
    nlinarith
  exact UniformChildUpgrade.placed_at U q (E (i (ψ q))) (S.evaluation q) (hzO q) (h0 q) (inner q) hzT hin hlift
    (hrates p) herrT logT gapT hst hrd rooms logs rateX angle errX rateεX large

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.one_add_pow_le_exp
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.contour_referenceLog
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.placed_eventually
