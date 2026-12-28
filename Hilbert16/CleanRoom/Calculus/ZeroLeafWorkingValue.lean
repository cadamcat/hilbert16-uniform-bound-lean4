import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAlong
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.Separation.SuccessorFamilies
/-! # The value of the measured child on the original tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology Nat

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {p : Fin m} {ell : Space m} {R₀ W : PacketRequest m n k b}
  {S : ControlledHistoryFamily D R₀} {ι : Type}

/-- Place points on a sequence of selected earlier-child fringes using
the certified determinations and the uniform bounds of those fringes. -/
theorem EarlierChildUpgrade.placed_eventually_at_points_of_eventually_inner {D : PacketData C} {p : Fin m} {ell : Space m}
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
    (inner : ∀ᶠ q in atTop, InnerVerticalAt (A.test (i (ψ q))) θ A₁ K₁ sign p (z (ψ q)))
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
  filter_upwards [levels Lstar, start, ready, herr, inner] with q hlev hst hrd herrq hinner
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
  exact EarlierChildUpgrade.placed_at_base (U q) (E (i (ψ q))) (S.evaluation q) (hzO q) (h0 q) hinner hK₁
    (hpow q) hzT hin hlift
    (hrates p) herrT logT gapT hst hrd rooms logs rateX (hθ q) errX rateεX large


/-- Read the earlier-child value at the certified points of the sequence.
The coefficient bound is the one on the selected child and the decay is
read in the original join scale. -/
theorem EarlierChildUpgrade.value_decay_at_points_of_eventually_inner
    (member : ℕ → SelectedCoupledPrefix D.pathSupply p ell) (hp : p.val + 1 < m)
    {c : ℝ} (U : ∀ q, EarlierChildUpgrade (member q) c)
    (same : ∀ q, SamePacketPath (S.family.test q) (member q).test)
    (lifts : ∀ q, ((member q).evaluation ()).lift = (S.evaluation q).lift)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (i : ℕ → ι) (z : ℕ → ℂ) (sign : Bool) {θ weight power decay bound : ℝ}
    (room : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain)
    (height : ∀ q, 0 ≤ signedHeight sign (z q))
    (inner : ∀ᶠ q in atTop, InnerVerticalAt (A.test (i q)) θ weight power sign p (z q))
    (levels : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i q)).path.rate l (z q).re) ∧
      (∀ l, L ≤ (A.test (i q)).path.referenceLog l (z q).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i q)).path.referenceLog l (z q).re -
        (A.test (i q)).path.referenceLog l' (z q).re)
    (far : Tendsto (fun q => (z q).re) atTop atTop)
    (cert : ∀ q, CertifiedValuePointClauses (A.test (i q)) (E (i q)).lift (S.family.test q) (S.evaluation q)
      sign p (z q))
    (keeps : ∀ q, ((U q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain ∧
      ∀ l, ∀ w ∈ ((U q).selected.geometry.room sign p).domain,
        ((U q).selected.geometry.determination sign p).logarithm l w =
          ((S.family.test q).geometry.determination sign p).logarithm l w)
    (angleUpper : ∃ e : ℝ, ∀ q, (U q).selected.geometry.epsilon p ≤ e)
    (bufferUpper : ∃ B : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ B)
    (ready : ∀ᶠ q in atTop, (member q).test.geometry.commonStart < (z q).re ∧
      (U q).far.threshold.Ready (member q).test.path (z q).re)
    (error : VanishingModulus)
    (selectedError : ∀ q u, (U q).selected.geometry.commonStart < u →
      (U q).selected.geometry.error.value u ≤ error.value u)
    (angle : ∀ q, θ ≤ (U q).selected.geometry.epsilon p / 2)
    (side : ∀ q, (U q).selected.geometry.sideWeight + 3 ≤ weight)
    (powerLower : 2 ≤ power) (powerUpper : ∀ q, power ≤ (U q).selected.geometry.sidePower)
    (constant : ∀ q, (U q).constant ≤ bound) (precision : ∀ q, decay ≤ (U q).precision)
    (covers : ∀ q, z q ∈ (E (i q)).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∀ᶠ q in atTop, ‖((E (i q)).raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] (z q)‖ ≤
      bound * Real.exp (-decay * (A.test (i q)).path.joinCost p (z q).re) := by
  have reference (q : ℕ) : (member q).test.path.referenceLog = (S.family.test q).path.referenceLog :=
    (same q).2.1.symm
  have place := EarlierChildUpgrade.placed_eventually_at_points_of_eventually_inner (S := S) member hp U reference
    error selectedError (weight - 3) (fun q => by linarith [side q]) A E i z id room height inner levels far
    cert keeps angleUpper bufferUpper (ready.mono fun _ h => h.1) (ready.mono fun _ h => h.2)
    angle side powerLower powerUpper
  filter_upwards [place] with q point
  obtain ⟨fringe, above, readyHere⟩ := point
  obtain ⟨input, lift, rates, logs, _⟩ := cert q
  have sameInput : (member q).test.input (z q) = (A.test (i q)).input (z q) := by
    calc (member q).test.input (z q) = (S.family.test q).input (z q) := by
          simp only [PacketTest.input, ← (same q).1, ← (same q).2.2.2.2.2]
      _ = (A.test (i q)).input (z q) := input
  have ref : (member q).test.path.referenceLog p (z q).re = (A.test (i q)).path.referenceLog p (z q).re := by
    rw [reference q]
    exact logs p
  have rate : (member q).test.path.rate p (z q).re = (A.test (i q)).path.rate p (z q).re := by
    rw [show (member q).test.path.rate = (S.family.test q).path.rate from by
      unfold FreePath.rate
      rw [reference q]]
    exact rates p
  have estimate := EarlierChildUpgrade.value_le_at (U q) hp sign (E (i q)) sameInput
    ((lifts q).trans lift) ref rate (covers q) fringe above readyHere
  have cost : 0 ≤ (A.test (i q)).path.joinCost p (z q).re := joinCost_nonneg_of_mem_room _ (room q)
  have exponents : Real.exp (-(U q).precision * (A.test (i q)).path.joinCost p (z q).re) ≤
      Real.exp (-decay * (A.test (i q)).path.joinCost p (z q).re) := by
    apply Real.exp_le_exp.mpr
    nlinarith [precision q]
  exact estimate.trans (mul_le_mul (constant q) exponents (Real.exp_pos _).le
    ((U q).constant_positive.le.trans (constant q)))

#print axioms EarlierChildUpgrade.value_decay_at_points_of_eventually_inner

/-- Read the earlier-child value at the certified points of the sequence.
The coefficient bound is the one on the selected child and the decay is
read in the original join scale. -/
theorem EarlierChildUpgrade.value_decay_at_points
    (member : ℕ → SelectedCoupledPrefix D.pathSupply p ell) (hp : p.val + 1 < m)
    {c : ℝ} (U : ∀ q, EarlierChildUpgrade (member q) c)
    (same : ∀ q, SamePacketPath (S.family.test q) (member q).test)
    (lifts : ∀ q, ((member q).evaluation ()).lift = (S.evaluation q).lift)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (i : ℕ → ι) (z : ℕ → ℂ) (sign : Bool) {θ weight power decay bound : ℝ}
    (room : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain)
    (height : ∀ q, 0 ≤ signedHeight sign (z q))
    (inner : ∀ q, InnerVerticalAt (A.test (i q)) θ weight power sign p (z q))
    (levels : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i q)).path.rate l (z q).re) ∧
      (∀ l, L ≤ (A.test (i q)).path.referenceLog l (z q).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i q)).path.referenceLog l (z q).re -
        (A.test (i q)).path.referenceLog l' (z q).re)
    (far : Tendsto (fun q => (z q).re) atTop atTop)
    (cert : ∀ q, CertifiedValuePointClauses (A.test (i q)) (E (i q)).lift (S.family.test q) (S.evaluation q)
      sign p (z q))
    (keeps : ∀ q, ((U q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain ∧
      ∀ l, ∀ w ∈ ((U q).selected.geometry.room sign p).domain,
        ((U q).selected.geometry.determination sign p).logarithm l w =
          ((S.family.test q).geometry.determination sign p).logarithm l w)
    (angleUpper : ∃ e : ℝ, ∀ q, (U q).selected.geometry.epsilon p ≤ e)
    (bufferUpper : ∃ B : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ B)
    (ready : ∀ᶠ q in atTop, (member q).test.geometry.commonStart < (z q).re ∧
      (U q).far.threshold.Ready (member q).test.path (z q).re)
    (error : VanishingModulus)
    (selectedError : ∀ q u, (U q).selected.geometry.commonStart < u →
      (U q).selected.geometry.error.value u ≤ error.value u)
    (angle : ∀ q, θ ≤ (U q).selected.geometry.epsilon p / 2)
    (side : ∀ q, (U q).selected.geometry.sideWeight + 3 ≤ weight)
    (powerLower : 2 ≤ power) (powerUpper : ∀ q, power ≤ (U q).selected.geometry.sidePower)
    (constant : ∀ q, (U q).constant ≤ bound) (precision : ∀ q, decay ≤ (U q).precision)
    (covers : ∀ q, z q ∈ (E (i q)).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∀ᶠ q in atTop, ‖((E (i q)).raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] (z q)‖ ≤
      bound * Real.exp (-decay * (A.test (i q)).path.joinCost p (z q).re) := by
  exact EarlierChildUpgrade.value_decay_at_points_of_eventually_inner
    (S := S) member hp U same lifts A E i z sign room height (Filter.Eventually.of_forall inner)
    levels far cert keeps angleUpper bufferUpper ready error selectedError angle side powerLower
    powerUpper constant precision covers

#print axioms EarlierChildUpgrade.value_decay_at_points

end Hilbert16.CleanRoom.Cleanup
