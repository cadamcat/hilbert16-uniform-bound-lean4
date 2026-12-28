import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SmallJetWindows
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.CertifiedSourceCutRebase
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledOrdinaryFamily
/-! # Taylor estimates for the actual profiled anchor tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTargets C R} {names : List (RateExpression m)}

private theorem realDomains (I : IndependentAnchorTests T names) (profile : OrdinaryAnchorProfileData I)
    (q : ℕ) {u : ℝ} (past : (I.family.test q).workingAnchor - R.backstep < u) :
    (u : ℂ) ∈ (I.family.test q).ordinary.domain ∧ (u : ℂ) ∈ (profile.scalar q).domain := by
  have room := (I.family.test q).root_ray_of_cut_lt T.firstBand T.firstBand_zero true past
  exact ⟨((I.family.test q).room_ordinary_range room).1, profile.domain q true T.firstBand room⟩

private abbrev offset (I : IndependentAnchorTests T names) (q : ℕ) (j : Fin n) : ℂ :=
  (T.point (I.subsequence q) (Fin.castAdd k j) : ℂ) - (b j : ℂ)

private theorem referenceOnRay (I : IndependentAnchorTests T names) (profile : OrdinaryAnchorProfileData I)
    (q : ℕ) (j : Fin n) {u : ℝ} (past : (I.family.test q).workingAnchor - R.backstep < u) :
    (fun v => ((I.family.test q).ordinary.real_reference v j : ℂ)) =ᶠ[𝓝 u]
      fun v => (b j : ℂ) + offset I q j • ((profile.scalar q).real_reference v 0 : ℂ) := by
  filter_upwards [Ioi_mem_nhds past] with v after
  obtain ⟨ordinary, scalar⟩ := realDomains I profile q after
  rw [← congrFun ((I.family.test q).ordinary.real_agreement v ordinary) j,
    ← congrFun ((profile.scalar q).real_agreement v scalar) 0, profile.values q (v : ℂ) j,
    smul_eq_mul, mul_comm ((profile.scalar q).value (v : ℂ) 0)]

private theorem closeRealJetBound (O : OrdinaryTest n b R.jetOrder) (j : Fin n) (a : ℕ) {u B : ℝ}
    (inside : (u : ℂ) ∈ O.domain)
    (upper : ∀ᶠ v in 𝓝[>] u, ‖realJet a (fun w => (O.real_reference w j : ℂ)) v‖ ≤ B) :
    ‖realJet a (fun w => (O.real_reference w j : ℂ)) u‖ ≤ B := by
  let f : ℂ → ℂ := fun z => O.value z j
  have analytic : AnalyticAt ℂ f (u : ℂ) := analyticAt_pi_iff.mp (O.holomorphic (u : ℂ) inside) j
  have line : AnalyticAt ℝ (fun v : ℝ => f (v : ℂ)) u :=
    (analytic.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt u)
  have localEq : (fun v : ℝ => f (v : ℂ)) =ᶠ[𝓝 u] fun v => (O.real_reference v j : ℂ) := by
    have openRay : IsOpen {v : ℝ | (v : ℂ) ∈ O.domain} := O.domain_open.preimage Complex.continuous_ofReal
    filter_upwards [openRay.mem_nhds inside] with v hv
    exact congrFun (O.real_agreement v hv) j
  have reference := line.congr localEq
  have continuous : ContinuousAt (fun v => ‖realJet a (fun w => (O.real_reference w j : ℂ)) v‖) u :=
    (reference.iterated_deriv a).continuousAt.norm
  exact le_of_tendsto continuous.continuousWithinAt upper

private theorem scalarTaylor_truncate {M N : ℕ} (order : N ≤ M) {C₀ : ℝ} (nonneg : 0 ≤ C₀)
    (reference : ℝ → ℂ) (u v : ℝ) (value : ℂ)
    (jets : ∀ a ≤ M, ‖realJet a reference u‖ ≤ C₀) (bounded : ‖value‖ ≤ 2)
    (remainder : ‖value - realTaylor M reference u v‖ ≤ C₀ * |v| ^ (M + 1)) :
    ‖value - realTaylor N reference u v‖ ≤ (2 + (M + 2 : ℝ) * C₀) * |v| ^ (N + 1) := by
  let term (a : ℕ) := (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * realJet a reference u
  have termBound (a : ℕ) (ha : a ≤ M) : ‖term a‖ ≤ |v| ^ a * C₀ := by
    have factorial : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
    unfold term
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      norm_natCast, one_mul]
    exact mul_le_mul (div_le_self (pow_nonneg (abs_nonneg _) _) factorial) (jets a ha) (norm_nonneg _) (by positivity)
  have terms (s : Finset ℕ) (c : ℝ) (h : ∀ a ∈ s, ‖term a‖ ≤ c) :
      ‖∑ a ∈ s, term a‖ ≤ (s.card : ℝ) * c := by
    exact (norm_sum_le _ _).trans (by simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h)
  let L : ℝ := |v| ^ (N + 1)
  have Lnonneg : 0 ≤ L := pow_nonneg (abs_nonneg _) _
  by_cases short : |v| ≤ 1
  · let extra := Finset.range (M + 1) \ Finset.range (N + 1)
    have sub : Finset.range (N + 1) ⊆ Finset.range (M + 1) :=
      Finset.range_mono (Nat.succ_le_succ order)
    have tail : realTaylor M reference u v - realTaylor N reference u v = ∑ a ∈ extra, term a := by
      change (∑ a ∈ Finset.range (M + 1), term a) - (∑ a ∈ Finset.range (N + 1), term a) = _
      rw [← Finset.sum_sdiff sub (f := term)]
      simp only [add_sub_cancel_right]
      rfl
    have payment := terms extra (L * C₀) (by
      intro a mem
      obtain ⟨le, above⟩ := Finset.mem_sdiff.mp mem
      have ha : a ≤ M := by have := Finset.mem_range.mp le; omega
      have large : N + 1 ≤ a := by
        by_contra hn
        exact above (Finset.mem_range.mpr (by omega))
      exact (termBound a ha).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) short large) nonneg))
    rw [← tail] at payment
    have count : (extra.card : ℝ) ≤ (M + 1 : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : extra ⊆ Finset.range (M + 1))).trans_eq
        (Finset.card_range _)
    have own := remainder.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) short (Nat.succ_le_succ order)) nonneg)
    calc
      _ ≤ ‖value - realTaylor M reference u v‖ + ‖realTaylor M reference u v - realTaylor N reference u v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₀ * L + (M + 1 : ℝ) * (L * C₀) :=
        add_le_add own (payment.trans (mul_le_mul_of_nonneg_right count (mul_nonneg Lnonneg nonneg)))
      _ = ((M + 2 : ℝ) * C₀) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) Lnonneg
  · have tall : 1 ≤ |v| := (lt_of_not_ge short).le
    have payment := terms (Finset.range (N + 1)) (L * C₀) (by
      intro a mem
      have ha : a ≤ N := by have := Finset.mem_range.mp mem; omega
      exact (termBound a (ha.trans order)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ tall (ha.trans (Nat.le_succ N))) nonneg))
    have Llarge : 1 ≤ L := one_le_pow₀ tall
    have count : (N + 1 : ℝ) ≤ (M + 2 : ℝ) := by
      exact_mod_cast (show N + 1 ≤ M + 2 by omega)
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at payment
    calc
      _ ≤ ‖value‖ + ‖realTaylor N reference u v‖ := norm_sub_le _ _
      _ ≤ 2 + (N + 1 : ℝ) * (L * C₀) := add_le_add bounded payment
      _ ≤ 2 * L + (M + 2 : ℝ) * (L * C₀) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_right count (mul_nonneg Lnonneg nonneg))
      _ = _ := by ring

set_option maxHeartbeats 850000 in
/-- Fixed offsets of a profiled anchor family supply Taylor control on its
actual rooms. A fixed backstep bounds the part of each free-path anchor
window that reaches the working rooms.
Source: 04-calculus.tex:46–57,717–729,743–785. -/
theorem profiledAnchor_ordinaryTaylor (I : IndependentAnchorTests T names) (profile : OrdinaryAnchorProfileData I)
    : Nonempty (OrdinaryTaylorControl I.family R.taylorOrder) := by
  obtain ⟨K, bounded⟩ := isBounded_iff_forall_norm_le.mp R.ordinary.compact_closure.isBounded
  let M := max 0 K + ‖b‖
  have nonneg : 0 ≤ M := add_nonneg (le_max_left 0 _) (norm_nonneg _)
  have size (q : ℕ) (j : Fin n) : ‖offset I q j‖ ≤ M := by
    have target := bounded _ (subset_closure (T.ordinary_range (I.subsequence q)))
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_le_pi_norm _ j).trans (target.trans (le_max_right 0 _)))
      (by simpa only [Complex.norm_real] using norm_le_pi_norm b j))
  let P₀ := 2 + (max R.jetOrder R.taylorOrder + 2 : ℝ) * profile.control.constant
  have larger : profile.control.constant ≤ P₀ := by
    dsimp [P₀]
    have := mul_nonneg (show 0 ≤ ((max R.jetOrder R.taylorOrder : ℕ) : ℝ) + 1 by positivity)
      profile.control.constant_positive.le
    linarith
  let B := 1 + ‖b‖ + M * P₀
  have positive : 0 < B := by
    dsimp [B]
    linarith [norm_nonneg b, mul_nonneg nonneg (profile.control.constant_positive.le.trans larger)]
  let width (L : ℝ) := max R.backstep (L + 1)
  let small (L : ℝ) := (profile.control.smallJets (width L)).windowSup 1 profile.control.constant
    profile.control.constant_positive.le
  let modulus (L : ℝ) : VanishingModulus := {
    value := fun u => M * (small L).value u
    nonnegative := fun u => mul_nonneg nonneg ((small L).nonnegative u)
    tends_zero := by simpa only [mul_zero] using (small L).tends_zero.const_mul M }
  have jet (q : ℕ) (j : Fin n) (a : ℕ) {u : ℝ}
      (past : (I.family.test q).workingAnchor - R.backstep < u) :
      realJet a (fun v => ((I.family.test q).ordinary.real_reference v j : ℂ)) u =
        (if a = 0 then (b j : ℂ) else 0) +
          offset I q j • realJet a (fun v => ((profile.scalar q).real_reference v 0 : ℂ)) u := by
    rw [realJet_congr_nhds (referenceOnRay I profile q j past), profiled_realJet_affine]
  have boundedOnRay (q : ℕ) (j : Fin n) (a : ℕ) (order : a ≤ R.taylorOrder) {u : ℝ}
      (past : (I.family.test q).workingAnchor - R.backstep < u) :
      ‖realJet a (fun v => ((I.family.test q).ordinary.real_reference v j : ℂ)) u‖ ≤ B := by
    have scalar := profile.control.real_jet_bound q 0 a (order.trans (le_max_right _ _)) u
      (realDomains I profile q past).2 past.le
    have constant : ‖(if a = 0 then (b j : ℂ) else 0)‖ ≤ ‖b‖ := by
      split
      · simpa only [Complex.norm_real] using norm_le_pi_norm b j
      · rw [norm_zero]
        exact norm_nonneg _
    rw [jet q j a past]
    have scaled : ‖offset I q j • realJet a (fun v => ((profile.scalar q).real_reference v 0 : ℂ)) u‖ ≤
        M * profile.control.constant := by
      rw [norm_smul]
      exact mul_le_mul (size q j) scalar (norm_nonneg _) nonneg
    exact (norm_add_le _ _).trans ((add_le_add constant scaled).trans (by
      dsimp [B]
      linarith [mul_le_mul_of_nonneg_left larger nonneg]))
  refine ⟨⟨B, positive, modulus, ?_, ?_, ?_⟩⟩
  · intro q j a order u domain start
    rcases start.lt_or_eq with past | equality
    · exact boundedOnRay q j a order past
    · apply closeRealJetBound _ j a domain
      filter_upwards [self_mem_nhdsWithin] with v (after : u < v)
      exact boundedOnRay q j a order (equality.trans_lt after)
  · intro L q j a positiveOrder order u domain start near
    apply closeRealJetBound _ j a domain
    filter_upwards [Ioo_mem_nhdsGT (show u < u + 1 by linarith)] with v hv
    have past : (I.family.test q).workingAnchor - R.backstep < v := start.trans_lt hv.1
    have nearPoint : |v - u| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have nearProfile : |v - (I.family.test q).workingAnchor| ≤ width L := by
      have right := (abs_le.mp near).2
      have tuned := (I.family.test q).working_anchor_after_tuning
      have leftWidth := le_max_left R.backstep (L + 1)
      have rightWidth := le_max_right R.backstep (L + 1)
      dsimp [width]
      exact abs_le.mpr ⟨by linarith, by linarith [hv.2]⟩
    have scalar := profile.control.positive_jet_small (width L) q 0 a positiveOrder
      (order.trans (le_max_right _ _)) v (realDomains I profile q past).2 past.le nearProfile
    have scalarBound := profile.control.real_jet_bound q 0 a (order.trans (le_max_right _ _)) v
      (realDomains I profile q past).2 past.le
    have window : min ((profile.control.smallJets (width L)).value v) profile.control.constant ≤
        (small L).value u :=
      (profile.control.smallJets (width L)).le_windowSupValue
        (show |u - v| ≤ 1 by rw [abs_sub_comm u v]; exact nearPoint)
    rw [jet q j a past, ite_eq_right (Nat.ne_of_gt positiveOrder), zero_add, norm_smul]
    exact mul_le_mul (size q j) ((le_min scalar scalarBound).trans window) (norm_nonneg _) nonneg
  · intro q sign band j u v here start
    have past := here.1
    rw [(I.family.test q).geometry.common_start sign band, (I.family.test q).geometry_backstep,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re] at past
    simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero] at past
    have taylor := profile.control.comparison q sign band 0 u v here start
    have order : R.taylorOrder ≤ max R.jetOrder R.taylorOrder := le_max_right _ _
    have compare : ‖(profile.scalar q).value ((u : ℂ) + Complex.I * v) 0 -
        realTaylor R.taylorOrder (fun w => ((profile.scalar q).real_reference w 0 : ℂ)) u v‖ ≤
        P₀ * |v| ^ (R.taylorOrder + 1) :=
      scalarTaylor_truncate order profile.control.constant_positive.le _ u v _
        (fun a ha => profile.control.real_jet_bound q 0 a ha u (realDomains I profile q past).2 start)
        (profile.range q sign band _ here) taylor
    have equalTaylor : realTaylor R.taylorOrder (fun w => ((I.family.test q).ordinary.real_reference w j : ℂ)) u v =
        realTaylor R.taylorOrder
          (fun w => (b j : ℂ) + offset I q j • ((profile.scalar q).real_reference w 0 : ℂ)) u v := by
      unfold realTaylor
      exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·)
        (realJet_congr_nhds (referenceOnRay I profile q j past) a)
    rw [profile.values q _ j, equalTaylor, profiled_realTaylor_affine, smul_eq_mul]
    rw [show (b j : ℂ) + (profile.scalar q).value ((u : ℂ) + Complex.I * v) 0 * offset I q j -
        ((b j : ℂ) + offset I q j * realTaylor R.taylorOrder
          (fun w => ((profile.scalar q).real_reference w 0 : ℂ)) u v) =
        offset I q j * ((profile.scalar q).value ((u : ℂ) + Complex.I * v) 0 -
          realTaylor R.taylorOrder (fun w => ((profile.scalar q).real_reference w 0 : ℂ)) u v) by ring, norm_mul]
    have budget : M * P₀ ≤ B := by dsimp [B]; linarith [norm_nonneg b]
    calc
      _ ≤ M * (P₀ * |v| ^ (R.taylorOrder + 1)) := mul_le_mul (size q j) compare (norm_nonneg _) nonneg
      _ = (M * P₀) * |v| ^ (R.taylorOrder + 1) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right budget (pow_nonneg (abs_nonneg v) _)

#print axioms profiledAnchor_ordinaryTaylor

end Hilbert16.CleanRoom.JointGrowth
