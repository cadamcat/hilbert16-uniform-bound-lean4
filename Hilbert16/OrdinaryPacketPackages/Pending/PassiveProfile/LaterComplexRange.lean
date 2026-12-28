import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.UniversalRoomWidth
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWorkingRoomFacts
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Set Filter
open scoped Topology

private theorem realTaylor_order_zero (reference : ℝ → ℂ) (u v : ℝ) :
    realTaylor 0 reference u v = reference u := by
  unfold realTaylor
  rw [Finset.sum_range_one]
  have hpow : (Complex.I * (v : ℂ)) ^ 0 = 1 := pow_zero _
  have hfact : ((0).factorial : ℂ) = 1 := by simp [Nat.factorial_zero]
  have hjet : realJet 0 reference u = reference u := by
    simp [realJet, Function.iterate_zero]
  rw [hpow, hfact, hjet]
  simp

private lemma append_passiveOrdinaryProjection_passivePartC {n q : ℕ}
    (x : ComplexSpace (n + q)) :
    Fin.append (passiveOrdinaryProjection (𝕜 := ℂ) n q x) (passivePartC x) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [passiveOrdinaryProjection, coordinateSelector_apply, Fin.append_left]
  · simp [passivePartC, Fin.append_right]

private lemma dist_passivePartC_profiledOrdinaryValue_le
    {n q : ℕ} (b : Space n) (r : Space q) (target : Space (n + q)) (K : ℝ)
    (hK : 0 ≤ K) (target_bound : ‖target - Fin.append b r‖ ≤ K) (theta₁ theta₂ : ℂ) :
    dist (passivePartC (profiledOrdinaryValue (Fin.append b r) target theta₁))
         (passivePartC (profiledOrdinaryValue (Fin.append b r) target theta₂)) ≤
      ‖theta₁ - theta₂‖ * K := by
  rw [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hK)]
  intro j
  have hcoord :
    (passivePartC (profiledOrdinaryValue (Fin.append b r) target theta₁) -
     passivePartC (profiledOrdinaryValue (Fin.append b r) target theta₂)) j =
    (theta₁ - theta₂) * ((target (Fin.natAdd n j) : ℂ) - ((Fin.append b r) (Fin.natAdd n j) : ℂ)) := by
    simp [passivePartC, profiledOrdinaryValue, Pi.sub_apply]
    ring
  rw [hcoord, norm_mul]
  have hdiff : ((target (Fin.natAdd n j) : ℂ) - ((Fin.append b r) (Fin.natAdd n j) : ℂ)) =
      (((target - Fin.append b r) (Fin.natAdd n j) : ℝ) : ℂ) := by
    simp [Pi.sub_apply]
  rw [hdiff, Complex.norm_real]
  have hbound : ‖(target - Fin.append b r) (Fin.natAdd n j)‖ ≤ K :=
    (norm_le_pi_norm (target - Fin.append b r) (Fin.natAdd n j)).trans target_bound
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

/-- A retained real passive margin gives complex range on sufficiently late
angular rooms, with one shift for the fixed family and requested backstep.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:46–77,775–784. -/
/- The order-zero Taylor control bounds scalar drift by C times the height.
Multiply by the fixed target bound. All old working anchors are bounded below;
the universal angular height bound therefore makes this drift less than one
eighth slack after one common shift. The supplied real quarter-slack margin
then gives distance less than half slack. Source range and the supplied tube
inclusion give full working range. Advancing the starts retains the same real
margin. Domain coverage is supplied on the actual new rooms, not inferred. -/
theorem passiveProfile_laterComplexRange_exists
    {m n q k N : ℕ} {F : FlagSignature m k} {b : Space n}
    (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r))
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (A : ControlledPacketTests F (Fin.append b r) R ℕ)
    (target : ℕ → Space (n + q)) (K : ℝ) (nonnegative : 0 ≤ K)
    (target_bound : ∀ a, ‖target a - Fin.append b r‖ ≤ K)
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    (controls : ScalarForwardRealControls scalar (fun a => (A.test a).geometry.commonStart))
    (value : ∀ a z, (A.test a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0))
    (real_margin : ∀ a (u : ℝ), (A.test a).geometry.commonStart < u →
      dist (passivePartC ((A.test a).ordinary.value (u : ℂ)))
        (fun j => (r j : ℂ)) ≤ O.slack / 4)
    (backstep : ℝ) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∀ (W : PacketRequest m n k b) (B : ControlledPacketTests F b W ℕ),
      W.ordinary.larger ⊆ passivePushLarger r O →
      (∀ a, (A.test a).workingAnchor + shift - backstep ≤
        (B.test a).geometry.commonStart) →
      PassiveInitialScalarStripData scalar
        (fun a sign j => ((B.test a).geometry.room sign j).domain)
        (fun a => (B.test a).geometry.commonStart) →
      (∀ a z, passiveOrdinaryProjection (𝕜 := ℂ) n q
        (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0)) =
          (B.test a).ordinary.value z) →
      (∀ a sign j z, z ∈ ((B.test a).geometry.room sign j).domain →
        profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0) ∈
          passiveWorkingLarger r O W.ordinary) ∧
      ∀ a (u : ℝ), (B.test a).geometry.commonStart < u →
        dist (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a)
          ((scalar a).value (u : ℂ) 0))) (fun j => (r j : ℂ)) ≤ O.slack / 4 := by
  obtain ⟨data0⟩ := controls 0
  let C0 : ℝ := data0.constant
  have hC0 : 0 ≤ C0 := data0.constant_positive.le
  have hpos_slack : 0 < O.slack := O.slack_positive
  have hpos_one : 0 < 1 + 32 * C0 * K / O.slack := by
    have hterm : 0 ≤ 32 * C0 * K / O.slack :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) nonnegative) hpos_slack.le
    linarith
  let Y : ℝ := Real.log (1 + 32 * C0 * K / O.slack) + 1
  let X : ℝ := max 1 Y
  let minShift : ℝ := max 0 (max backstep (A.anchorFloor + backstep + X + 1))
  refine ⟨minShift, le_max_left 0 _, ?_⟩
  intro shift hshift W B hW hstart hstrip hproj
  have hshift_bs : backstep ≤ shift :=
    (le_max_of_le_right (le_max_left _ _)).trans hshift
  have hshift_X : A.anchorFloor + backstep + X + 1 ≤ shift :=
    (le_max_of_le_right (le_max_right _ _)).trans hshift
  have hold_before : ∀ a, (A.test a).geometry.commonStart < (A.test a).workingAnchor := by
    intro a
    exact (A.test a).commonStart_lt_workingAnchor
  constructor
  · intro a sign j z hz
    let u : ℝ := z.re
    let v : ℝ := z.im
    have hz_start : (B.test a).geometry.commonStart < z.re := by
      have := hz.1
      rwa [(B.test a).geometry.common_start sign j] at this
    have hz_width : |z.im| < (scalar a).halfWidth := hstrip.room_width a sign j z hz
    have hz_domain : z ∈ (scalar a).domain := hstrip.forward_strip a z hz_start hz_width
    have hu_domain : (u : ℂ) ∈ (scalar a).domain := by
      apply hstrip.forward_strip a (u : ℂ)
      · simpa using hz_start
      · simpa using (scalar a).halfWidth_positive
    have hext_z : (u : ℂ) + Complex.I * v = z := by apply Complex.ext <;> simp [u, v]
    have hext_u : (u : ℂ) + Complex.I * (0 : ℝ) = (u : ℂ) := by apply Complex.ext <;> simp
    have after : (A.test a).geometry.commonStart ≤ u := by
      dsimp [u]
      linarith [hold_before a, hstart a]
    have hcomp_z := data0.comparison a u v (by rwa [hext_z]) after
    have hcomp_u := data0.comparison a u 0 (by rwa [hext_u]) after
    have htaylor_z := realTaylor_order_zero (fun w => ((scalar a).real_reference w 0 : ℂ)) u v
    have htaylor_u := realTaylor_order_zero (fun w => ((scalar a).real_reference w 0 : ℂ)) u 0
    rw [htaylor_z, Nat.zero_add, pow_one, hext_z] at hcomp_z
    rw [htaylor_u, Nat.zero_add, pow_one, hext_u] at hcomp_u
    have hcomp_u_zero : ‖(scalar a).value (u : ℂ) 0 - ((scalar a).real_reference u 0 : ℂ)‖ = 0 := by
      have hzero : C0 * |(0 : ℝ)| = 0 := by simp
      rw [hzero] at hcomp_u
      exact le_antisymm hcomp_u (norm_nonneg _)
    have hdiff_scalar : ‖(scalar a).value z 0 - (scalar a).value (u : ℂ) 0‖ ≤ C0 * |z.im| := by
      have htri := norm_sub_le
        ((scalar a).value z 0 - ((scalar a).real_reference u 0 : ℂ))
        ((scalar a).value (u : ℂ) 0 - ((scalar a).real_reference u 0 : ℂ))
      have heq_diff :
        ((scalar a).value z 0 - ((scalar a).real_reference u 0 : ℂ)) -
        ((scalar a).value (u : ℂ) 0 - ((scalar a).real_reference u 0 : ℂ)) =
        (scalar a).value z 0 - (scalar a).value (u : ℂ) 0 := by ring
      rw [heq_diff] at htri
      rw [hcomp_u_zero, add_zero] at htri
      exact htri.trans hcomp_z
    have hdist_val :
      dist (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0)))
           (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value (u : ℂ) 0))) ≤
        C0 * K * |z.im| := by
      have hdist := dist_passivePartC_profiledOrdinaryValue_le b r (target a) K nonnegative (target_bound a)
        ((scalar a).value z 0) ((scalar a).value (u : ℂ) 0)
      have hle : ‖(scalar a).value z 0 - (scalar a).value (u : ℂ) 0‖ * K ≤ (C0 * |z.im|) * K :=
        mul_le_mul_of_nonneg_right hdiff_scalar nonnegative
      have heq : (C0 * |z.im|) * K = C0 * K * |z.im| := by ring
      exact (hdist.trans hle).trans_eq heq
    have hanchor_floor : -A.anchorFloor ≤ (A.test a).workingAnchor :=
      (A.anchor_floor a).trans (A.test a).working_anchor_after_tuning
    have hBstart : X + 1 ≤ (B.test a).geometry.commonStart := by
      have h1 : X + 1 ≤ (A.test a).workingAnchor + shift - backstep := by linarith [hanchor_floor, hshift_X]
      exact h1.trans (hstart a)
    have hX_lt_zre : X < z.re := by linarith [hBstart, hz_start]
    have h1_le_zre : 1 ≤ z.re := (le_max_left 1 Y).trans hX_lt_zre.le
    have him_raw := angularRooms_im_lt_four_div_exp (B.test a).geometry sign j z hz h1_le_zre
    have hexp_lt : Real.exp X < Real.exp z.re := Real.exp_lt_exp.mpr hX_lt_zre
    have hdiv_lt : 4 / Real.exp z.re < 4 / Real.exp X :=
      div_lt_div_of_pos_left (by norm_num) (Real.exp_pos X) hexp_lt
    have him : |z.im| < 4 / Real.exp X := him_raw.trans hdiv_lt
    have hlog_lt : Real.log (1 + 32 * C0 * K / O.slack) < X := by
      have hY : Y ≤ X := le_max_right 1 Y
      linarith [show Real.log (1 + 32 * C0 * K / O.slack) < Y by dsimp [Y]; linarith]
    have hX_exp : 32 * C0 * K / O.slack < Real.exp X := by
      have hlt := (Real.log_lt_iff_lt_exp hpos_one).mp hlog_lt
      have : 32 * C0 * K / O.slack < 1 + 32 * C0 * K / O.slack := by linarith
      exact this.trans hlt
    have h32 : 32 * C0 * K < Real.exp X * O.slack := (div_lt_iff₀ hpos_slack).mp hX_exp
    have hdiv : 4 * C0 * K / Real.exp X < O.slack / 8 := by
      rw [div_lt_iff₀ (Real.exp_pos X)]
      linarith
    have hC0K : 0 ≤ C0 * K := mul_nonneg hC0 nonnegative
    have him_le : C0 * K * |z.im| ≤ C0 * K * (4 / Real.exp X) :=
      mul_le_mul_of_nonneg_left him.le hC0K
    have heq_drift : C0 * K * (4 / Real.exp X) = 4 * C0 * K / Real.exp X := by ring
    have hdrift : C0 * K * |z.im| < O.slack / 8 := him_le.trans_lt (heq_drift.symm ▸ hdiv)
    have hu_A : (A.test a).geometry.commonStart < u := by
      have h1 := hold_before a
      have h2 : (A.test a).workingAnchor ≤ (B.test a).geometry.commonStart := by
        have := hstart a
        linarith [hshift_bs]
      exact h1.trans_le (h2.trans hz_start.le)
    have hreal : dist (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value (u : ℂ) 0)))
        (fun j => (r j : ℂ)) ≤ O.slack / 4 := by
      have hrm := real_margin a u hu_A
      have hval := value a (u : ℂ)
      rwa [hval] at hrm
    have hdist_total :
      dist (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0)))
           (fun j => (r j : ℂ)) ≤
        C0 * K * |z.im| + O.slack / 4 := by
      have := dist_triangle (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0)))
        (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value (u : ℂ) 0)))
        (fun j => (r j : ℂ))
      exact this.trans (add_le_add hdist_val hreal)
    have hs : dist (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0)))
        (fun j => (r j : ℂ)) < O.slack / 2 := by
      have hquarter : C0 * K * |z.im| + O.slack / 4 < O.slack / 2 := by linarith [hdrift, hpos_slack]
      exact hdist_total.trans_lt hquarter
    have ht : passiveOrdinaryProjection (𝕜 := ℂ) n q
        (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0)) ∈ W.ordinary.larger := by
      rw [hproj a z]
      exact ((B.test a).room_ordinary_range hz).2
    have hmem := (passiveWorkingRoomFacts r O).2 W.ordinary hW
      (passiveOrdinaryProjection (𝕜 := ℂ) n q (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0)))
      ht
      (passivePartC (profiledOrdinaryValue (Fin.append b r) (target a) ((scalar a).value z 0)))
      hs
    rw [append_passiveOrdinaryProjection_passivePartC] at hmem
    exact hmem
  · intro a u hu
    have hu_A : (A.test a).geometry.commonStart < u := by
      have h1 := hold_before a
      have h2 : (A.test a).workingAnchor ≤ (B.test a).geometry.commonStart := by
        have := hstart a
        linarith [hshift_bs]
      exact h1.trans_le (h2.trans hu.le)
    have hrm := real_margin a u hu_A
    have hval := value a (u : ℂ)
    rwa [hval] at hrm

end Hilbert16.OrdinaryPacketPackages
