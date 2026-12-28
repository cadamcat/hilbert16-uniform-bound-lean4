import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.MonotoneRooms
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.OrdinaryTaylor
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWorkingRoomFacts
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledOrdinaryFamily
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledRoomDrift
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledRoomGrowth
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint

def fullDomainProfileOrdinaryTest {d n N : ℕ} (b target : Space d) {b0 : Space n}
    (scalar : OrdinaryTest 1 (0 : Space 1) N) (old : OrdinaryTest n b0 N) :
    OrdinaryTest d b N where
  domain := scalar.domain ∩ old.domain
  domain_open := scalar.domain_open.inter old.domain_open
  value := fun z => profiledOrdinaryValue b target (scalar.value z 0)
  holomorphic := by
    intro z hz
    apply analyticAt_pi_iff.mpr
    intro j
    change AnalyticAt ℂ
      (fun w => (b j : ℂ) + scalar.value w 0 * (((target j : ℝ) : ℂ) - (b j : ℂ))) z
    exact analyticAt_const.add
      ((analyticAt_pi_iff.mp (scalar.holomorphic z hz.1) 0).mul analyticAt_const)
  real_symmetric := by
    intro z hz hzs; funext j
    have hscalar := congrFun (scalar.real_symmetric z hz.1 hzs.1) 0
    simp only [profiledOrdinaryValue, star_add, star_mul, star_sub, hscalar]
    rw [show star (b j : ℂ) = (b j : ℂ) from Complex.conj_ofReal _,
      show star (target j : ℂ) = (target j : ℂ) from Complex.conj_ofReal _]
    ring
  start := max scalar.start old.start
  halfWidth := min scalar.halfWidth old.halfWidth
  halfWidth_positive := lt_min scalar.halfWidth_positive old.halfWidth_positive
  forward_domain := by
    intro z hs hw
    exact ⟨scalar.forward_domain z (lt_of_le_of_lt (le_max_left _ _) hs)
        (lt_of_lt_of_le hw (min_le_left _ _)),
      old.forward_domain z (lt_of_le_of_lt (le_max_right _ _) hs)
        (lt_of_lt_of_le hw (min_le_right _ _))⟩
  real_reference := fun u j => b j + scalar.real_reference u 0 * (target j - b j)
  real_agreement := by
    intro u hu; funext j
    have hs := congrFun (scalar.real_agreement u hu.1) (0 : Fin 1)
    simp only [profiledOrdinaryValue, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, hs]
  return_to_germ := by
    let affine : ComplexSpace 1 → ComplexSpace d := fun x j =>
      profiledOrdinaryValue b target (x 0) j
    have hcont : Continuous affine := by
      apply continuous_pi
      intro j
      change Continuous
        (fun x : ComplexSpace 1 => (b j : ℂ) + x 0 * (((target j : ℝ) : ℂ) - (b j : ℂ)))
      exact continuous_const.add ((continuous_apply (0 : Fin 1)).mul continuous_const)
    have hlim := (hcont.tendsto (0 : ComplexSpace 1)).comp scalar.return_to_germ
    have hfun : (fun u : ℝ => affine (scalar.value (u : ℂ))) =
        fun u : ℝ => profiledOrdinaryValue b target (scalar.value (u : ℂ) 0) := by
      funext u j; simp [affine, profiledOrdinaryValue]
    have hbase : affine (0 : ComplexSpace 1) = fun j => (b j : ℂ) := by
      funext j; simp [affine, profiledOrdinaryValue]
    rw [← hfun, ← hbase]
    exact hlim
  slow_jets := by
    intro j a ha haN
    let δ : ℂ := ((target j - b j : ℝ) : ℂ)
    have hlimit := Filter.Tendsto.const_mul δ (scalar.slow_jets 0 a ha haN)
    have hAffine : (fun v : ℝ => ((b j + scalar.real_reference v 0 * (target j - b j) : ℝ) : ℂ)) =
        fun v => (b j : ℂ) + δ • ((scalar.real_reference v 0 : ℝ) : ℂ) := by
      funext v; simp [δ, smul_eq_mul]; ring
    have hEq : (fun u : ℝ =>
          realJet a (fun v => ((b j + scalar.real_reference v 0 * (target j - b j) : ℝ) : ℂ)) u) =
        fun u => δ * realJet a (fun v => ((scalar.real_reference v 0 : ℝ) : ℂ)) u := by
      funext u
      rw [hAffine, profiled_realJet_affine]
      simp [ha.ne', smul_eq_mul]
    change Tendsto
      (fun u : ℝ =>
        realJet a (fun v => ((b j + scalar.real_reference v 0 * (target j - b j) : ℝ) : ℂ)) u)
      atTop (𝓝 0)
    rw [hEq]
    simpa using hlimit

private theorem ordinaryTest_returns {d N : ℕ} {b : Space d} (O : OrdinaryTest d b N)
    (U : Set (Space d)) (hU : IsOpen U) (hb : b ∈ U) :
    ∃ start : ℝ, ∀ u, start ≤ u → O.real_reference u ∈ U := by
  let reMap : ComplexSpace d → Space d := fun x j => (x j).re
  have hcont : Continuous reMap := continuous_pi fun j =>
    Complex.continuous_re.comp (continuous_apply j)
  have hrealValue : Tendsto (fun u : ℝ => fun j => (O.value (u : ℂ) j).re) atTop (𝓝 b) := by
    have h := hcont.continuousAt.tendsto.comp O.return_to_germ
    simpa [Function.comp_def, reMap, Complex.ofReal_re] using h
  have hrealReference : Tendsto O.real_reference atTop (𝓝 b) := by
    apply Filter.Tendsto.congr' _ hrealValue
    filter_upwards [Filter.eventually_gt_atTop O.start] with u hu
    have hdom : (u : ℂ) ∈ O.domain :=
      O.forward_domain (u : ℂ) (by simpa using hu) (by simpa using O.halfWidth_positive)
    funext j
    have hcoord := congrArg Complex.re (congrFun (O.real_agreement u hdom) j)
    simpa using hcoord
  exact eventually_atTop.1 (hrealReference.eventually (hU.mem_nhds hb))

private theorem scalar_room_drift {ι : Type} {m N : ℕ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N}
    {region : ι → Bool → Fin m → Set ℂ}
    {lower : ι → ℝ} (C0 : ScalarForwardRealControlData scalar lower 0)
    (after : ∀ i sign j z, z ∈ region i sign j → lower i ≤ z.re)
    (hdom : ∀ i sign j z, z ∈ region i sign j → z ∈ (scalar i).domain)
    (hreal : ∀ i sign j z, z ∈ region i sign j → (z.re : ℂ) ∈ (scalar i).domain) :
    ∃ D : ℝ, ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ region i sign j → |z.im| ≤ 1 →
        ‖(scalar i).value z - (scalar i).value (z.re : ℂ)‖ ≤ D * |z.im| := by
  refine ⟨C0.constant, fun i sign j z hz _ => ?_⟩
  have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]; exact Complex.re_add_im z
  have hdom' : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ (scalar i).domain := by
    rw [hz_eq]; exact hdom i sign j z hz
  have htaylor : realTaylor 0 (fun w => ((scalar i).real_reference w 0 : ℂ)) z.re z.im =
      (scalar i).value (z.re : ℂ) 0 := by
    have hagree := congrFun ((scalar i).real_agreement z.re (hreal i sign j z hz)) 0
    simp [realTaylor, realJet, hagree]
  have hcomp : ‖(scalar i).value z 0 - (scalar i).value (z.re : ℂ) 0‖ ≤ C0.constant * |z.im| := by
    simpa only [hz_eq, htaylor, Nat.zero_add, pow_one] using C0.comparison i z.re z.im hdom' (after i sign j z hz)
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg C0.constant_positive.le (abs_nonneg z.im))).2 fun l => ?_
  have hl0 : l = 0 := by ext; simp
  rw [hl0, Pi.sub_apply]
  exact hcomp

/-- A full-domain scalar profile lifts an old controlled family while retaining
its global ordinary projection and the full intersection of analytic domains.
Source: 03-separation.tex:91–112; 04-calculus.tex:40–77,745–784. -/
theorem passiveFullDomainProfileFamilyLift_exists {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F b W ι)
    (target : ι → Space (n + q))
    (target_range : ∀ i, (fun j => (target i j : ℂ)) ∈
      passiveWorkingSmaller r R.ordinary W.ordinary)
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) W.jetOrder)
    (controls : ScalarForwardRealControls scalar (fun i => (A.test i).workingAnchor - W.backstep))
    (strip : PassiveInitialScalarStripData scalar
      (fun i sign j => ((A.test i).geometry.room sign j).domain)
      (fun i => (A.test i).geometry.commonStart))
    (scalar_start : ∀ i, (scalar i).start ≤ (A.test i).workingAnchor - W.backstep)
    (scalar_range : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      ‖(scalar i).value z 0‖ ≤ 2)
    (projection : ∀ i z,
      passiveOrdinaryProjection (𝕜 := ℂ) n q
        (profiledOrdinaryValue (Fin.append b r) (target i) ((scalar i).value z 0)) =
          (A.test i).ordinary.value z)
    (scalar_deriv : ∃ D : ℝ, ∀ i sign j z,
      z ∈ ((A.test i).geometry.room sign j).domain → ‖deriv (scalar i).value z‖ ≤ D)
    (scalarTaylor : OrdinaryDerivativeTaylor scalar
      (fun i sign j => ((A.test i).geometry.room sign j).domain) W.taylorOrder) :
    ∃ L : PassiveFamilyLift r A R,
      (∀ i, (L.lift i).anchor = (A.test i).workingAnchor) ∧
      (∀ i, (L.lift i).ordinary.domain =
        (scalar i).domain ∩ (A.test i).ordinary.domain) ∧
      (∀ i, (L.lift i).ordinary.start = max (scalar i).start (A.test i).ordinary.start) ∧
      (∀ i, (L.lift i).ordinary.halfWidth =
        min (scalar i).halfWidth (A.test i).ordinary.halfWidth) ∧
      (∀ i z, (L.lift i).ordinary.value z =
        profiledOrdinaryValue (Fin.append b r) (target i) ((scalar i).value z 0)) ∧
      (∀ i u j, (L.lift i).ordinary.real_reference u j =
        Fin.append b r j + (scalar i).real_reference u 0 *
          (target i j - Fin.append b r j)) := by
  let base : Space (n + q) := Fin.append b r
  obtain ⟨C_box, hC_box⟩ := R.ordinary.compact_closure.isBounded.exists_norm_le
  let K : ℝ := 2 * |C_box|
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (abs_nonneg C_box)
  have htarget : ∀ i, ‖target i - base‖ ≤ K := by
    intro i
    let z : ComplexSpace (n + q) := fun j => (target i j : ℂ)
    have hzmem : z ∈ R.ordinary.smaller ∧
        passiveOrdinaryProjection (𝕜 := ℂ) n q z ∈ W.ordinary.smaller ∧
        dist (passivePartC z) (fun j => (r j : ℂ)) < R.ordinary.slack / 8 := by
      simpa only [passiveWorkingSmaller, mem_ofPred_eq] using target_range i
    have hcoe : ‖target i - base‖ ≤ ‖fun j => ((target i - base) j : ℂ)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      have hnorm : ‖(target i - base) j‖ = ‖((target i - base) j : ℂ)‖ := by
        simp only [Complex.norm_real, Real.norm_eq_abs]
      exact hnorm.trans_le (norm_le_pi_norm (fun l => ((target i - base) l : ℂ)) j)
    calc ‖target i - base‖ ≤ ‖fun j => ((target i - base) j : ℂ)‖ := hcoe
      _ = ‖z - fun j => (base j : ℂ)‖ := by
        congr 1; ext j; simp [z, Pi.sub_apply, Complex.ofReal_sub]
      _ ≤ ‖z‖ + ‖fun j => (base j : ℂ)‖ := norm_sub_le _ _
      _ ≤ |C_box| + |C_box| :=
        add_le_add ((hC_box _ (subset_closure hzmem.1)).trans (le_abs_self _))
          ((hC_box _ (subset_closure R.ordinary.contains_germ)).trans (le_abs_self _))
      _ = K := by ring
  have hroom_start : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).geometry.commonStart < z.re := by
    intro i sign j z hz
    have hz' := hz
    simp only [BandRoom.domain, mem_ofPred_eq] at hz'
    exact (A.test i).geometry.common_start sign j ▸ hz'.1
  have hscalar_dom : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ (scalar i).domain := fun i sign j z hz =>
    strip.forward_strip i z (hroom_start i sign j z hz) (strip.room_width i sign j z hz)
  have hscalar_real : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (z.re : ℂ) ∈ (scalar i).domain := fun i sign j z hz =>
    strip.forward_strip i (z.re : ℂ) (by simpa using hroom_start i sign j z hz)
      (by simpa using (scalar i).halfWidth_positive)
  have hold_real : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (z.re : ℂ) ∈ (A.test i).ordinary.domain := fun i sign j z hz =>
    A.ordinary_forward_strip i (z.re : ℂ) (by simpa using hroom_start i sign j z hz)
      ((A.test i).cut_le_re_of_mem_room (z := z) hz)
      (by simpa using (A.test i).ordinary.halfWidth_positive)
  rcases hW with ⟨_, _, hder, _, _, _, _, _, _, _, _, _, hlarger, _⟩
  have htube : W.ordinary.larger ⊆ passivePushLarger r R.ordinary := by
    intro t ht
    have hslice : t ∈ passivePushSmaller r R.ordinary := by
      simpa [passivePushRequest, requestWithWordsRoom, passivePushRoom, passivePlanningRoom,
        roomOfFacts, passivePlanningLarger] using hlarger ht
    refine ⟨passiveInsertC r t, subset_closure (by simpa [passivePushSmaller] using hslice), ?_⟩
    rw [dist_self]
    exact div_pos R.ordinary.slack_positive (by norm_num)
  obtain ⟨CN⟩ := controls W.jetOrder
  obtain ⟨C_zero⟩ := controls 0
  let O : ι → OrdinaryTest (n + q) base W.jetOrder := fun i =>
    fullDomainProfileOrdinaryTest base (target i) (scalar i) (A.test i).ordinary
  have hdelta : ∀ i j, ‖((target i j - base j : ℝ) : ℂ)‖ ≤ K := by
    intro i j
    calc ‖((target i j - base j : ℝ) : ℂ)‖ = ‖target i j - base j‖ := Complex.norm_real _
      _ = ‖(target i - base) j‖ := by simp
      _ ≤ ‖target i - base‖ := norm_le_pi_norm _ _
      _ ≤ K := htarget i
  have hJet : ∀ i j a u, realJet a (fun v => (((O i).real_reference v j : ℝ) : ℂ)) u =
      (if a = 0 then (base j : ℂ) else 0) +
        ((target i j - base j : ℝ) : ℂ) •
          realJet a (fun v => (((scalar i).real_reference v 0 : ℝ) : ℂ)) u := by
    intro i j a u
    have hAff : (fun v : ℝ => (((O i).real_reference v j : ℝ) : ℂ)) =
        fun v => (base j : ℂ) +
          ((target i j - base j : ℝ) : ℂ) • (((scalar i).real_reference v 0 : ℝ) : ℂ) := by
      funext v; simp [O, fullDomainProfileOrdinaryTest, smul_eq_mul]; ring
    rw [hAff]
    exact profiled_realJet_affine _ _ _ a u
  let jetConst : ℝ := ‖base‖ + K * CN.constant
  let newModulus (w : ℝ) : VanishingModulus := {
    value := fun u => (A.smallJets w).value u + K * CN.smallJets.value u
    nonnegative := fun u =>
      add_nonneg ((A.smallJets w).nonnegative u) (mul_nonneg hK0 (CN.smallJets.nonnegative u))
    tends_zero := by
      simpa using (A.smallJets w).tends_zero.add (Filter.Tendsto.const_mul K CN.smallJets.tends_zero)
  }
  let L : PassiveFamilyLift r A R := {
    lift := fun i => {
      ordinary := O i
      anchor := (A.test i).workingAnchor
      anchor_eq := rfl
      range := by
        intro sign j z hz
        refine ⟨⟨hscalar_dom i sign j z hz, ((A.test i).room_ordinary_range hz).1⟩, ?_⟩
        let val : ComplexSpace (n + q) :=
          profiledOrdinaryValue base (target i) ((scalar i).value z 0)
        let t : ComplexSpace n := (A.test i).ordinary.value z
        have ht : t ∈ W.ordinary.larger := ((A.test i).room_ordinary_range hz).2
        let s : ComplexSpace q := passivePartC val
        have hdist : dist s (fun l => (r l : ℂ)) < R.ordinary.slack / 2 := by
          let theta : ℂ := (scalar i).value z 0
          let Tc : ComplexSpace (n + q) := fun l => (target i l : ℂ)
          have hnear : dist (passivePartC Tc) (fun l => (r l : ℂ)) < R.ordinary.slack / 4 := by
            have hmem := target_range i
            simp only [passiveWorkingSmaller, mem_ofPred_eq] at hmem
            exact hmem.2.2.trans_le (by linarith [R.ordinary.slack_positive])
          have hle : ‖s - fun l => (r l : ℂ)‖ ≤
              ‖theta‖ * ‖passivePartC Tc - fun l => (r l : ℂ)‖ := by
            rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            intro l
            have hl : (s - fun l' => (r l' : ℂ)) l =
                theta * (passivePartC Tc - fun l' => (r l' : ℂ)) l := by
              simp only [s, val, passivePartC, profiledOrdinaryValue, Pi.sub_apply, base, Tc,
                theta, Fin.append_right]
              ring
            rw [hl, Complex.norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ l) (norm_nonneg _)
          calc dist s (fun l => (r l : ℂ))
              = ‖s - fun l => (r l : ℂ)‖ := dist_eq_norm _ _
            _ ≤ ‖theta‖ * dist (passivePartC Tc) (fun l => (r l : ℂ)) := by
                rw [dist_eq_norm]; exact hle
            _ ≤ 2 * dist (passivePartC Tc) (fun l => (r l : ℂ)) :=
                mul_le_mul_of_nonneg_right (scalar_range i sign j z hz) dist_nonneg
            _ < 2 * (R.ordinary.slack / 4) :=
                mul_lt_mul_of_pos_left hnear (by norm_num)
            _ = R.ordinary.slack / 2 := by ring
        have hwork := (passiveWorkingRoomFacts r R.ordinary).2 W.ordinary htube t ht s hdist
        have happend : Fin.append t s = val := by
          have hproj : passiveOrdinaryProjection (𝕜 := ℂ) n q val = t := projection i z
          rw [← hproj]
          funext l
          refine Fin.addCases (fun _ => ?_) (fun _ => ?_) l <;>
            simp [passiveOrdinaryProjection, coordinateSelector_apply, passivePartC, s]
        have hset : (passiveWorkingRequest r R W).ordinary.larger =
            passiveWorkingLarger r R.ordinary W.ordinary := rfl
        change val ∈ (passiveWorkingRequest r R W).ordinary.larger
        rw [← happend, hset]
        exact hwork
      start_le := max_le (scalar_start i) (A.test i).backstep_room
      value_eq := fun z => projection i z
    }
    bound := max A.commonBound jetConst
    bound_ge := le_max_left _ _
    modulus := newModulus
    modulus_ge := by
      intro w u
      dsimp [newModulus]
      linarith [mul_nonneg hK0 (CN.smallJets.nonnegative u)]
    jet_bound := by
      intro i j a ha u hu hf
      have hscalar := CN.real_jet_bound i a ha u hu.1 hf
      have hscaled : ‖((target i j - base j : ℝ) : ℂ) •
          realJet a (fun v => (((scalar i).real_reference v 0 : ℝ) : ℂ)) u‖ ≤
          K * CN.constant := by
        calc ‖_‖ ≤ ‖((target i j - base j : ℝ) : ℂ)‖ *
              ‖realJet a (fun v => (((scalar i).real_reference v 0 : ℝ) : ℂ)) u‖ := norm_smul_le _ _
          _ ≤ K * CN.constant := mul_le_mul (hdelta i j) hscalar (norm_nonneg _) hK0
      have hbcoord : ‖(base j : ℂ)‖ ≤ ‖base‖ := by simpa using norm_le_pi_norm base j
      have hle : ‖realJet a (fun v => (((O i).real_reference v j : ℝ) : ℂ)) u‖ ≤ jetConst := by
        rw [hJet i j a u]
        by_cases ha0 : a = 0
        · subst ha0
          simp only [↓reduceIte]
          exact (norm_add_le _ _).trans (add_le_add hbcoord hscaled)
        · simp only [ha0, ↓reduceIte, zero_add]
          exact hscaled.trans (le_add_of_nonneg_left (norm_nonneg base))
      exact hle.trans (le_max_right _ _)
    jet_small := by
      intro w i j a ha0 ha u hu hf _
      have hscalar := CN.positive_jet_small i a ha0 ha u hu.1 hf
      have hscaled : ‖((target i j - base j : ℝ) : ℂ) •
          realJet a (fun v => (((scalar i).real_reference v 0 : ℝ) : ℂ)) u‖ ≤
          K * CN.smallJets.value u := by
        calc ‖_‖ ≤ ‖((target i j - base j : ℝ) : ℂ)‖ *
              ‖realJet a (fun v => (((scalar i).real_reference v 0 : ℝ) : ℂ)) u‖ := norm_smul_le _ _
          _ ≤ K * CN.smallJets.value u := mul_le_mul (hdelta i j) hscalar (norm_nonneg _) hK0
      rw [hJet i j a u]
      simp only [Nat.ne_of_gt ha0, ↓reduceIte, zero_add]
      exact hscaled.trans (le_add_of_nonneg_left ((A.smallJets w).nonnegative u))
    returns := fun U hU hb i => ordinaryTest_returns (O i) U hU hb
    words_le := fun v hv => hder (((passiveWordFacts n q k).2.1 R.derivatives v).2 hv)
    forward_strip := fun i z hz hw =>
      ⟨strip.forward_strip i z hz (lt_of_lt_of_le hw (min_le_left _ _)),
        A.ordinary_forward_strip i z hz ((A.test i).cut_lt_of_commonStart_lt hz).le
          (lt_of_lt_of_le hw (min_le_right _ _))⟩
    room_width := fun i sign j z hz =>
      lt_min (strip.room_width i sign j z hz) (A.ordinary_room_width i sign j z hz)
    growth := OrdinaryRoomGrowth.of_profiled _ A.threshold A.bufferBound A.buffer_bound
      (fun i => (scalar i).value) target K hK0 htarget
      (fun _ _ => rfl)
      (fun i sign j z hz =>
        ((scalar i).holomorphic z (hscalar_dom i sign j z hz)).differentiableAt)
      scalar_deriv
    drift := OrdinaryRoomDrift.of_profiled _ (fun i => (scalar i).value)
      target K hK0 htarget
      (fun _ _ => rfl)
      (fun i sign j z hz _ => ⟨hscalar_real i sign j z hz, hold_real i sign j z hz⟩)
      (by
        obtain ⟨D, hD⟩ := scalar_room_drift C_zero
          (fun i sign j z hz => (A.test i).cut_le_re_of_mem_room hz)
          hscalar_dom hscalar_real
        exact ⟨D, fun i sign j z hz _ => hD i sign j z hz⟩)
    ordinaryTaylor := ordinaryDerivativeTaylor_of_profile scalarTaylor O target K hK0 htarget
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  }
  exact ⟨L, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩

end Hilbert16.OrdinaryPacketPackages
