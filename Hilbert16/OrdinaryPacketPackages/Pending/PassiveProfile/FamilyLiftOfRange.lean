import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.OrdinaryTaylor
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.InitialFamilyLift
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledOrdinaryFamily
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledRoomDrift
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledRoomGrowth
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint

open private ordinaryTest_returns scalar_room_drift
    from Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.InitialFamilyLift

/- Copy the accepted initial family lift using the supplied K and target
bound in place of its compact-room estimate. Fill the value half of range
from the supplied actual room membership; keep the scalar and old-domain
membership argument. Reuse its private ordinary-test, real-jet, return and
drift helpers through OpenPrivate. All remaining family fields and the six
returned identities are the same construction, with no new room choice. -/
/-- A bounded scalar profile lifts a controlled family when its actual values
on the chosen rooms lie in the required ordinary range.
Source: 03-separation.tex:91–112; 04-calculus.tex:40–82,745–784. -/
theorem passiveProfileFamilyLift_of_range {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F b W ι)
    (target : ι → Space (n + q)) (K : ℝ) (hK : 0 ≤ K)
    (target_bound : ∀ i, ‖target i - Fin.append b r‖ ≤ K)
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) W.jetOrder)
    (controls : ScalarForwardRealControls scalar (fun i => (A.test i).workingAnchor - W.backstep))
    (strip : PassiveInitialScalarStripData scalar
      (fun i sign j => ((A.test i).geometry.room sign j).domain)
      (fun i => (A.test i).geometry.commonStart))
    (scalar_start : ∀ i, (scalar i).start ≤ (A.test i).workingAnchor - W.backstep)
    (projection : ∀ i z,
      passiveOrdinaryProjection (𝕜 := ℂ) n q
        (profiledOrdinaryValue (Fin.append b r) (target i) ((scalar i).value z 0)) =
          (A.test i).ordinary.value z)
    (range : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      profiledOrdinaryValue (Fin.append b r) (target i) ((scalar i).value z 0) ∈
        (passiveWorkingRequest r R W).ordinary.larger)
    (scalar_deriv : ∃ D : ℝ, ∀ i sign j z,
      z ∈ ((A.test i).geometry.room sign j).domain → ‖deriv (scalar i).value z‖ ≤ D)
    (ordinaryTaylor : OrdinaryDerivativeTaylor (fun i =>
      fullDomainProfileOrdinaryTest (Fin.append b r) (target i) (scalar i) (A.test i).ordinary)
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
  have hprofile_range :
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
        profiledOrdinaryValue base (target i) ((scalar i).value z 0) ∈
          (passiveWorkingRequest r R W).ordinary.larger := by
    simpa [base] using range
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
  rcases hW with ⟨_, _, hder, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨CN⟩ := controls W.jetOrder
  obtain ⟨C_zero⟩ := controls 0
  let O : ι → OrdinaryTest (n + q) base W.jetOrder := fun i =>
    fullDomainProfileOrdinaryTest base (target i) (scalar i) (A.test i).ordinary
  have hdelta : ∀ i j, ‖((target i j - base j : ℝ) : ℂ)‖ ≤ K := by
    intro i j
    calc ‖((target i j - base j : ℝ) : ℂ)‖ = ‖target i j - base j‖ := Complex.norm_real _
      _ = ‖(target i - base) j‖ := by simp
      _ ≤ ‖target i - base‖ := norm_le_pi_norm _ _
      _ ≤ K := target_bound i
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
      add_nonneg ((A.smallJets w).nonnegative u) (mul_nonneg hK (CN.smallJets.nonnegative u))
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
        simpa [O, fullDomainProfileOrdinaryTest] using hprofile_range i sign j z hz
      start_le := max_le (scalar_start i) (A.test i).backstep_room
      value_eq := fun z => by simpa [O, fullDomainProfileOrdinaryTest, base] using projection i z
    }
    bound := max A.commonBound jetConst
    bound_ge := le_max_left _ _
    modulus := newModulus
    modulus_ge := by
      intro w u
      dsimp [newModulus]
      linarith [mul_nonneg hK (CN.smallJets.nonnegative u)]
    jet_bound := by
      intro i j a ha u hu hf
      have hscalar := CN.real_jet_bound i a ha u hu.1 hf
      have hscaled : ‖((target i j - base j : ℝ) : ℂ) •
          realJet a (fun v => (((scalar i).real_reference v 0 : ℝ) : ℂ)) u‖ ≤
          K * CN.constant := by
        calc ‖_‖ ≤ ‖((target i j - base j : ℝ) : ℂ)‖ *
              ‖realJet a (fun v => (((scalar i).real_reference v 0 : ℝ) : ℂ)) u‖ := norm_smul_le _ _
          _ ≤ K * CN.constant := mul_le_mul (hdelta i j) hscalar (norm_nonneg _) hK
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
          _ ≤ K * CN.smallJets.value u := mul_le_mul (hdelta i j) hscalar (norm_nonneg _) hK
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
      (fun i => (scalar i).value) target K hK target_bound
      (fun _ _ => rfl)
      (fun i sign j z hz =>
        ((scalar i).holomorphic z (hscalar_dom i sign j z hz)).differentiableAt)
      scalar_deriv
    drift := OrdinaryRoomDrift.of_profiled _ (fun i => (scalar i).value)
      target K hK target_bound
      (fun _ _ => rfl)
      (fun i sign j z hz _ => ⟨hscalar_real i sign j z hz, hold_real i sign j z hz⟩)
      (by
        obtain ⟨D, hD⟩ := scalar_room_drift C_zero
          (fun i sign j z hz => (A.test i).cut_le_re_of_mem_room hz)
          hscalar_dom hscalar_real
        exact ⟨D, fun i sign j z hz _ => hD i sign j z hz⟩)
    ordinaryTaylor := ordinaryTaylor
  }
  exact ⟨L, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The exact passive profile forms a controlled family on the original rooms
when its scalar supplies the differentiated Taylor comparison.
Source: 04-calculus.tex:46–77,725–729,746–784. -/
theorem passiveProfileControlledFamily_of_range {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F b W ι)
    (target : ι → Space (n + q)) (K : ℝ) (hK : 0 ≤ K)
    (displacement : ∀ i, ‖target i - Fin.append b r‖ ≤ K)
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) W.jetOrder)
    (controls : ScalarForwardRealControls scalar (fun i => (A.test i).workingAnchor - W.backstep))
    (strip : PassiveInitialScalarStripData scalar
      (fun i sign j => ((A.test i).geometry.room sign j).domain)
      (fun i => (A.test i).geometry.commonStart))
    (scalar_start : ∀ i, (scalar i).start ≤ (A.test i).workingAnchor - W.backstep)
    (projection : ∀ i z,
      passiveOrdinaryProjection (𝕜 := ℂ) n q
        (profiledOrdinaryValue (Fin.append b r) (target i) ((scalar i).value z 0)) =
          (A.test i).ordinary.value z)
    (range : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      profiledOrdinaryValue (Fin.append b r) (target i) ((scalar i).value z 0) ∈
        (passiveWorkingRequest r R W).ordinary.larger)
    (scalar_deriv : ∃ D : ℝ, ∀ i sign j z,
      z ∈ ((A.test i).geometry.room sign j).domain → ‖deriv (scalar i).value z‖ ≤ D)
    (scalarTaylor : OrdinaryDerivativeTaylor scalar
      (fun i sign j => ((A.test i).geometry.room sign j).domain) W.taylorOrder) :
    ∃ L : PassiveFamilyLift r A R,
      (∀ i, (L.family.test i).workingAnchor = (A.test i).workingAnchor) ∧
      (∀ i, (L.family.test i).ordinary.domain =
        (scalar i).domain ∩ (A.test i).ordinary.domain) ∧
      (∀ i z, (L.family.test i).ordinary.value z =
        profiledOrdinaryValue (Fin.append b r) (target i) ((scalar i).value z 0)) ∧
      (∀ i u j, (L.family.test i).ordinary.real_reference u j =
        Fin.append b r j + (scalar i).real_reference u 0 * (target i j - Fin.append b r j)) := by
  obtain ⟨L, anchor, domain, _, _, value, reference⟩ :=
    passiveProfileFamilyLift_of_range r R W hW A target K hK displacement scalar controls
      strip scalar_start projection range scalar_deriv
      (ordinaryDerivativeTaylor_of_profile scalarTaylor _ target K hK displacement
        (fun _ _ => rfl) (fun _ _ _ => rfl))
  exact ⟨L, anchor, domain, value, reference⟩

#print axioms passiveProfileControlledFamily_of_range

end Hilbert16.OrdinaryPacketPackages
