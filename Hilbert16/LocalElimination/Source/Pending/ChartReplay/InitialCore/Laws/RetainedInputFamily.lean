import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BackgroundLowerOrder
/-! # Controlled families on retained inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R Q : PacketRequest m n k b}

private theorem canonicalReference_germ {N : ℕ} (O : OrdinaryTest n b N) (j : Fin n)
    (u : ℝ) (hu : (u : ℂ) ∈ O.domain) (a : ℕ) :
    realJet a (fun v => ((O.real_reference v j : ℝ) : ℂ)) u =
      realJet a (fun v : ℝ => ((O.value (v : ℂ) j).re : ℂ)) u := by
  apply realJet_congr_nhds
  have openReal := O.domain_open.preimage Complex.continuous_ofReal
  filter_upwards [openReal.mem_nhds hu] with v hv
  rw [O.real_agreement v hv]
  simp

/-- Use the real part of the ordinary function as its reference on all of
the real axis. The old reference gives the same jets on the test domain.
Source: 04-calculus.tex:34–57,223–231. -/
def ordinaryTest_canonicalReference {N : ℕ} (O : OrdinaryTest n b N) :
    OrdinaryTest n b N :=
  { O with
    real_reference := fun u j => (O.value u j).re
    real_agreement := fun u hu => by
      rw [O.real_agreement u hu]
      simp only [Complex.ofReal_re]
    slow_jets := fun j a positive order => by
      apply (O.slow_jets j a positive order).congr'
      filter_upwards [eventually_gt_atTop O.start] with u hu
      exact canonicalReference_germ O j u
        (O.forward_domain u (by simpa using hu) (by simpa using O.halfWidth_positive)) a }

/-- Weaken a finite test while taking its total real reference from the
same ordinary function. The working anchor and path stay fixed and the
bands begin at the cut for the new request.
Source: 04-calculus.tex:34–42,46–77. -/
def retainedInputTest (T : PacketTest F n b Q) (h : R.Refines Q) : PacketTest F n b R :=
  let U := T.weaken h
  { U with ordinary := ordinaryTest_canonicalReference U.ordinary }

/-- The same evaluation serves the retargeted test. Each atom keeps
its representative and lift on the retained part of its domain.
Source: 04-calculus.tex:90–109,223–241. -/
def retainedInputEvaluation {Tag : Type} {Core : PacketCore Tag F n b}
    {T : PacketTest F n b Q} (old : PacketEvaluation Core T) (h : R.Refines Q) :
    PacketEvaluation Core (retainedInputTest T h) :=
  { old.weaken h with requested_domains := (old.weaken h).requested_domains }

/-- Retargeting keeps each atom's lift and preserves domain membership
past the new cut. Only the background and logarithm atoms use the
restricted bands as their domains.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–241. -/
theorem retainedInputEvaluation_atom {Tag : Type} {Core : PacketCore Tag F n b}
    {T : PacketTest F n b Q} (old : PacketEvaluation Core T) (h : R.Refines Q)
    (a : PacketAtom Core) :
    (∀ z : ℂ, T.workingAnchor - R.backstep < z.re →
      (z ∈ a.domain (retainedInputEvaluation old h) ↔ z ∈ a.domain old)) ∧
    (a.evaluation (retainedInputEvaluation old h)).lift = (a.evaluation old).lift := by
  cases a with
  | raw | backgroundRaw | cutoff => exact ⟨fun _ _ => Iff.rfl, rfl⟩
  | background sign j _ | logarithm sign j _ =>
    exact ⟨fun _ past => ⟨fun hz => T.weaken_domain_subset h hz,
      fun hz => T.mem_weaken_domain h hz past⟩, rfl⟩

/-- The retained ordinary germ at a real sample anchor gives the same
finite jets on the retargeted test. Source: 04-calculus.tex:223–231. -/
theorem retainedInputTest_jetEquivalent (T : PacketTest F n b Q) (h : R.Refines Q)
    (r : ℕ) (z : ℂ) (hz : (z.re : ℂ) ∈ T.ordinary.domain) :
    TestsJetEquivalent r T (retainedInputTest T h) z :=
  ⟨rfl, rfl, fun a _ j => canonicalReference_germ T.ordinary j z.re hz a⟩

/-- A real affine constraint on the original ordinary function holds for
the retained test's total real reference. Source: 04-calculus.tex:34–42. -/
theorem retainedInputTest_affine (T : PacketTest F n b Q) (h : R.Refines Q)
    {p : ℕ} (M : Fin p → Fin n → ℝ)
    (value : ∀ z, OrdinaryConstraint b M (T.ordinary.value z)) (u : ℝ) :
    OrdinaryConstraint b M (fun j => ((retainedInputTest T h).ordinary.real_reference u j : ℂ)) := by
  intro e
  change ∑ j, (M e j : ℂ) * (((T.ordinary.value u j).re : ℂ) - (b j : ℂ)) = 0
  have real := congrArg Complex.re (value u e)
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using real
  · simp [Complex.im_sum, Complex.mul_im]

private theorem angularHeight_le {ι : Type} (A : ControlledPacketTests F b Q ι)
    (i : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    |z.im| ≤ A.commonBound ^ 2 := by
  let T := A.test i
  let G := T.geometry
  have after : (G.room sign j).start < z.re := hz.1
  have rate : 0 < T.path.rate j z.re := G.rates_positive sign j z.re after
  have log := G.reference_positive sign j j z.re after
  have lower := (G.real_rate_bounds sign j j z.re after).1
  have prod : 1 ≤ G.constant * T.path.rate j z.re := by
    have h := (div_le_iff₀ G.constant_positive).1 lower
    rw [mul_comm]
    exact log.le.trans h
  calc
    _ ≤ G.constant / T.path.rate j z.re := G.angular_width sign j z hz
    _ ≤ G.constant ^ 2 := by
      rw [div_le_iff₀ rate, pow_two, mul_assoc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left prod G.constant_positive.le
    _ ≤ _ := pow_le_pow_left₀ G.constant_positive.le (A.geometry_bound i) _

/-- The original family supplies the retargeted tests with one bound
for the lower-order background controls. Its threshold and moduli
still refer to the same angular geometry.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem exists_retainedInputFamily {ι : Type} (A : ControlledPacketTests F b Q ι)
    (h : R.Refines Q) :
    ∃ (B : ControlledPacketTests F b R ι) (K : ℝ),
      0 < K ∧ B.test = (fun i => retainedInputTest (A.test i) h) ∧
      B.commonBound = K ∧ B.threshold = A.threshold ∧ B.smallJets = A.smallJets ∧
      B.geometry_error = A.geometry_error ∧ B.polylogBound = A.polylogBound ∧
      B.bufferBound = A.bufferBound := by
  classical
  let V := A.commonBound ^ 2 + 1
  have hV : 0 < V := by dsimp [V]; positivity
  let J := Q.taylorOrder
  let T := R.taylorOrder
  have taylor : T ≤ J := h.2.2.2.2.2.2.2.2.2.1
  let factor := fun (x : ℝ) => ((J : ℝ) + 2) * x * (1 + V) ^ (J + 1)
  let K := max A.commonBound (factor A.commonBound)
  have hK : 0 < K := A.commonBound_positive.trans_le (le_max_left _ _)
  have controls (i : ι) (sign : Bool) (j l : Fin m) : ∃ c : ControlledBackground T,
      c.domain = (A.backgroundControl i sign j l).domain ∩ {z : ℂ | |z.im| < V} ∧
      c.value = (A.backgroundControl i sign j l).value ∧
      c.reference = (A.backgroundControl i sign j l).reference ∧
      c.constant = factor (A.backgroundControl i sign j l).constant :=
    Hilbert16.OneRateLayers.PathSupply.ControlledBackground.exists_lowerOrder
      (A.backgroundControl i sign j l) T taylor V hV
  choose control domain value reference constant using controls
  let tests := fun i => retainedInputTest (A.test i) h
  have hcut : ∀ i, (A.test i).workingAnchor - Q.backstep ≤ (A.test i).workingAnchor - R.backstep :=
    fun _ => sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _
  have hsub : ∀ i sign j, ((tests i).geometry.room sign j).domain ⊆
      ((A.test i).geometry.room sign j).domain := fun i _ _ _ hz => (A.test i).weaken_domain_subset h hz
  let B : ControlledPacketTests F b R ι :=
    { test := tests
      ordinary_forward_strip := fun i z hz hf hw =>
        A.ordinary_forward_strip i z (by
          rw [(A.test i).geometry_backstep]
          exact lt_of_le_of_lt (hcut i) hz) ((hcut i).trans hf) hw
      ordinary_room_width := fun i sign j z hz => A.ordinary_room_width i sign j z (hsub i sign j hz)
      anchorFloor := A.anchorFloor
      anchor_floor := A.anchor_floor
      startFloor := A.startFloor
      start_floor := fun i sign j hj => by
        have hfloor := A.start_floor i sign j hj
        rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at hfloor
        exact hfloor.trans (hcut i)
      polylogBound := A.polylogBound
      polylog_bound := A.polylog_bound
      bufferBound := A.bufferBound
      buffer_bound := A.buffer_bound
      free_rules := A.free_rules
      cap_control := A.cap_control.reindex id (fun _ => rfl)
        (fun _ => sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _)
      commonBound := K
      commonBound_positive := hK
      smallJets := A.smallJets
      threshold := A.threshold
      logarithm_comparisons := A.logarithm_comparisons
      speed_comparisons := A.speed_comparisons
      gap_comparisons := A.gap_comparisons
      speed_gap_comparisons := A.speed_gap_comparisons
      comparisons_diverge := A.comparisons_diverge
      ordinary_jet_bound := fun i j a ha u hu hf => by
        change ‖realJet a (fun v : ℝ => (((A.test i).ordinary.value (v : ℂ) j).re : ℂ)) u‖ ≤ K
        rw [← canonicalReference_germ (A.test i).ordinary j u hu a]
        exact (A.ordinary_jet_bound i j a (ha.trans h.2.2.2.2.2.2.2.2.1) u hu
          ((hcut i).trans hf)).trans (le_max_left _ _)
      positive_jet_small := fun L i j a positive ha u hu hf hw => by
        change ‖realJet a (fun v : ℝ => (((A.test i).ordinary.value (v : ℂ) j).re : ℂ)) u‖ ≤ _
        rw [← canonicalReference_germ (A.test i).ordinary j u hu a]
        exact A.positive_jet_small L i j a positive (ha.trans h.2.2.2.2.2.2.2.2.1) u hu
          ((hcut i).trans hf) hw
      backgroundControl := control
      background_domain := fun i sign j l z hz => by
        rw [domain]
        exact ⟨A.background_domain i sign j l ⟨hsub i sign j hz.1, (hcut i).trans hz.2⟩,
          (angularHeight_le A i sign j (hsub i sign j hz.1)).trans_lt (by dsimp [V]; linarith)⟩
      background_value := fun i sign j l z hz => by
        change (control i sign j l).value z =
          ((A.test i).geometry.determination sign j).background z l
        rw [value]
        exact A.background_value i sign j l (hsub i sign j hz)
      background_reference := fun i sign j l u => by
        rw [reference]
        exact A.background_reference i sign j l u
      background_bound := fun i sign j l => by
        rw [constant]
        apply le_trans _ (le_max_right A.commonBound _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (A.background_bound i sign j l) (by positivity))
          (pow_nonneg (by linarith) _)
      geometry_bound := fun i => (A.geometry_bound i).trans (le_max_left _ _)
      geometry_error := A.geometry_error
      geometry_error_bound := fun i u hf => A.geometry_error_bound i u ((hcut i).trans hf)
      individual_return := by
        intro W openW germ i
        obtain ⟨s, hs⟩ := A.individual_return W openW germ i
        let O := (A.test i).ordinary
        refine ⟨max s (O.start + 1), fun u hu => ?_⟩
        have after : O.start < u := by
          have h := (le_max_right s (O.start + 1)).trans hu
          linarith
        have domain : (u : ℂ) ∈ O.domain :=
          O.forward_domain u (by simpa using after) (by simpa using O.halfWidth_positive)
        change (fun j => (O.value u j).re) ∈ W
        rw [O.real_agreement u domain]
        exact hs u ((le_max_left _ _).trans hu)
      ordinary_room_growth := let ⟨K', bound⟩ := A.ordinary_room_growth
        ⟨K', fun i sign j z hz hf hr => bound i sign j z (hsub i sign j hz) ((hcut i).trans hf) hr⟩
      ordinary_room_drift := let ⟨K', bound⟩ := A.ordinary_room_drift
        ⟨K', fun i sign j z hz hf thin => by
          have hz' := hsub i sign j hz
          have start : (A.test i).geometry.commonStart < z.re :=
            ((A.test i).geometry.common_start sign j) ▸ hz'.1
          have realDomain : (z.re : ℂ) ∈ (A.test i).ordinary.domain :=
            A.ordinary_forward_strip i _ (by simpa using start)
              (by simpa using (hcut i).trans hf)
              (by simpa using (A.test i).ordinary.halfWidth_positive)
          change ‖(A.test i).ordinary.value z -
            (fun j => (((A.test i).ordinary.value z.re j).re : ℂ))‖ ≤ _
          rw [(A.test i).ordinary.real_agreement z.re realDomain]
          exact bound i sign j z hz' ((hcut i).trans hf) thin⟩
      ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrictReferenceGerms id
        (fun _ => rfl) hsub taylor (by
          intro i sign j l u v point
          let O := (A.test i).ordinary
          have before : (A.test i).geometry.commonStart < u := by
            rw [(A.test i).geometry_backstep]
            simpa using (A.test i).cut_lt_re_of_mem_room (hsub i sign j point)
          have center : (u : ℂ) ∈ O.domain := A.ordinary_forward_strip i _
            (by simpa using before)
            (by rw [← (A.test i).geometry_backstep]; simpa using before.le)
            (by simpa using O.halfWidth_positive)
          have openReal := O.domain_open.preimage Complex.continuous_ofReal
          filter_upwards [openReal.mem_nhds center] with w hw
          change ((O.value w l).re : ℂ) = (O.real_reference w l : ℂ)
          rw [O.real_agreement w hw]
          simp) }
  exact ⟨B, K, hK, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms exists_retainedInputFamily
#print axioms retainedInputEvaluation
#print axioms retainedInputTest_jetEquivalent
#print axioms retainedInputTest_affine

end Hilbert16.LocalElimination
