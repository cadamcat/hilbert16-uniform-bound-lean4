import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.OrdinaryTaylor
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.AffineOrdinaryDeriv
import Hilbert16.OrdinaryPacketPackages.Pending.AffineOrdinaryDrift
/-!
# Packet tests and controlled families under an affine ordinary change

An old packet test is carried to the new germ point by changing only its
ordinary test; the free path, anchor and angular geometry are kept. The changed
input composed with the affine change of inputs is the old input. Controlled
families keep their thresholds and geometry; their ordinary controls are
multiplied by fixed constants of the change.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} (b c : Space n) (L : Space n ≃L[ℝ] Space n)

theorem complexAffinePacketInput_append (u : ComplexSpace n) (f : ComplexSpace k) :
    complexAffinePacketInput k b c L (Fin.append u f) =
      Fin.append (complexAffineOrdinary b c L u) f := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [complexAffinePacketInput_ordinary, Fin.append_left]
    congr 1
    funext l
    rw [Fin.append_left]
  · rw [complexAffinePacketInput_free, Fin.append_right, Fin.append_right]

/-- Carry an old packet test to the new germ point. -/
def pullPacketTest {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    PacketTest F n c (pullRequest b c L R) where
  path := T.path
  ordinary := affineOrdinaryTest b c L T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := by
    intro sign j z hz _
    obtain ⟨hdom, hval⟩ := T.room_ordinary_range hz
    refine ⟨hdom, ?_⟩
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm (T.ordinary.value z)) ∈
      R.ordinary.larger
    rwa [complexAffineOrdinary_right_inv]
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

theorem pullPacketTest_input {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    complexAffinePacketInput k b c L ((pullPacketTest b c L T).input z) = T.input z := by
  change complexAffinePacketInput k b c L
      (Fin.append (complexAffineOrdinary c b L.symm (T.ordinary.value z))
        (fun j => Complex.exp (T.path.freeLog z j))) = _
  rw [complexAffinePacketInput_append, complexAffineOrdinary_right_inv]
  rfl

/-- Scale a vanishing modulus by a nonnegative constant. -/
def scaleModulus (V : VanishingModulus) (a : ℝ) (ha : 0 ≤ a) : VanishingModulus where
  value u := a * V.value u
  nonnegative u := mul_nonneg ha (V.nonnegative u)
  tends_zero := by simpa using V.tends_zero.const_mul a

/-- A bound for the coefficients of the inverse linear part. -/
def inverseBound : ℝ := (n : ℝ) * ‖L.symm.toContinuousLinearMap‖ + 1

theorem inverseBound_pos : 0 < inverseBound L := by
  unfold inverseBound
  positivity

theorem inverse_coeff_le (i j : Fin n) :
    ‖L.symm.toContinuousLinearMap (Pi.single i 1) j‖ ≤ ‖L.symm.toContinuousLinearMap‖ := by
  refine (norm_le_pi_norm _ j).trans ?_
  refine (L.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  rw [Pi.norm_single, norm_one, mul_one]

theorem sum_coeff_le (j : Fin n) {x : Fin n → ℂ} {K : ℝ} (hx : ∀ i, ‖x i‖ ≤ K) (hK : 0 ≤ K) :
    ‖∑ i, ((L.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ) * x i‖ ≤
      inverseBound L * K := by
  calc ‖∑ i, ((L.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ) * x i‖
      ≤ ∑ i, ‖((L.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ) * x i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖L.symm.toContinuousLinearMap‖ * K := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (inverse_coeff_le L i j) (hx i) (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖L.symm.toContinuousLinearMap‖ * K := by simp; ring
    _ ≤ inverseBound L * K := by
        unfold inverseBound
        nlinarith

theorem affine_reference_value_le (t : Space n) (j : Fin n) {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ i, ‖((t i : ℝ) : ℂ)‖ ≤ K) :
    ‖((affineOrdinaryMap c b L.symm t j : ℝ) : ℂ)‖ ≤ ‖c - L.symm b‖ + inverseBound L * K := by
  have h : ((affineOrdinaryMap c b L.symm t j : ℝ) : ℂ) =
      (((c - L.symm b) j : ℝ) : ℂ) +
        ∑ i, ((L.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ) * (t i : ℂ) := by
    simp only [affineOrdinaryMap, Pi.add_apply]
    rw [show L.symm t j = L.symm.toContinuousLinearMap t j from rfl, clm_apply_eq_sum]
    push_cast
    rfl
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (sum_coeff_le L j ht hK))
  rw [Complex.norm_real]
  exact norm_le_pi_norm (c - L.symm b) j

theorem commonBound_le_affine {K : ℝ} (hK : 0 < K) :
    K ≤ ‖c - L.symm b‖ + inverseBound L * K := by
  have h1 : (1 : ℝ) ≤ inverseBound L := by unfold inverseBound; have := norm_nonneg L.symm.toContinuousLinearMap; nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  have := norm_nonneg (c - L.symm b)
  nlinarith

open Hilbert16.InversePackets.DatumEstimates
open scoped ContDiff

private theorem positive_realJet_affine_sum (p : ℕ) (positive : 0 < p)
    (x : ℝ) (offset : ℂ) (coeff : Fin n → ℂ) (f : Fin n → ℝ → ℂ)
    (smooth : ∀ i, ContDiffAt ℝ p (f i) x) :
    realJet p (fun y => offset + ∑ i, coeff i * f i y) x =
      ∑ i, coeff i * realJet p (f i) x := by
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  rw [iteratedDeriv_const_add positive, iteratedDeriv_fun_sum (by
    intro i _; exact contDiffAt_const.mul (smooth i))]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedDeriv_const_mul (coeff i) (smooth i)

/-- The pullback retains differentiated Taylor comparisons with a constant
depending only on the fixed affine change of independent ordinary inputs. -/
private theorem affineDerivativeTaylor {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    OrdinaryDerivativeTaylor (fun i => (pullPacketTest b c L (A.test i)).ordinary)
      (fun i sign j => (((pullPacketTest b c L (A.test i)).geometry).room sign j).domain)
      R.taylorOrder := by
  obtain ⟨K, hK, bound⟩ := A.ordinary_derivative_taylor
  have K' : 0 ≤ inverseBound L * K := mul_nonneg (inverseBound_pos L).le hK
  refine ⟨inverseBound L * K, K', ?_⟩
  intro i sign band j u v inside
  let T := A.test i
  let O := T.ordinary
  let z := fun y : ℝ => (u : ℂ) + Complex.I * y
  let d : Space n := c - L.symm b
  let coeff : Fin n → ℂ := fun l => (L.symm.toContinuousLinearMap (Pi.single l 1) j : ℝ)
  have here : z v ∈ (T.geometry.room sign band).domain := inside
  have ordinary : z v ∈ O.domain := (T.room_ordinary_range here).1
  have after : T.workingAnchor - R.backstep < u := by
    simpa [z] using T.cut_lt_re_of_mem_room here
  have real : (u : ℂ) ∈ O.domain := A.ordinary_forward_strip i _
    (by change T.geometry.commonStart < u; rwa [T.geometry_backstep])
    (by simpa only [Complex.ofReal_re] using after.le) (by simpa using O.halfWidth_positive)
  have value (y : ℝ) : (affineOrdinaryTest b c L O).value (z y) j =
      (d j : ℂ) + ∑ l, coeff l * O.value (z y) l := by
    change complexAffineOrdinary c b L.symm (O.value (z y)) j = _
    simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply, coeff, d]
  refine ⟨?_, ?_⟩
  · intro p positive order
    have pos : 0 < p := positive
    change ‖realJet p (fun x => ((((d + L.symm.toContinuousLinearMap (O.real_reference x)) j : ℝ) : ℂ))) u‖ ≤ _
    rw [realJet_affine_image (testRealDomain_open O) real (testReference_smooth O)
      d L.symm.toContinuousLinearMap j pos]
    exact sum_coeff_le L j (fun l => (bound i sign band l u v here).1 p positive order) hK
  · intro q p hq positive hp
    have pos : 0 < p := positive
    let polynomial := fun l : Fin n => realTaylor q (fun x => (O.real_reference x l : ℂ)) u
    have smooth (l : Fin n) : ContDiffAt ℝ p (fun y => O.value (z y) l) v := by
      have hol : AnalyticAt ℂ (fun w => O.value w l) (z v) :=
        ((ContinuousLinearMap.proj l : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
          (O.holomorphic _ ordinary)
      have line : ContDiffAt ℝ p z v := by
        change ContDiffAt ℝ p (fun y : ℝ => (u : ℂ) + Complex.I * Complex.ofRealCLM y) v
        exact (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
      exact (hol.restrictScalars (𝕜 := ℝ)).contDiffAt.comp v line
    have polySmooth (l : Fin n) : ContDiffAt ℝ p (polynomial l) v := by
      change ContDiffAt ℝ p (fun y : ℝ => ∑ a ∈ Finset.range (q + 1),
        (Complex.I * Complex.ofRealCLM y) ^ a / (a.factorial : ℂ) *
          realJet a (fun x => (O.real_reference x l : ℂ)) u) v
      have line : ContDiff ℝ p (fun y : ℝ => Complex.I * Complex.ofRealCLM y) :=
        contDiff_const.mul Complex.ofRealCLM.contDiff
      exact (ContDiff.sum fun a _ => ((line.pow a).div_const _).mul contDiff_const).contDiffAt
    have taylor (y : ℝ) :
        realTaylor q (fun x => ((affineOrdinaryTest b c L O).real_reference x j : ℂ)) u y =
          (d j : ℂ) + ∑ l, coeff l * polynomial l y := by
      rw [affineOrdinaryTest_realTaylor L O q u y real j]
      simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply, coeff, d, polynomial]
    change ‖realJet p (fun y => (affineOrdinaryTest b c L O).value (z y) j) v -
      realJet p (realTaylor q (fun x => ((affineOrdinaryTest b c L O).real_reference x j : ℂ)) u) v‖ ≤ _
    rw [funext value, funext taylor, positive_realJet_affine_sum p pos v _ coeff _ smooth,
      positive_realJet_affine_sum p pos v _ coeff polynomial polySmooth, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact (sum_coeff_le L j (fun l => (bound i sign band l u v here).2 q p hq positive hp)
      (mul_nonneg hK (pow_nonneg (abs_nonneg v) _))).trans_eq (by ring)

/-- Carry an old controlled family to the new germ point. -/
def pullControlled {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    ControlledPacketTests F c (pullRequest b c L R) ι where
  test i := pullPacketTest b c L (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := ‖c - L.symm b‖ + inverseBound L * A.commonBound
  commonBound_positive := by
    have := inverseBound_pos L
    have := A.commonBound_positive
    positivity
  smallJets := fun W => scaleModulus (A.smallJets W) (inverseBound L) (inverseBound_pos L).le
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := A.comparisons_diverge
  ordinary_jet_bound := by
    intro i j a ha u hu hc
    have hK := A.commonBound_positive.le
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · change ‖((affineOrdinaryMap c b L.symm ((A.test i).ordinary.real_reference u) j : ℝ) : ℂ)‖ ≤ _
      exact affine_reference_value_le b c L _ j hK
        (fun i' => A.ordinary_jet_bound i i' 0 (Nat.zero_le _) u hu hc)
    · change ‖realJet a (fun v => ((((c - L.symm b) + L.symm.toContinuousLinearMap
          ((A.test i).ordinary.real_reference v)) j : ℝ) : ℂ)) u‖ ≤ _
      rw [realJet_affine_image (testRealDomain_open (A.test i).ordinary) hu
        (testReference_smooth (A.test i).ordinary) (c - L.symm b) L.symm.toContinuousLinearMap j hpos]
      refine (sum_coeff_le L j (fun i' => A.ordinary_jet_bound i i' a ha u hu hc) hK).trans ?_
      have := norm_nonneg (c - L.symm b)
      linarith
  positive_jet_small := by
    intro W i j a hpos ha u hu hc hW
    change ‖realJet a (fun v => ((((c - L.symm b) + L.symm.toContinuousLinearMap
        ((A.test i).ordinary.real_reference v)) j : ℝ) : ℂ)) u‖ ≤ _
    rw [realJet_affine_image (testRealDomain_open (A.test i).ordinary) hu
      (testReference_smooth (A.test i).ordinary) (c - L.symm b) L.symm.toContinuousLinearMap j hpos]
    exact sum_coeff_le L j (fun i' => A.positive_jet_small W i i' a hpos ha u hu hc hW)
      ((A.smallJets W).nonnegative u)
  backgroundControl := A.backgroundControl
  background_domain := A.background_domain
  background_value := A.background_value
  background_reference := A.background_reference
  background_bound i sign j l := (A.background_bound i sign j l).trans
    (commonBound_le_affine b c L A.commonBound_positive)
  geometry_bound := by
    intro i
    exact (A.geometry_bound i).trans (commonBound_le_affine b c L A.commonBound_positive)
  geometry_error := A.geometry_error
  geometry_error_bound := A.geometry_error_bound
  ordinary_room_growth :=
    let ⟨C, hC, hd⟩ := affineOrdinaryTest_deriv_le b c L
    OrdinaryRoomGrowth.of_deriv_le A.ordinary_room_growth
      (fun i => pullPacketTest b c L (A.test i)) A.threshold id A.bufferBound
      A.buffer_bound C 0 hC le_rfl (fun _ _ _ _ hz _ => hz) (fun _ _ _ _ _ h => h)
      (fun i sign j z hz _ _ => le_add_of_le_of_nonneg
        (hd (A.test i).ordinary z ((A.test i).room_ordinary_range hz).1) le_rfl)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  ordinary_room_drift :=
    let ⟨C, hC, hd⟩ := affineOrdinaryTest_drift_le b c L
    OrdinaryRoomDrift.of_le A.ordinary_room_drift (fun i => pullPacketTest b c L (A.test i)) id C
      hC (fun _ _ _ _ hz _ => hz)
      (fun i _ _ z _ _ => hd (A.test i).ordinary z z.re) (fun _ => le_rfl)
  ordinary_derivative_taylor := affineDerivativeTaylor b c L A
  individual_return := by
    intro W hW hc i
    have hcont : Continuous (affineOrdinaryMap c b L.symm) := affineOrdinaryMap_continuous c b L.symm
    have hb : b ∈ affineOrdinaryMap c b L.symm ⁻¹' W := by
      change affineOrdinaryMap c b L.symm b ∈ W
      rw [affineOrdinaryMap_base]
      exact hc
    obtain ⟨start, hstart⟩ := A.individual_return _ (hW.preimage hcont) hb i
    exact ⟨start, fun u hu => hstart u hu⟩

#print axioms pullControlled

end Hilbert16.OrdinaryPacketPackages
