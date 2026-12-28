import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomTaylor
/-! # Request weakening on all original angular rooms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O : PacketRequest m n k b} {ι : Type}

/-- The actual reference and rate inequalities bound the heights on every
original room. A family cap therefore bounds all those heights before any
member or sample is chosen. Source: 02-flags.tex:581–634;
04-calculus.tex:46–57. -/
theorem controlledFamily_height_square (A : ControlledPacketTests F b O ι)
    (cap : ℝ) (hcap : A.commonBound ≤ cap) (i : ι) (sign : Bool) (j : Fin m)
    (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain) : |z.im| ≤ cap ^ 2 := by
  let G := (A.test i).geometry
  let P := (A.test i).path
  have hc : 0 < G.constant := G.constant_positive
  have hr : 0 < P.rate j z.re := G.rates_positive sign j z.re hz.1
  have hlo := (G.real_rate_bounds sign j j z.re hz.1).1
  have href := G.reference_positive sign j j z.re hz.1
  have hlarge : 1 < P.rate j z.re * G.constant :=
    href.trans_le ((div_le_iff₀ hc).mp hlo)
  have hproduct := mul_le_mul_of_nonneg_left hlarge.le hc.le
  have hratio : G.constant / P.rate j z.re ≤ G.constant ^ 2 :=
    (div_le_iff₀ hr).mpr (by nlinarith)
  have hccap : G.constant ≤ cap := (A.geometry_bound i).trans hcap
  have hsquare : G.constant ^ 2 ≤ cap ^ 2 := by
    nlinarith [mul_self_le_mul_self hc.le hccap]
  exact (G.angular_width sign j z hz).trans (hratio.trans hsquare)

/-- Forget any finite request demands, including Taylor orders, on the
whole original test family. One cap, selected before its samples, pays all
lower-order background controls. Free paths, ordinary functions, anchors,
geometry, thresholds and the vanishing moduli remain the original ones.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,141–158,751–786. -/
def fullRoomWeakenFamily (A : ControlledPacketTests F b O ι) (h : R.Refines O)
    (cap : ℝ) (hcap : A.commonBound ≤ cap) : ControlledPacketTests F b R ι := by
  have hjet : R.jetOrder ≤ O.jetOrder := by
    rcases h with ⟨_, _, _, _, _, _, _, _, hjet, _, _, _, _, _⟩
    exact hjet
  have htaylor : R.taylorOrder ≤ O.taylorOrder := by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, htaylor, _, _, _, _⟩
    exact htaylor
  let factor := fullRoomTaylorFactor O.taylorOrder (cap ^ 2 + 1)
  have hfactor : 1 ≤ factor := fullRoomTaylorFactor_one_le _ _
  have hcapPos : 0 < cap := A.commonBound_positive.trans_le hcap
  have hbound : A.commonBound ≤ factor * cap :=
    hcap.trans (le_mul_of_one_le_left hcapPos.le hfactor)
  have hcut : ∀ i, (A.test i).workingAnchor - O.backstep ≤ (A.test i).workingAnchor - R.backstep :=
    fun _ => sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _
  have hsub : ∀ i sign j, (((A.test i).weaken h).geometry.room sign j).domain ⊆
      ((A.test i).geometry.room sign j).domain := fun i _ _ _ hz => (A.test i).weaken_domain_subset h hz
  exact {
    test := fun i => (A.test i).weaken h
    ordinary_forward_strip := fun i z hz hf hw =>
      A.ordinary_forward_strip i z (by
        rw [(A.test i).geometry_backstep]
        exact lt_of_le_of_lt (hcut i) hz) ((hcut i).trans hf) hw
    ordinary_room_width := fun i sign j z hz => A.ordinary_room_width i sign j z (hsub i sign j hz)
    startFloor := A.startFloor
    start_floor := fun i sign j hj => by
      have hfloor := A.start_floor i sign j hj
      rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at hfloor
      exact hfloor.trans (hcut i)
    anchorFloor := A.anchorFloor
    anchor_floor := A.anchor_floor
    polylogBound := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferBound := A.bufferBound
    buffer_bound := A.buffer_bound
    free_rules := A.free_rules
    cap_control := A.cap_control.reindex id (fun _ => rfl)
      (fun _ => sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _)
    commonBound := factor * cap
    commonBound_positive := mul_pos (zero_lt_one.trans_le hfactor) hcapPos
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := A.comparisons_diverge
    ordinary_jet_bound := fun i j a ha u hu hf =>
      (A.ordinary_jet_bound i j a (ha.trans hjet) u hu ((hcut i).trans hf)).trans hbound
    positive_jet_small := fun L i j a ha ha' u hu hf hw =>
      A.positive_jet_small L i j a ha (ha'.trans hjet) u hu ((hcut i).trans hf) hw
    backgroundControl := fun i sign j l =>
      fullRoomBackgroundLower htaylor (A.backgroundControl i sign j l) (cap ^ 2 + 1)
    background_domain := fun i sign j l z hz =>
      ⟨A.background_domain i sign j l ⟨hsub i sign j hz.1, (hcut i).trans hz.2⟩,
        (controlledFamily_height_square A cap hcap i sign j z (hsub i sign j hz.1)).trans_lt
          (lt_add_one _)⟩
    background_value := fun i sign j l => (A.background_value i sign j l).mono (hsub i sign j)
    background_reference := A.background_reference
    background_bound := fun i sign j l =>
      mul_le_mul_of_nonneg_left ((A.background_bound i sign j l).trans hcap)
        (zero_lt_one.trans_le hfactor).le
    geometry_bound := fun i => (A.geometry_bound i).trans hbound
    geometry_error := A.geometry_error
    geometry_error_bound := fun i u hf => A.geometry_error_bound i u ((hcut i).trans hf)
    individual_return := A.individual_return
    ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth
      ⟨K, fun i sign j z hz hf hr => hK i sign j z (hsub i sign j hz) ((hcut i).trans hf) hr⟩
    ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift
      ⟨C, fun i sign j z hz hf hv => hC i sign j z (hsub i sign j hz) ((hcut i).trans hf) hv⟩
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id
      (fun _ => rfl) (fun _ => rfl) hsub htaylor }

/-- The whole original evaluation is retained on the weaker family. Its
representatives, raw domains, band and terminal tags and all independent
jets are unchanged. Source: 03-separation.tex:106–112; 04-calculus.tex:93–122. -/
def fullRoomWeakenEvaluation (A : ControlledPacketTests F b O ι) (h : R.Refines O)
    (cap : ℝ) (hcap : A.commonBound ≤ cap)
    (E : ∀ i, PacketEvaluation C (A.test i)) :
    ∀ i, PacketEvaluation C ((fullRoomWeakenFamily A h cap hcap).test i) :=
  fun i => (E i).weaken h

/-- Every listed atom retains its tag and independent jet function; its domain
lies in the original one (room atoms live on the weakened rooms).
Source: 03-separation.tex:106–112; 04-calculus.tex:93–122. -/
theorem fullRoomWeakenEvaluation_atom (A : ControlledPacketTests F b O ι) (h : R.Refines O)
    (cap : ℝ) (hcap : A.commonBound ≤ cap)
    (E : ∀ i, PacketEvaluation C (A.test i)) (i : ι) (a : PacketAtom C) :
    a.domain (fullRoomWeakenEvaluation A h cap hcap E i) ⊆ a.domain (E i) ∧
      (a.evaluation (fullRoomWeakenEvaluation A h cap hcap E i)).lift = (a.evaluation (E i)).lift ∧
      (a.evaluation (fullRoomWeakenEvaluation A h cap hcap E i)).jet = (a.evaluation (E i)).jet := by
  cases a with
  | raw => exact ⟨subset_rfl, rfl, rfl⟩
  | backgroundRaw => exact ⟨subset_rfl, rfl, rfl⟩
  | background => exact ⟨fun _ hz => (A.test i).weaken_domain_subset h hz, rfl, rfl⟩
  | logarithm => exact ⟨fun _ hz => (A.test i).weaken_domain_subset h hz, rfl, rfl⟩
  | cutoff => exact ⟨subset_rfl, rfl, rfl⟩

end Hilbert16.InversePackets.DatumEstimates
