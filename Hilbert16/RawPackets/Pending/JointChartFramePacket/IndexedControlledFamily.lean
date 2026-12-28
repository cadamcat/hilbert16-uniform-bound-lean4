import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily
/-! # Controlled packet families with an arbitrary index -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

open private ordinary_return_into_open from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily

/- Proof sketch. Copy the controlled-family record packing with commonBound
1 + |Mo| + |Mc| + |Mg|. Every estimate is one of the given member hypotheses.
The ordinary-return lemma applies separately to each index; it requires no
countability or common return time. Retain exactly t and threshold T.
Use the original private ordinary_return_into_open lemma through open private.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
/-- Common controls of member tests produce a controlled family for any index.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
theorem exists_indexedControlledFamily {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} {ι : Type} (t : ι → PacketTest F n b W)
    (hfree : ∀ q, FollowsFreeRules (t q).path) (T : RateThreshold m)
    (caps : FamilyCapControl t)
    (hlog : ∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .logarithm j)
    (hspeed : ∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .speed j)
    (hgap : ∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)))
    (hsgap : ∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j)))
    (hdiv : ∀ q, ∀ e ∈ T.comparisons, Tendsto (e.1.eval (t q).path) atTop atTop)
    (Mo : ℝ) (hM : ∀ q j (a : ℕ), a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (t q).ordinary.domain →
      ‖realJet a (fun v => ((t q).ordinary.real_reference v j : ℂ)) u‖ ≤ Mo)
    (μ : VanishingModulus) (hμ : ∀ q j (a : ℕ), 0 < a → a ≤ W.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (t q).ordinary.domain →
      ‖realJet a (fun v => ((t q).ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u)
    (c : ι → Bool → Fin m → Fin m → ControlledBackground W.taylorOrder) (Mc : ℝ)
    (hMc : ∀ q sign j l, (c q sign j l).constant ≤ Mc)
    (hcdom : ∀ q sign j l, ((t q).geometry.room sign j).domain ⊆ (c q sign j l).domain)
    (hcval : ∀ q sign j l, Set.EqOn (c q sign j l).value
      (fun z => ((t q).geometry.determination sign j).background z l)
        ((t q).geometry.room sign j).domain)
    (hcref : ∀ q sign j l u, (c q sign j l).reference u = ((t q).path.referenceBackground u l : ℂ))
    (hstrip : ∀ q (z : ℂ), (t q).geometry.commonStart < z.re →
      |z.im| < (t q).ordinary.halfWidth → z ∈ (t q).ordinary.domain)
    (hwidth : ∀ q sign j z, z ∈ ((t q).geometry.room sign j).domain →
      |z.im| < (t q).ordinary.halfWidth)
    (Mg : ℝ) (hMg : ∀ q, (t q).geometry.constant ≤ Mg)
    (εg : VanishingModulus) (hεg : ∀ q u, (t q).geometry.error.value u ≤ εg.value u)
    (sf : ℝ) (hsf : ∀ q sign (j : Fin m), 0 < j.val →
      (t q).path.anchor - sf ≤ ((t q).geometry.room sign j).start)
    (af : ℝ) (haf : ∀ q, -af ≤ (t q).path.anchor)
    (pb : ℕ) (hpb : ∀ q, (t q).geometry.polylogPower ≤ pb)
    (bb : ℕ) (hbb : ∀ q, (t q).geometry.bufferPower ≤ bb)
    (hgrowth : OrdinaryRoomGrowth t T)
    (hdrift : OrdinaryRoomDrift t)
    (ordinaryTaylor : OrdinaryDerivativeTaylor (fun i => (t i).ordinary)
      (fun i sign j => ((t i).geometry.room sign j).domain) W.taylorOrder) :
    ∃ Tf : ControlledPacketTests F b W ι, Tf.test = t ∧ Tf.threshold = T := by
  have hcommon : 0 < 1 + |Mo| + |Mc| + |Mg| := by positivity
  have hMo_common : Mo ≤ 1 + |Mo| + |Mc| + |Mg| := by
    linarith [le_abs_self Mo, abs_nonneg Mc, abs_nonneg Mg]
  have hMc_common : Mc ≤ 1 + |Mo| + |Mc| + |Mg| := by
    linarith [le_abs_self Mc, abs_nonneg Mo, abs_nonneg Mg]
  have hMg_common : Mg ≤ 1 + |Mo| + |Mc| + |Mg| := by
    linarith [le_abs_self Mg, abs_nonneg Mo, abs_nonneg Mc]
  refine ⟨{
    test := t
    ordinary_forward_strip := fun q z hz _ => hstrip q z hz
    ordinary_room_width := hwidth
    startFloor := sf
    start_floor := hsf
    anchorFloor := af
    anchor_floor := haf
    polylogBound := pb
    polylog_bound := hpb
    bufferBound := bb
    buffer_bound := hbb
    free_rules := hfree
    cap_control := caps
    commonBound := 1 + |Mo| + |Mc| + |Mg|
    commonBound_positive := hcommon
    smallJets := fun _ => μ
    threshold := T
    logarithm_comparisons := hlog
    speed_comparisons := hspeed
    gap_comparisons := hgap
    speed_gap_comparisons := hsgap
    comparisons_diverge := fun q e he => hdiv q e he
    ordinary_jet_bound := fun q j a ha u hu _ => (hM q j a ha u hu).trans hMo_common
    positive_jet_small := fun _ q j a ha hle u hu _ _ => hμ q j a ha hle u hu
    backgroundControl := c
    background_domain := fun q sign j l _ hz => hcdom q sign j l hz.1
    background_value := hcval
    background_reference := hcref
    background_bound := fun q sign j l => (hMc q sign j l).trans hMc_common
    geometry_bound := fun q => (hMg q).trans hMg_common
    geometry_error := εg
    geometry_error_bound := fun q u _ => hεg q u
    individual_return := fun W' hW' hb q => ordinary_return_into_open (t q).ordinary W' hW' hb
    ordinary_room_growth := hgrowth
    ordinary_room_drift := hdrift
    ordinary_derivative_taylor := ordinaryTaylor
  }, rfl, rfl⟩

#print axioms exists_indexedControlledFamily

end Hilbert16.RawPackets.FramePathSupply
