import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsSingleton
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FiniteCapControl
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Proof sketch. `test := fun _ => t`, `threshold := T` and the four comparison fields and
`comparisons_diverge := fun _ e he => hdiv e he`; `commonBound := 1 + |M| + ∑ sign, ∑ j, ∑ l,
(c sign j l).constant + t.geometry.constant` (each summand nonnegative: `(c _ _ _).constant_positive`,
`t.geometry.constant_positive`; single terms `≤` the sum by `Finset.single_le_sum`); `smallJets := μ`;
`ordinary_jet_bound` from `hM` and `le_abs_self`; `positive_jet_small := hμ`;
`backgroundControl := fun _ => c` with `hcdom`, `hcval`, `hcref`; `geometry_error := t.geometry.error`
(`le_rfl`); `individual_return`: for `u > t.ordinary.start`, `(u : ℂ) ∈ t.ordinary.domain`
(`forward_domain`, `|0| < halfWidth`) and `t.ordinary.value u = fun j => (real_reference u j : ℂ)`
(`real_agreement`); compose `t.ordinary.return_to_germ` with the continuous map
`fun x : ComplexSpace n => fun j => (x j).re` (value at the germ is `b`), so `real_reference u → b`; take
`start` from `eventually_atTop` of `W ∈ 𝓝 b` and `eventually_gt_atTop t.ordinary.start`. -/
/-- A test retaining the global free rules, with a threshold of diverging standard
comparisons, bounded ordinary jets and controlled backgrounds of its request, the raw growth
of its ordinary derivative on its rooms past the threshold, and the vertical drift of its ordinary
value on its rooms, is a one-member controlled family. -/
theorem exists_singleTestFamily {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} (t : PacketTest F n b W)
    (hfree : FollowsFreeRules t.path) (T : RateThreshold m)
    (hlog : ∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .logarithm j)
    (hspeed : ∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .speed j)
    (hgap : ∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)))
    (hsgap : ∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j)))
    (hdiv : ∀ e ∈ T.comparisons, Tendsto (e.1.eval t.path) atTop atTop)
    (M : ℝ) (hM : ∀ j (a : ℕ), a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ t.ordinary.domain →
      ‖realJet a (fun v => (t.ordinary.real_reference v j : ℂ)) u‖ ≤ M)
    (μ : VanishingModulus) (hμ : ∀ j (a : ℕ), 0 < a → a ≤ W.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ t.ordinary.domain →
      ‖realJet a (fun v => (t.ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u)
    (c : Bool → Fin m → Fin m → ControlledBackground W.taylorOrder)
    (hcdom : ∀ sign j l, (t.geometry.room sign j).domain ⊆ (c sign j l).domain)
    (hcval : ∀ sign j l, Set.EqOn (c sign j l).value
      (fun z => (t.geometry.determination sign j).background z l) (t.geometry.room sign j).domain)
    (hcref : ∀ sign j l u, (c sign j l).reference u = (t.path.referenceBackground u l : ℂ))
    (hstrip : ∀ z : ℂ, t.geometry.commonStart < z.re → |z.im| < t.ordinary.halfWidth →
      z ∈ t.ordinary.domain)
    (hwidth : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → |z.im| < t.ordinary.halfWidth)
    (hgrowth : OrdinaryRoomGrowth (fun _ : Unit => t) T)
    (hdrift : OrdinaryRoomDrift (fun _ : Unit => t))
    (ordinaryTaylor : OrdinaryDerivativeTaylor (fun _ : Unit => t.ordinary)
      (fun _ sign j => (t.geometry.room sign j).domain) W.taylorOrder) :
    ∃ Tf : ControlledPacketTests F b W Unit, Tf.test = fun _ => t := by
  let totalConstants : ℝ :=
    ∑ sign ∈ Finset.univ, ∑ j ∈ Finset.univ, ∑ l ∈ Finset.univ,
      (c sign j l).constant
  let common : ℝ := 1 + |M| + totalConstants + t.geometry.constant
  have hinner : ∀ sign j, 0 ≤ ∑ l ∈ Finset.univ, (c sign j l).constant := by
    intro sign j
    exact Finset.sum_nonneg fun l _ => (c sign j l).constant_positive.le
  have hmiddle : ∀ sign, 0 ≤ ∑ j ∈ Finset.univ, ∑ l ∈ Finset.univ,
      (c sign j l).constant := by
    intro sign
    exact Finset.sum_nonneg fun j _ => hinner sign j
  have htotal : 0 ≤ totalConstants := by
    dsimp [totalConstants]
    exact Finset.sum_nonneg fun sign _ => hmiddle sign
  have habs : |M| ≤ common := by
    dsimp [common]
    linarith [htotal, t.geometry.constant_positive.le]
  have hcommon : 0 < common := by
    dsimp [common]
    linarith [abs_nonneg M, htotal, t.geometry.constant_positive]
  have hconstant : ∀ sign j l,
      (c sign j l).constant ≤ totalConstants := by
    intro sign j l
    dsimp [totalConstants]
    calc
      (c sign j l).constant ≤ ∑ l' ∈ Finset.univ, (c sign j l').constant :=
        Finset.single_le_sum (f := fun l' => (c sign j l').constant)
          (fun l' _ => (c sign j l').constant_positive.le) (Finset.mem_univ l)
      _ ≤ ∑ j' ∈ Finset.univ, ∑ l' ∈ Finset.univ, (c sign j' l').constant :=
        Finset.single_le_sum
          (f := fun j' => ∑ l' ∈ Finset.univ, (c sign j' l').constant)
          (fun j' _ => hinner sign j') (Finset.mem_univ j)
      _ ≤ ∑ sign' ∈ Finset.univ, ∑ j' ∈ Finset.univ,
          ∑ l' ∈ Finset.univ, (c sign' j' l').constant :=
        Finset.single_le_sum
          (f := fun sign' => ∑ j' ∈ Finset.univ,
            ∑ l' ∈ Finset.univ, (c sign' j' l').constant)
          (fun sign' _ => hmiddle sign') (Finset.mem_univ sign)
  refine ⟨{
    test := fun _ => t
    ordinary_forward_strip := fun _ z hz _ => hstrip z hz
    ordinary_room_width := fun _ => hwidth
    anchorFloor := -t.path.anchor
    anchor_floor := fun _ => le_of_eq (neg_neg _)
    startFloor := (Classical.choice (angularControls_singleton t)).startFloor
    start_floor := (Classical.choice (angularControls_singleton t)).start_floor
    polylogBound := (Classical.choice (angularControls_singleton t)).polylogBound
    polylog_bound := (Classical.choice (angularControls_singleton t)).polylog_bound
    bufferBound := (Classical.choice (angularControls_singleton t)).bufferBound
    buffer_bound := (Classical.choice (angularControls_singleton t)).buffer_bound
    free_rules := fun _ => hfree
    cap_control := FamilyCapControl.of_finite _ (fun _ => hfree)
    commonBound := common
    commonBound_positive := hcommon
    smallJets := fun _ => μ
    threshold := T
    logarithm_comparisons := hlog
    speed_comparisons := hspeed
    gap_comparisons := hgap
    speed_gap_comparisons := hsgap
    comparisons_diverge := fun _ e he => hdiv e he
    ordinary_jet_bound := by
      intro _ j a ha u hu _
      calc
        ‖realJet a (fun v => ((t.ordinary.real_reference v j : ℂ))) u‖ ≤ M :=
          hM j a ha u hu
        _ ≤ |M| := le_abs_self M
        _ ≤ common := habs
    positive_jet_small := fun _ _ j a ha horder u hu _ _ => hμ j a ha horder u hu
    backgroundControl := fun _ sign j l => c sign j l
    background_domain := fun _ sign j l _ hz => hcdom sign j l hz.1
    background_value := fun _ sign j l => hcval sign j l
    background_reference := fun _ sign j l u => hcref sign j l u
    background_bound := by
      intro _ sign j l
      calc
        (c sign j l).constant ≤ totalConstants := hconstant sign j l
        _ ≤ common := by
          dsimp [common]
          linarith [htotal, abs_nonneg M, t.geometry.constant_positive.le]
    geometry_bound := fun _ => by
      dsimp [common]
      linarith [htotal, abs_nonneg M]
    geometry_error := t.geometry.error
    geometry_error_bound := fun _ _ _ => le_rfl
    individual_return := by
      intro W hW hb _
      let realPart := fun x : ComplexSpace n => fun j => (x j).re
      have hcontinuous : Continuous realPart := continuous_pi fun j =>
        Complex.continuous_re.comp (continuous_apply j)
      have hreturn : Tendsto (fun u : ℝ => realPart (t.ordinary.value u)) atTop (𝓝 b) := by
        simpa [realPart, Function.comp_def] using
          hcontinuous.continuousAt.tendsto.comp t.ordinary.return_to_germ
      obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
        (hreturn.eventually (hW.mem_nhds hb))
      refine ⟨max (t.ordinary.start + 1) s, ?_⟩
      intro u hu
      have hsu : s ≤ u := (le_max_right _ _).trans hu
      have hstart : t.ordinary.start < u := by
        have hle : t.ordinary.start + 1 ≤ u := (le_max_left _ _).trans hu
        linarith
      have hdomain : (u : ℂ) ∈ t.ordinary.domain :=
        t.ordinary.forward_domain (u : ℂ) (by simpa using hstart)
          (by simpa using t.ordinary.halfWidth_positive)
      have hagreement := t.ordinary.real_agreement u hdomain
      have hreal : realPart (t.ordinary.value u) = t.ordinary.real_reference u := by
        funext j
        rw [hagreement]
        simp [realPart]
      rw [← hreal]
      exact hs u hsu
    ordinary_room_growth := hgrowth
    ordinary_room_drift := hdrift
    ordinary_derivative_taylor := ordinaryTaylor
  }, rfl⟩

#print axioms exists_singleTestFamily

end Hilbert16.OneRateLayers.PathSupply
