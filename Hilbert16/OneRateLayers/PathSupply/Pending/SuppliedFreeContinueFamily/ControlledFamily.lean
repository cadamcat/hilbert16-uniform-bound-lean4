import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.ExplicitFamilyCaps
/-! # A controlled ℕ-family of tests from members with common bounds -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- An ordinary test returns, for every open neighbourhood of its germ at infinity, into that
neighbourhood for all sufficiently large real arguments: its real reference eventually lies in
the neighbourhood, because the real parts of the holomorphic values converge to the germ on the
real axis, where the values agree with the real reference. -/
private theorem ordinary_return_into_open {n : ℕ} {b : Space n} {N : ℕ}
    (T : OrdinaryTest n b N) (W : Set (Space n)) (hW : IsOpen W) (hb : b ∈ W) :
    ∃ start : ℝ, ∀ u, start ≤ u → T.real_reference u ∈ W := by
  let realPart := fun x : ComplexSpace n => fun j => (x j).re
  have hcontinuous : Continuous realPart := continuous_pi fun j =>
    Complex.continuous_re.comp (continuous_apply j)
  have hreturn : Tendsto (fun u : ℝ => realPart (T.value u)) atTop (𝓝 b) := by
    simpa [realPart, Function.comp_def] using
      hcontinuous.continuousAt.tendsto.comp T.return_to_germ
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    (hreturn.eventually (hW.mem_nhds hb))
  refine ⟨max (T.start + 1) s, ?_⟩
  intro u hu
  have hsu : s ≤ u := (le_max_right _ _).trans hu
  have hstart : T.start < u := by
    have hle : T.start + 1 ≤ u := (le_max_left _ _).trans hu
    linarith
  have hdomain : (u : ℂ) ∈ T.domain :=
    T.forward_domain (u : ℂ) (by simpa using hstart)
      (by simpa using T.halfWidth_positive)
  have hagreement := T.real_agreement u hdomain
  have hreal : realPart (T.value u) = T.real_reference u := by
    funext j
    rw [hagreement]
    simp [realPart]
  rw [← hreal]
  exact hs u hsu

/-- A sequence of tests retaining the global free rules, with one threshold of diverging standard
comparisons, common bounds for the ordinary jets, the background constants and the geometry
constants, a common vanishing modulus for the small jets and for the geometry errors, and common
angular controls, the raw growth of the ordinary derivatives on the rooms past that threshold, and
the vertical drift of the ordinary values on the rooms, is a controlled ℕ-family with that threshold.

Proof sketch. As `exists_singleTestFamily` (PathSupply/Pending/SingleTestFamily.lean:25–161), with
`test := t`, `threshold := T`, `smallJets := μ`, `geometry_error := εg`, `startFloor := sf`,
`anchorFloor := af`, `polylogBound := pb`, `bufferBound := bb`, `backgroundControl := c` and
`commonBound := 1 + |Mo| + |Mc| + |Mg|` (positive; it dominates `Mo` via `le_abs_self`, the
background constants `≤ Mc` and the geometry constants `≤ Mg`). Every other field is the
corresponding hypothesis at the member. `individual_return` is proved for each member exactly as in
`exists_singleTestFamily` (the real parts of `return_to_germ`, `real_agreement` on the forward
ray).
The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
theorem exists_controlledFamily {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} (t : ℕ → PacketTest F n b W)
    (hfree : ∀ q, FollowsFreeRules (t q).path) (T : RateThreshold m)
    {flag : FlagSequence F} (sat : Saturated flag) {B : ℝ} (X : ExplicitFlagPaths flag B)
    (indices : ℕ → ℕ) (same : ∀ i, (t i).path.freeLog = (X.path (indices i)).freeLog)
    (early : ∀ i, (X.path (indices i)).start < (t i).workingAnchor - W.backstep)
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
    (c : ℕ → Bool → Fin m → Fin m → ControlledBackground W.taylorOrder) (Mc : ℝ)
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
    ∃ Tf : ControlledPacketTests F b W ℕ, Tf.test = t ∧ Tf.threshold = T := by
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
    cap_control := FamilyCapControl.of_explicit sat X t indices same early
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

#print axioms exists_controlledFamily

end Hilbert16.OneRateLayers.PathSupply
