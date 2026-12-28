import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossPoints
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourcePoints
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.Retest.PrefixSupport
/-! # The output's source losses at one level

At one numerical level the output's sources lose at most the level times their cost plus one
constant, at every point ready at a threshold of the frame's and the members' losses: the frame's
backgrounds, background raws and normalizations are bounded by the frame's losses at the source it
comes from, the scales and the cutoff rule by that source's own losses, and the output's raws, at
the cutoff and at the later bands of a join, by the members' letters at a smaller level, through
the operation's derivatives along the zero-prefix tuple in the window.
Source: `03-separation.tex:174–205`, `04-calculus.tex:407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

theorem mem_requestedPairs_of_lossDemand {R S : PacketRequest m n k b} {T : PacketTest F n b R}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (hd : T.MainLossDemandAt S sign α z) :
    (sign, α) ∈ requestedPairs S := by
  rcases hd with hd | ⟨-, hl⟩
  · exact mem_requestedPairs_of_mainDemand hd
  · classical
    unfold requestedPairs
    exact Finset.mem_union_left _ hl

section Losses

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em) (cB : ℝ)
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

set_option maxHeartbeats 800000 in
include hsrc W hwords hlift hterm in
/-- **The output's source losses at one level.** For bounds of the output whose sources come from
the members' and the frame's sources and whose threshold readies the window: if the frame's and
the members' own losses and the frame's cross losses hold at the level `ε` and constant `K`, the
members' cross losses at a level `ε₁` with `K₀ ε₁ ≤ ε` and constant `K₁`, and the constant `K'`
dominates `K` and the loss constants of the requested raws, the output's sources lose at most
`ε` times their cost plus `K'`. -/
theorem output_lossBounds (U : UniformPacketBounds (fam.weaken h htay) Out)
    (hU : ∀ s : PacketSourceIndex U, OutputSourceOf H rm h htay fam E Em window ready covers J
      J.context cB (outputReserve J) s.member s.sign s.band s.atom s.term)
    (hUW : ∀ i u, U.threshold.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
    {Hc : RateThreshold m} {ε K ε₁ K₁ K' : ℝ} (hε₁ : 0 ≤ ε₁) (hK₁ : 0 ≤ K₁)
    (hownM : ∀ e, NumericalSourceLossBounds fam (fun i => Em i e)
      (J.member e).toUniformPacketBounds (J.member e).fixedSourceLossData ε K Hc)
    (hownC : NumericalSourceLossBounds fam E J.context.toUniformPacketBounds
      J.context.fixedSourceLossData ε K Hc)
    (hCM : ∀ e (t : PacketSourceIndex (J.member e).toUniformPacketBounds),
      NumericalCrossLossAt J.context.toUniformPacketBounds J.context.fixedSourceLossData t Hc ε K
        J.joinWeight)
    (hMM : ∀ e e' (t : PacketSourceIndex (J.member e).toUniformPacketBounds),
      NumericalCrossLossAt (J.member e').toUniformPacketBounds (J.member e').fixedSourceLossData t
        Hc ε₁ K₁ J.joinWeight)
    (hMC : ∀ e' (t : PacketSourceIndex J.context.toUniformPacketBounds),
      NumericalCrossLossAt (J.member e').toUniformPacketBounds (J.member e').fixedSourceLossData t
        Hc ε₁ K₁ J.joinWeight)
    (habs : (wordBound A R : ℝ) * ε₁ ≤ ε)
    {Kco : Bool × PacketLabel m → ℝ} (hKco0 : ∀ x, 0 ≤ Kco x)
    (hKco : ∀ x : Bool × PacketLabel m, RawCoeffBound H W.center W.radius W.jetBound x.1 x.2.1
      x.2.2 (R.derivatives.sup List.length) (Kco x))
    (hKK : K ≤ K')
    (hraw : ∀ x ∈ requestedPairs R,
      rawLossConstant A (R.derivatives.sup List.length) (Kco x) K₁ x.1 x.2.1 x.2.2 ≤ K') :
    NumericalSourceLossBounds (fam.weaken h htay) Out U
      (outputLossData H rm h hB htay fam E Em window ready covers J cB U hU) ε K' Hc := by
  have P := fun (s : PacketSourceIndex U) (z : ℂ) (hz : z ∈ s.active)
      (hr : Hc.Ready (fam.test s.member).path z.re) =>
    outputSource_point H rm h htay fam E Em window ready covers J cB (outputReserve J) hownM
      hownC hCM hMM hMC (hU s) hz.1 hz.2 hr
  have hcost0 : ∀ (s : PacketSourceIndex U) (z : ℂ), z ∈ s.active → 0 ≤ s.term.cost z :=
    fun s z hz => (s.term.cost_positive z (s.mem_room_of_mem_active hz)
      (s.ready_of_mem_active hz) (s.value_ne_zero_of_mem_active hz)).le
  have hwin : ∀ (s : PacketSourceIndex U) (z : ℂ), z ∈ s.active →
      (fam.test s.member).InWindow Hw z.re := fun s z hz =>
    inWindow_weaken (T := fam.test s.member) h (hUW s.member) hz.1.1.2
  have hlen : ∀ word ∈ R.derivatives, word.length ≤ R.derivatives.sup List.length :=
    fun word hw => Finset.le_sup (f := List.length) hw
  have habs' : ∀ x ∈ requestedPairs R,
      (maxWordLength A x.1 x.2.1 x.2.2 : ℝ) * ε₁ ≤ ε := fun x hx =>
    (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (maxWordLength_le_wordBound A hx))
      hε₁).trans habs
  refine
    { cost_large := fun s z hz hr => (P s z hz hr).1
      cutoff_raw_loss := ?_
      cutoff_background_raw_loss := ?_
      cutoff_background_loss := ?_
      cutoff_rule_loss := ?_
      cutoff_normalization_loss := ?_
      cutoff_scale_loss := ?_
      join_normalization_loss := ?_
      later_join_normalization_loss := ?_
      join_factor_loss := ?_ }
  · intro s hj sign' α word hw z hz hr hd hloss
    obtain ⟨d, β⟩ := α
    have hx := mem_requestedPairs_of_lossDemand hd
    have hzP := lossDomain_domain hloss
    have hread := readAt_of_lossDemand h (T := fam.test s.member) (Em s.member) hd
      (fun e => hzP.2 e 0 (zero_mem_sourcePrefixes A sign' d β))
      ⟨_, _, (fam.test s.member).weaken_domain_subset h
        (((fam.weaken h htay).test s.member).ownerRegion_subset_domain _ _ _ hz.1.1.1)⟩
    have hb := letters_of_cutoff_factors H rm h hB htay hsrc fam E Em window ready covers J hwords
      ((P s z hz hr).2.1 hj).2.1 hd hloss
    have hl := output_raw_loss_point H rm h htay fam E Em window ready covers W hlift hterm
      s.member sign' d β (hKco0 (sign', ⟨d, β⟩)) (hKco (sign', ⟨d, β⟩)) hzP (hwin s z hz) hread
      hε₁ (hcost0 s z hz) hK₁ (habs' (sign', ⟨d, β⟩) hx) hb word (hlen word hw)
    exact hl.trans (add_le_add le_rfl (hraw (sign', ⟨d, β⟩) hx))
  · intro s hj sign' j' α l hreq word hw z hz hr hd hdom
    exact (((P s z hz hr).2.1 hj).1.2.1 sign' j' α l (requestedBackgroundLabel_refines h hreq)
      word (h.2.2.1 hw) (backgroundDemandAt_weaken h (T := fam.test s.member) hd) hdom).trans
      (add_le_add le_rfl hKK)
  · intro s hj l word hw z hz hr
    exact (((P s z hz hr).2.1 hj).1.2.2.1 l word (h.2.2.1 hw)).trans (add_le_add le_rfl hKK)
  · intro s c rr hrr hd hl cos hc hmech word hw z hz hr
    exact ((P s z hz hr).2.2.2 c rr hrr hd hl cos hc hmech word hw).trans (add_le_add le_rfl hKK)
  · intro s hj r hr' hband word hw z hz hr
    exact (((P s z hz hr).2.1 hj).1.2.2.2 r (h.2.2.2.2.2.2.2.1 hr') hband word
      (h.2.2.1 hw)).trans (add_le_add le_rfl hKK)
  · intro s hj sign' j' l hjl z hz hr hroom
    rw [scale_weaken h hB htay]
    exact (((P s z hz hr).2.1 hj).2.2 sign' j' l hjl
      ((fam.test s.member).weaken_domain_subset h hroom)).trans (add_le_add le_rfl hKK)
  · intro s node hj r hr' hband word hw z hz hr hcol
    rw [family_geometry_weaken h hB htay] at hcol
    rw [scale_weaken h hB htay]
    exact (((P s z hz hr).2.2.1 node hj).1.1 r (h.2.2.2.2.2.2.2.1 hr') hband word (h.2.2.1 hw)
      hcol).trans (add_le_add le_rfl hKK)
  · intro s node hj r hr' hlt word hw z hz hr hroom
    exact (((P s z hz hr).2.2.1 node hj).1.2.1 r (h.2.2.2.2.2.2.2.1 hr') hlt word (h.2.2.1 hw)
      ((fam.test s.member).weaken_domain_subset h hroom)).trans (add_le_add le_rfl hKK)
  · intro s node hj z hz hr
    have hjp := (P s z hz hr).2.2.1 node hj
    have hU0 : 0 ≤ ((fam.weaken h htay).test s.member).path.joinCost node z.re :=
      joinCost_nonneg_of_collar (source_mem_collar s.term hj hz.2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign' l β hnl hd word hw hroom hdom
      have hx := mem_requestedPairs_of_mainDemand hd
      have hread := readAt_of_lossDemand h (T := fam.test s.member) (Em s.member) (Or.inl hd)
        (fun e => hdom.2 e 0 (zero_mem_sourcePrefixes A sign' l.castSucc β))
        ⟨_, _, (fam.test s.member).weaken_domain_subset h
          (((fam.weaken h htay).test s.member).ownerRegion_subset_domain _ _ _ hz.1.1.1)⟩
      have hb := letters_of_join_factors H rm h htay hsrc fam E Em window ready covers hwords
        (fun e' => (hjp.2 e').2.2) hnl hd hroom hdom
      have hl := output_raw_loss_point H rm h htay fam E Em window ready covers W hlift hterm
        s.member sign' l.castSucc β (hKco0 (sign', ⟨l.castSucc, β⟩))
        (hKco (sign', ⟨l.castSucc, β⟩)) hdom (hwin s z hz) hread hε₁ hU0 hK₁
        (habs' (sign', ⟨l.castSucc, β⟩) hx) hb word (hlen word hw)
      exact hl.trans (add_le_add le_rfl (hraw (sign', ⟨l.castSucc, β⟩) hx))
    · intro sign' l β l' hnl hreq word hw hroom hd hdom
      exact (hjp.1.2.2.2.1 sign' l β l' hnl (requestedBackgroundLabel_refines h hreq) word
        (h.2.2.1 hw) ((fam.test s.member).weaken_domain_subset h hroom)
        (backgroundDemandAt_weaken h (T := fam.test s.member) hd) hdom).trans
        (add_le_add le_rfl hKK)
    · intro sign' l l' hnl word hw hroom
      exact (hjp.1.2.2.2.2.1 sign' l l' hnl word (h.2.2.1 hw)
        ((fam.test s.member).weaken_domain_subset h hroom)).trans (add_le_add le_rfl hKK)
    · intro sign' l l' hnl hll hroom
      rw [scale_weaken h hB htay]
      exact (hjp.1.2.2.2.2.2 sign' l l' hnl hll
        ((fam.test s.member).weaken_domain_subset h hroom)).trans (add_le_add le_rfl hKK)

end Losses

#print axioms mem_requestedPairs_of_lossDemand
#print axioms output_lossBounds

end Hilbert16.CleanRoom.PositiveAnalytic
