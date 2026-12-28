import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolySources
/-!
# Numerical transport for polynomial source terms

Source activity, mechanisms and fixed costs remain separate from numerical
loss cuts. The source-error transport retains all cutoff and join fields.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Transfer the numerical losses through a dominated source with the same
mechanism. Cutoff cost equality suffices for its cutoff fields; cost largeness
of the new source, including joins, is supplied independently.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
theorem PolyTermLosses.of_dominates_numerical
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    {i : ι} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    {s₀ s₁ : PacketSource (polyEvalOfBase A evalMap p h_src (E_base i)) sign j H}
    {epsilon lossConstant joinWeight joinReserve : ℝ} {cut : RateThreshold m}
    {base : PacketAtom C} {atom : PacketAtom (polyOrdinaryTerminalCore A p)}
    (L₀ : PolyTermLossesOn A evalMap p h_src A_base E_base i Q.refines_refl base s₀
      epsilon lossConstant joinWeight joinReserve cut)
    (hmech : s₁.mechanism = s₀.mechanism)
    (hval : ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
      H.Ready (A_base.test i).path z.re → s₁.value z ≠ 0 →
      (A_base.test i).SourceDemandAt base z ∧ s₀.value z ≠ 0)
    (hcost : s₁.mechanism.joinIndex = none →
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        H.Ready (A_base.test i).path z.re → s₁.value z ≠ 0 → s₁.cost z = s₀.cost z)
    (hlarge : ∀ z ∈ ((A_base.test i).weaken
      (polyOverlay_refines_right A evalMap p h_src)).sourceRegion H sign j atom,
      cut.Ready (A_base.test i).path z.re →
      s₁.value z ≠ 0 → 1 ≤ epsilon * s₁.cost z)
    (hroom : ∀ j', s₁.mechanism.joinIndex = some j' →
      joinWeight * (A_base.test i).geometry.constant * (A_base.test i).geometry.epsilon j' ≤
        joinReserve * (s₁.precision * s₁.costLower)) :
    PolyTermLosses A evalMap p h_src A_base E_base i atom s₁
      epsilon lossConstant joinWeight joinReserve cut := by
  have href := polyOverlay_refines_right A evalMap p h_src
  have active (z : ℂ) (hz : z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom)
      (hv : s₁.value z ≠ 0) :
      z ∈ ((A_base.test i).weaken Q.refines_refl).sourceRegion H sign j base ∧ s₀.value z ≠ 0 := by
    obtain ⟨used, live⟩ :=
      hval z ((A_base.test i).weaken_domain_subset href hz.1.1.1) hz.1.2.2 hv
    refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_mono href Q.refines_refl le_rfl
      sign j .band hz.1.1, hz.1.2⟩, PacketTest.sourceDemandAt_mono ?_ used⟩, live⟩
    intro side band r
    cases r <;> simp only [PacketTest.ownerRegion,
      (A_base.test i).weaken_room_of_backstep Q.refines_refl rfl] <;> exact Set.Subset.rfl
  have cost (hn : s₁.mechanism.joinIndex = none) (z : ℂ)
      (hz : z ∈ ((A_base.test i).weaken href).sourceRegion H sign j atom) (hv : s₁.value z ≠ 0) :
      s₁.cost z = s₀.cost z :=
    hcost hn z ((A_base.test i).weaken_domain_subset href hz.1.1.1) hz.1.2.2 hv
  exact {
    cost_large := hlarge
    raw_loss hn sign' α' word hw z hz hcut hv demand hzD := by
      rw [cost hn z hz hv]
      exact L₀.raw_loss (hmech ▸ hn) sign' α' word hw z (active z hz hv).1 hcut (active z hz hv).2 demand hzD
    background_raw_loss hn sign' j' α' l hreq word hw z hz hcut hv demand hzD := by
      rw [cost hn z hz hv]
      exact L₀.background_raw_loss (hmech ▸ hn) sign' j' α' l hreq word hw z (active z hz hv).1 hcut
        (active z hz hv).2 demand hzD
    background_loss hn l word hw z hz hcut hv := by
      rw [cost hn z hz hv]
      exact L₀.background_loss (hmech ▸ hn) l word hw z (active z hz hv).1 hcut (active z hz hv).2
    rule_loss c r hr' hd hl cos hc hm word hw z hz hcut hv := by
      have hn : s₁.mechanism.joinIndex = none := by rw [hm]; rfl
      rw [cost hn z hz hv]
      exact L₀.rule_loss c r hr' hd hl cos hc (hmech.symm.trans hm) word hw z (active z hz hv).1 hcut
        (active z hz hv).2
    normalization_loss hn r hr' hb word hw z hz hcut hv := by
      rw [cost hn z hz hv]
      exact L₀.normalization_loss (hmech ▸ hn) r hr' hb word hw z (active z hz hv).1 hcut (active z hz hv).2
    join_room := hroom
    join_normalization_loss j' hj r hr' hb word hw z hz hcut hv hc :=
      L₀.join_normalization_loss j' (hmech ▸ hj) r hr' hb word hw z (active z hz hv).1 hcut (active z hz hv).2 hc
    later_join_normalization_loss j' hj r hr' hb word hw z hz hcut hv hd :=
      L₀.later_join_normalization_loss j' (hmech ▸ hj) r hr' hb word hw z (active z hz hv).1 hcut
        (active z hz hv).2 hd
    scale_loss hn sign' j' l hjl z hz hcut hv hd := by
      rw [cost hn z hz hv]
      exact L₀.scale_loss (hmech ▸ hn) sign' j' l hjl z (active z hz hv).1 hcut (active z hz hv).2 hd
    join_factor_loss j' hj z hz hcut hv :=
      L₀.join_factor_loss j' (hmech ▸ hj) z (active z hz hv).1 hcut (active z hz hv).2 }

/-- At an active source of one prepared input, raw jets of another prepared
input satisfy the affine numerical bound supplied by its fixed transport.
The same base certificate and cut control cutoff and join cases; the source
cost comparison supplies the reciprocal precision factor in the join case.
Source: 04-calculus.tex:305–310,407–429. -/
theorem PreparedBoundsOutput.active_raw_jet_logLe_numerical
    {Q₁ Q₂ : PacketCore Tag F n b}
    {R₁ R₂ Q : PacketRequest m n k b}
    (h₁ : (R₁.overlay Q).Refines Q) (h₂ : (R₂.overlay Q).Refines Q)
    {ι : Type} {A_base : ControlledPacketTests F b Q ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    {B_base : DifferentiatedPacketBounds A_base E_base}
    {E₁ : ∀ i, PacketEvaluation Q₁ ((A_base.test i).weaken h₁)}
    {E₂ : ∀ i, PacketEvaluation Q₂ ((A_base.test i).weaken h₂)}
    {B₁ : DifferentiatedPacketBounds (A_base.weaken h₁ rfl) E₁}
    {B₂ : DifferentiatedPacketBounds (A_base.weaken h₂ rfl) E₂}
    (hout₁ : PreparedBoundsOutput B_base B₁)
    {kappa offset : ℝ} (hkappa : 0 ≤ kappa)
    (hcutoff₂ : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
      ∀ i sign (j : Fin m) z cost,
        z ∈ ((A_base.test i).geometry.room sign j).domain →
        B_base.LossControlledAt eta c i sign j z cost →
        B₂.LossControlledAt (kappa * eta) (kappa * c + offset) i sign j z cost)
    (hjoin₂ : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i (j : Fin m) z,
      JoinFactorsBoundedAt A_base E_base i j z
        (eta * (A_base.test i).path.joinCost j z.re + c) →
      JoinFactorsBoundedAt (A_base.weaken h₂ rfl) E₂ i j z
        ((kappa * eta) * (A_base.test i).path.joinCost j z.re + (kappa * c + offset)))
    {eta c : ℝ} (heta : 0 ≤ eta) (hc : 0 ≤ c) {cut : RateThreshold m}
    (hbase : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut)
    {p_min : ℝ} (hp_pos : 0 < p_min) (hp_one : p_min ≤ 1)
    (hp_B₁ : p_min ≤ B₁.sourcePrecision)
    (idx₁ : PacketSourceIndex B₁.toUniformPacketBounds)
    {z : ℂ} (hz : z ∈ idx₁.active)
    (hready : cut.Ready (A_base.test idx₁.member).path z.re)
    (h₂ready : B₂.threshold.Ready (A_base.test idx₁.member).path z.re)
    {β : Space idx₁.band.val} (used : ((A_base.test idx₁.member).weaken h₂).MainDemandAt
      (R₂.overlay Q) idx₁.sign ⟨idx₁.band.castSucc, β⟩ z)
    {u : List (ComplexDerivativeSlot (n + k))} (hu : u ∈ (R₂.overlay Q).derivatives) :
    logPlusNorm (((E₂ idx₁.member).raw idx₁.sign ⟨idx₁.band.castSucc, β⟩).jet u z) ≤
      (kappa * eta) * (p_min⁻¹ * idx₁.term.cost z) + (kappa * c + offset) := by
  have hz_dom₂ : z ∈ (E₂ idx₁.member).domain idx₁.sign ⟨idx₁.band.castSucc, β⟩ :=
    (B₂.coverage idx₁.member z ⟨hz.1.1.2.1, h₂ready⟩).1 _ _ used
  have hU_pos : 0 < idx₁.term.cost z :=
    idx₁.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2
  have hcl_ge : p_min ≤ idx₁.term.costLower :=
    hp_B₁.trans (B₁.source_cost_lower _ _ _ _ _ _ _ _ _)
  have hloss_nn : 0 ≤ (kappa * eta) := mul_nonneg hkappa heta
  have hinv_pos : 0 < p_min⁻¹ := inv_pos.mpr hp_pos
  cases hmech : idx₁.term.mechanism with
  | cutoff rule r hr hd hl cos hcos =>
    have hj : idx₁.term.mechanism.joinIndex = none := by
      simp [hmech, SourceMechanism.joinIndex]
    obtain ⟨s_b, hs_b, hm, hsg, hb, hact, hcost⟩ := hout₁.sources idx₁ hj
    rcases s_b with ⟨i_b, sign_b, j_b, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩
    dsimp only at hm hsg hb
    subst hm; subst hsg; subst hb
    have hloss_b := B_base.lossControlledAt_of_source hbase
      ⟨idx₁.member, idx₁.sign, idx₁.band, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩
      hs_b (hact hz) hready
    have hloss₂ := hcutoff₂ eta c heta hc idx₁.member idx₁.sign idx₁.band z _
      ((A_base.test idx₁.member).weaken_domain_subset h₁ hz.1.1.1.1) hloss_b
    have hjet := hloss₂.1.1 idx₁.sign ⟨idx₁.band.castSucc, β⟩ (Or.inl used) u hu
      (PacketEvaluation.mem_lossDomain (fun _ => hz.1.1.1) hz_dom₂)
    rw [← hcost z hz] at hjet
    have h1 : 1 ≤ p_min⁻¹ := (one_le_inv₀ hp_pos).mpr hp_one
    have hU_le : idx₁.term.cost z ≤ p_min⁻¹ * idx₁.term.cost z := by nlinarith
    have hmul : (kappa * eta) * idx₁.term.cost z ≤
        (kappa * eta) * (p_min⁻¹ * idx₁.term.cost z) :=
      mul_le_mul_of_nonneg_left hU_le hloss_nn
    linarith
  | join j' h_lt =>
    have hj : idx₁.term.mechanism.joinIndex = some j' := by
      simp [hmech, SourceMechanism.joinIndex]
    obtain ⟨s_b, hs_b, hm, hsg, hb, hact, _⟩ := hout₁.joins idx₁ j' hj
    rcases s_b with ⟨i_b, sign_b, j_b, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩
    dsimp only at hm hsg hb
    subst hm; subst hsg; subst hb
    have hjfc_b := hbase.join_factor_loss
      ⟨idx₁.member, idx₁.sign, idx₁.band, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩
      j' hs_b z (hact hz) hready
    have hjfc₂ := hjoin₂ eta c heta hc idx₁.member j' z hjfc_b
    have hjet := hjfc₂.1 idx₁.sign idx₁.band β h_lt used u hu hz.1.1.1.1 hz_dom₂
    have hcomp := idx₁.term.cost_comparison z hz.1.1.1.1 hz.1.1.2.2 hz.2
    rw [hmech] at hcomp
    change idx₁.term.costLower * (A_base.test idx₁.member).path.joinCost j' z.re ≤
      idx₁.term.cost z at hcomp
    have hV_le : (A_base.test idx₁.member).path.joinCost j' z.re ≤
        p_min⁻¹ * idx₁.term.cost z := by
      change (A_base.test idx₁.member).path.joinCost j' z.re ≤ p_min⁻¹ * idx₁.term.cost z
      rcases le_total ((A_base.test idx₁.member).path.joinCost j' z.re) 0 with hV | hV
      · exact hV.trans (mul_nonneg hinv_pos.le hU_pos.le)
      · have h1 : p_min * (A_base.test idx₁.member).path.joinCost j' z.re ≤ idx₁.term.cost z :=
          (mul_le_mul_of_nonneg_right hcl_ge hV).trans hcomp
        have h2 := mul_le_mul_of_nonneg_left h1 hinv_pos.le
        rwa [inv_mul_cancel_left₀ hp_pos.ne'] at h2
    have hmul : (kappa * eta) *
        (A_base.test idx₁.member).path.joinCost j' z.re ≤
        (kappa * eta) * (p_min⁻¹ * idx₁.term.cost z) :=
      mul_le_mul_of_nonneg_left hV_le hloss_nn
    linarith

end Hilbert16.PacketCalculus
