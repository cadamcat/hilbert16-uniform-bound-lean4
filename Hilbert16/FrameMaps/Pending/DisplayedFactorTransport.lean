import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.FrameMaps.Pending.DisplayedMapScale
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Numerical factor transport for the displayed monomial

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
  Hilbert16.ExponentialMonomial

open private displayed_cutoff_generic displayed_join_generic normalization_jet_eq_of_lift
  from Hilbert16.FrameMaps.Pending.DisplayedMapScale

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Join costs are nonnegative at a room point, for every band. -/
private theorem displayedTransport_joinCost_nonneg
    {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign₀ : Bool) (j₀ : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign₀ j₀).domain) (sign : Bool) (j : Fin m) :
    0 ≤ T.path.joinCost j z.re := by
  have hstart : (T.geometry.room sign j).start < z.re := by
    rw [T.geometry.common_start sign j, ← T.geometry.common_start sign₀ j₀]
    exact hz.1
  have hrate := T.geometry.rates_positive sign j z.re hstart
  unfold FreePath.joinCost FreePath.scale
  exact div_nonneg (Real.exp_pos _).le hrate.le

/-- A nonnegative input level stays under the enlarged numerical cutoff. -/
private theorem numericalTransport_copy_le
    {kappa c0 eta c etaS cS cost p q t : ℝ}
    (hκ : 1 ≤ kappa) (hc0 : 0 ≤ c0) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp_def : p = eta * cost + c) (hq_def : q = etaS * cost + cS)
    (ht : t ≤ p) :
    t ≤ (kappa * (eta + etaS)) * cost + (kappa * (c + cS) + c0) := by
  have h1 : p ≤ kappa * p := le_mul_of_one_le_left hp hκ
  have h2 : 0 ≤ kappa * q := mul_nonneg (le_trans zero_le_one hκ) hq
  have h3 : t ≤ kappa * (p + q) + c0 :=
    calc t
        ≤ p := ht
      _ ≤ kappa * p := h1
      _ ≤ kappa * p + kappa * q := le_add_of_nonneg_right h2
      _ ≤ kappa * p + kappa * q + c0 := le_add_of_nonneg_right hc0
      _ = kappa * (p + q) + c0 := by rw [← mul_add]
  have h4 : kappa * (p + q) + c0 =
      (kappa * (eta + etaS)) * cost + (kappa * (c + cS) + c0) := by
    rw [hp_def, hq_def]
    ring
  exact h3.trans (le_of_eq h4)

/-- The generic raw bound is at most the enlarged numerical cutoff. -/
private theorem numericalTransport_raw_le
    {kappa c0 K K' eta c etaS cS cost p q : ℝ}
    (hK : K ≤ kappa) (hK' : K' ≤ c0) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp_def : p = eta * cost + c) (hq_def : q = etaS * cost + cS) :
    K * (p + q) + K' ≤
      (kappa * (eta + etaS)) * cost + (kappa * (c + cS) + c0) := by
  have hsum : 0 ≤ p + q := add_nonneg hp hq
  have h1 : K * (p + q) ≤ kappa * (p + q) := mul_le_mul_of_nonneg_right hK hsum
  have h2 : K * (p + q) + K' ≤ kappa * (p + q) + c0 := add_le_add h1 hK'
  have h4 : kappa * (p + q) + c0 =
      (kappa * (eta + etaS)) * cost + (kappa * (c + cS) + c0) := by
    rw [hp_def, hq_def]
    ring
  exact h2.trans (le_of_eq h4)

/-- The generic join bound is at most the enlarged numerical join level. -/
private theorem numericalTransport_join_le
    {kappa c0 K K' eta c J : ℝ}
    (hK : K ≤ kappa) (hK' : K' ≤ c0) (hη : 0 ≤ eta) (hc : 0 ≤ c) (hJ : 0 ≤ J) :
    K * (eta * J + c) + K' ≤ (kappa * eta) * J + (kappa * c + c0) := by
  have hV : 0 ≤ eta * J + c := add_nonneg (mul_nonneg hη hJ) hc
  have h1 : K * (eta * J + c) ≤ kappa * (eta * J + c) :=
    mul_le_mul_of_nonneg_right hK hV
  have h2 : K * (eta * J + c) + K' ≤ kappa * (eta * J + c) + c0 := add_le_add h1 hK'
  have h4 : kappa * (eta * J + c) + c0 =
      (kappa * eta) * J + (kappa * c + c0) := by ring
  exact h2.trans (le_of_eq h4)

/-- An input join level stays under the enlarged numerical join level. -/
private theorem numericalTransport_join_copy_le
    {kappa c0 eta c J : ℝ}
    (hκ : 1 ≤ kappa) (hc0 : 0 ≤ c0) (hη : 0 ≤ eta) (hc : 0 ≤ c) (hJ : 0 ≤ J) :
    eta * J + c ≤ (kappa * eta) * J + (kappa * c + c0) := by
  have hV : 0 ≤ eta * J + c := add_nonneg (mul_nonneg hη hJ) hc
  have h1 : eta * J + c ≤ kappa * (eta * J + c) := le_mul_of_one_le_left hV hκ
  have h2 : kappa * (eta * J + c) ≤ kappa * (eta * J + c) + c0 :=
    le_add_of_nonneg_right hc0
  have h4 : kappa * (eta * J + c) + c0 =
      (kappa * eta) * J + (kappa * c + c0) := by ring
  exact (h1.trans h2).trans (le_of_eq h4)

/-- The displayed evaluation transports numerical factor bounds on the same
fixed input and output source data. The coefficients precede every loss level;
current normalization weights remain the same.
Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–429.

Use `open private displayed_cutoff_generic displayed_join_generic
normalization_jet_eq_of_lift from Hilbert16.FrameMaps.Pending.DisplayedMapScale`.
Take kappa = max 1 (max Kc Kj), c0 = max Kc' Kj' from the two generic bounds.
Apply the cutoff bound at p = eta * cost + c and q = etaS * cost + cS;
copy background factors and identify normalization jets using the same lifts.
At joins use only eta,c, the generic join bound and the unchanged current
normalization term. No output sources or normalizations are chosen here. -/
theorem displayedFactorTransport (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R O : PacketRequest m n k b}
    (hPO : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines O)
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U)
    (U' : UniformPacketBounds
      (A.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R O hPO) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E i)))
    (D' : FixedSourceLossData
      (A.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R O hPO) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E i)) U') :
    NumericalCrossFactorTransport U D U' D' := by
  have hMO := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R O hPO
  obtain ⟨Kc, Kc', _, hKc'0, hcut⟩ :=
    displayed_cutoff_generic F C γ scaleCoeff scaleRep hPO A E
  obtain ⟨Kj, Kj', _, _, hjoin⟩ :=
    displayed_join_generic F C γ scaleCoeff scaleRep hPO A E
  let kappa : ℝ := max 1 (max Kc Kj)
  let c0 : ℝ := max Kc' Kj'
  have hkappa1 : 1 ≤ kappa := le_max_left _ _
  have hkappa0 : 0 ≤ kappa := le_trans zero_le_one hkappa1
  have hKc_le : Kc ≤ kappa := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKj_le : Kj ≤ kappa := le_trans (le_max_right _ _) (le_max_right _ _)
  have hKc'_le : Kc' ≤ c0 := le_max_left _ _
  have hKj'_le : Kj' ≤ c0 := le_max_right _ _
  have hc00 : 0 ≤ c0 := le_trans hKc'0 (le_max_left _ _)
  have hjets (i : ι) (sign : Bool) (r : NormalizationRequest m)
      (hr : r ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R O).normalizations)
      (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
      (hz : z ∈ ((A.test i).geometry.room sign r.band).domain) :
      (D'.normalization i sign r hr).jet word z =
        (D.normalization i sign r hr).jet word z :=
    normalization_jet_eq_of_lift F C γ scaleCoeff scaleRep (E i)
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E i))
      (by rfl) (by rfl) sign r
      (D'.normalization i sign r hr) (D.normalization i sign r hr) word hz
        ((A.test i).mem_weaken_domain_of_backstep hMO rfl hz)
  refine ⟨kappa, c0, hkappa0, hc00, ?_, ?_⟩
  · intro eta c etaS cS _ hc _ hcS i sign j z cost hz hscale hF
    obtain ⟨_, hFbgRaw, hFbg, hFnorm⟩ := hF
    have hq0 : 0 ≤ etaS * cost + cS :=
      le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _))
        (hscale sign j j le_rfl hz)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign' α hα word hw hd
      have hwO : word ∈ O.derivatives := hMO.2.2.1 hw
      have hp : 0 ≤ eta * cost + c :=
        le_trans (logPlusNorm_nonneg _) (hFbg j word hwO)
      have hb := hcut i z (eta * cost + c) (etaS * cost + cS) hp hq0 hFbgRaw hscale
        sign' α word (PacketTest.mainLossDemandAt_mono ((A.test i).ownerRegion_weaken_subset hMO) hα) hw hd
      exact hb.trans (numericalTransport_raw_le hKc_le hKc'_le hp hq0 rfl rfl)
    · intro sign' j' α l hreq word hw demand hzRaw
      have hwO : word ∈ O.derivatives := hMO.2.2.1 hw
      have hp : 0 ≤ eta * cost + c :=
        le_trans (logPlusNorm_nonneg _) (hFbg j word hwO)
      obtain ⟨u, hu, hs, hbn, hlab⟩ := hreq
      have hreqO : RequestedBackgroundLabel O sign' j' α l :=
        ⟨u, hMO.2.2.2.1 u hu, hs, hbn, hlab⟩
      have hjet :
          ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E i)).backgroundRaw
            l sign' ⟨j'.castSucc, α⟩).jet word z =
          ((E i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet word z := rfl
      have hdomEq :
          (displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E i)).backgroundRawDomain
            l sign' ⟨j'.castSucc, α⟩ =
          (E i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ := rfl
      obtain ⟨v, hv, hvs, hvb, hve, hvo, hvz⟩ :=
        PacketTest.backgroundDemandAt_mono ((A.test i).ownerRegion_weaken_subset hMO) demand
      have hb := hFbgRaw sign' j' α l hreqO word hwO
        ⟨v, hMO.2.2.2.1 v hv, hvs, hvb, hve, hvo, hvz⟩ (hdomEq ▸ hzRaw)
      have hlog : logPlusNorm
          (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E i)).backgroundRaw
            l sign' ⟨j'.castSucc, α⟩).jet word z) ≤ eta * cost + c := by
        rw [hjet]
        exact hb
      exact hlog.trans (numericalTransport_copy_le hkappa1 hc00 hp hq0 rfl rfl le_rfl)
    · intro l word hw
      have hwO : word ∈ O.derivatives := hMO.2.2.1 hw
      have hp : 0 ≤ eta * cost + c :=
        le_trans (logPlusNorm_nonneg _) (hFbg j word hwO)
      have hjet :
          ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E i)).background
            sign j l).jet word z =
          ((E i).background sign j l).jet word z := rfl
      have hlog : logPlusNorm
          (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep hPO (E i)).background
            sign j l).jet word z) ≤ eta * cost + c := by
        rw [hjet]
        exact hFbg l word hwO
      exact hlog.trans (numericalTransport_copy_le hkappa1 hc00 hp hq0 rfl rfl le_rfl)
    · intro r hr hband word hw
      have hwO : word ∈ O.derivatives := hMO.2.2.1 hw
      have hp : 0 ≤ eta * cost + c :=
        le_trans (logPlusNorm_nonneg _) (hFbg j word hwO)
      have hzR : z ∈ ((A.test i).geometry.room sign r.band).domain := by
        simpa [hband] using hz
      have hnorm := hjets i sign r hr word hzR
      have hlog : logPlusNorm ((D'.normalization i sign r hr).jet word z) ≤
          eta * cost + c := by
        rw [hnorm]
        exact hFnorm r hr hband word hwO
      exact hlog.trans (numericalTransport_copy_le hkappa1 hc00 hp hq0 rfl rfl le_rfl)
  · intro eta c hη hc w i sign j z hJL
    obtain ⟨hA, hB, hC⟩ := hJL
    let Jv := (A.test i).path.joinCost j z.re
    let sre := (((A.test i).geometry.determination sign j).scale j z).re
    have hD := hjoin i j z (eta * Jv + c) hC
    refine ⟨?_, ?_, ?_⟩
    · intro r hr hband word hw hcol
      have hcol := (A.test i).weaken_collar_subset hMO hcol
      have hwO : word ∈ O.derivatives := hMO.2.2.1 hw
      have hzD : z ∈ ((A.test i).geometry.room sign j).domain := hcol.1
      have hJ : 0 ≤ Jv :=
        displayedTransport_joinCost_nonneg (A.test i) sign j hzD sign j
      have hzR : z ∈ ((A.test i).geometry.room sign r.band).domain := by
        simpa [hband] using hzD
      have hnorm := hjets i sign r hr word hzR
      have hbase := hA r hr hband word hwO hcol
      have hstep : w * sre + eta * Jv + c ≤
          w * sre + (kappa * eta) * Jv + (kappa * c + c0) := by
        have hcopy := numericalTransport_join_copy_le hkappa1 hc00 hη hc hJ
        calc w * sre + eta * Jv + c
            = w * sre + (eta * Jv + c) := by ring
          _ ≤ w * sre + ((kappa * eta) * Jv + (kappa * c + c0)) :=
              add_le_add_right hcopy (w * sre)
          _ = w * sre + (kappa * eta) * Jv + (kappa * c + c0) := by ring
      calc logPlusNorm ((D'.normalization i sign r hr).jet word z)
          = logPlusNorm ((D.normalization i sign r hr).jet word z) :=
            congrArg logPlusNorm hnorm
        _ ≤ w * sre + eta * Jv + c := hbase
        _ ≤ w * sre + (kappa * eta) * Jv + (kappa * c + c0) := hstep
    · intro r hr hlt word hw hzR
      have hzR := (A.test i).weaken_domain_subset hMO hzR
      have hwO : word ∈ O.derivatives := hMO.2.2.1 hw
      have hJ : 0 ≤ Jv :=
        displayedTransport_joinCost_nonneg (A.test i) sign r.band hzR sign j
      have hnorm := hjets i sign r hr word hzR
      have hbase := hB r hr hlt word hwO hzR
      exact (congrArg logPlusNorm hnorm).le.trans
        (hbase.trans (numericalTransport_join_copy_le hkappa1 hc00 hη hc hJ))
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign' l α hjl hα word hw hz hzE
        have hJ : 0 ≤ Jv :=
          displayedTransport_joinCost_nonneg (A.test i) sign' l ((A.test i).weaken_domain_subset hMO hz) sign j
        exact (hD.1 sign' l α hjl hα word hw hz hzE).trans
          (numericalTransport_join_le hKj_le hKj'_le hη hc hJ)
      · intro sign' l α l' hjl hreq word hw hz demand hzD
        have hJ : 0 ≤ Jv :=
          displayedTransport_joinCost_nonneg (A.test i) sign' l ((A.test i).weaken_domain_subset hMO hz) sign j
        exact (hD.2.1 sign' l α l' hjl hreq word hw hz demand hzD).trans
          (numericalTransport_join_le hKj_le hKj'_le hη hc hJ)
      · intro sign' l l' hjl word hw hz
        have hJ : 0 ≤ Jv :=
          displayedTransport_joinCost_nonneg (A.test i) sign' l ((A.test i).weaken_domain_subset hMO hz) sign j
        exact (hD.2.2.1 sign' l l' hjl word hw hz).trans
          (numericalTransport_join_le hKj_le hKj'_le hη hc hJ)
      · intro sign' l l' hjl hll hz
        have hJ : 0 ≤ Jv :=
          displayedTransport_joinCost_nonneg (A.test i) sign' l ((A.test i).weaken_domain_subset hMO hz) sign j
        exact (hD.2.2.2 sign' l l' hjl hll hz).trans
          (numericalTransport_join_le hKj_le hKj'_le hη hc hJ)

end Hilbert16.FrameMaps
