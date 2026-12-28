import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyInputSideNeed
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyGrowth
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Fixed affine loss coefficients of polynomial raws -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Leaves

variable (A : LooseSourceTuple C s) (p : PacketPolynomial s)

/-- One nonnegative affine pair transports the base numerical loss bounds
both at cutoff points and at later-band join factors.
Source: 03-separation.tex:197–202; 04-calculus.tex:245–313,407–429.

Choose the same input bounds and their PreparedBoundsOutput witnesses before
all numerical levels. For each input choose its fixed pair a_e,b_e from
loss_transport, using both conjuncts of that same pair. With c1,c0 from
polyOutputLogOfInput and Ml from polyLeafRaw_bounded, take
kappa=(1+c1)*(1+sum a_e), offset=(1+c1)*sum b_e+c0+Ml.
At a base loss-controlled point X=eta*cost+c is nonnegative by the current
scale component, and input sizes are a_e*X+b_e. Repeat the finite polynomial
and bounded-leaf calculation, with the full factor/scale pair. At joins use
the second transport conjunct for these SAME input bounds and coefficients;
all original later-band room/domain guards and the base background/scale
copies remain. No source, output or coefficient is chosen from eta,c. -/
theorem polyRawAffineLoss_join_exists {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ kappa offset : ℝ, 0 ≤ kappa ∧ 0 ≤ offset ∧
      PolyRawLoss A.toPacketTuple A.evaluationMap p h_src A_base E_base B_base kappa offset ∧
      PolyRawJoinLoss A.toPacketTuple A.evaluationMap p h_src A_base E_base B_base kappa offset := by
  classical
  let R_src := polyOrdinarySourceRequest A.toPacketTuple p
    (polyTransitionClosure A.toPacketTuple p R)
  let P_prep := commonSourcePreparation A R_src
  have hRO := polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src
  have hSO := PacketRequest.overlay_refines_right (P_prep.refines.trans h_src)
  have hside_e : ∀ e : Fin s,
      (A.evaluationMap e).sideNeed R_src K ≤ R_src.minimumSideWeight :=
    fun e => polyInput_sideNeed_le A p R K hside e
  have hbounds := fun e : Fin s => (A.evaluationMap e).boundsOfBase ι R_src Q
    ((P_prep.source e).trans h_src) A_base E_base K B_base
    (PacketLabelGrowth.of_refines (P_prep.source e) hG) (hside_e e)
  have hQ : ∀ {w}, w ∈ (R.overlay Q).derivatives → ∀ u, u.Sublist w →
      u ∈ (R_src.overlay Q).derivatives :=
    fun hw u hu =>
      (polyOrdinarySourceRequest_refines A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R)).2.2.1
        ((polyTransitionClosure_refines A.toPacketTuple p R).2.2.1
          (R.derivatives_sublist _ hw u hu))
  obtain ⟨Ml, hMl0, hleaf⟩ := polyLeafRaw_bounded A p h_src ι A_base E_base
  let Bin := fun e => (hbounds e).choose
  have hout : ∀ e, PreparedBoundsOutput B_base (Bin e) := fun e => (hbounds e).choose_spec
  let ae : Fin s → ℝ := fun e => (hout e).loss_transport.choose
  let be : Fin s → ℝ := fun e => (hout e).loss_transport.choose_spec.choose
  have hae : ∀ e, 0 ≤ ae e := fun e => (hout e).loss_transport.choose_spec.choose_spec.1
  have hbe : ∀ e, 0 ≤ be e := fun e => (hout e).loss_transport.choose_spec.choose_spec.2.1
  have hcut := fun e => (hout e).loss_transport.choose_spec.choose_spec.2.2.1
  have hjoin := fun e => (hout e).loss_transport.choose_spec.choose_spec.2.2.2
  let Nf : ℝ := (polyRequestMaxFiberCard A.toPacketTuple p (polyGrowthLabels R) : ℝ)
  let Ns : ℝ := (((2 ^ (Q.derivatives.sup List.length)) : ℕ) : ℝ)
  have hNf0 : 0 ≤ Nf := Nat.cast_nonneg _
  have hNs0 : 0 ≤ Ns := Nat.cast_nonneg _
  let c1 := polyRawLogCoeff₁ 1 Nf Ns p
  let c0 := polyRawLogCoeff₀ 1 0 Nf Ns p
  have hc1 : 0 ≤ c1 := polyRawLogCoeff₁_nonneg _ _ _ zero_le_one hNf0 hNs0 p
  have hc0 : 0 ≤ c0 := polyRawLogCoeff₀_nonneg _ _ _ _ le_rfl hNf0 hNs0 p
  let kappa : ℝ := (1 + c1) * (1 + ∑ e : Fin s, ae e)
  let offset : ℝ := (1 + c1) * ∑ e : Fin s, be e + c0 + Ml
  have hsum (X : ℝ) : ∑ e : Fin s, (ae e * X + be e) =
      (∑ e : Fin s, ae e) * X + ∑ e : Fin s, be e := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hident (X : ℝ) : kappa * X + offset =
      (1 + c1) * (X + ∑ e : Fin s, (ae e * X + be e)) + c0 + Ml := by
    dsimp only [kappa, offset]
    rw [hsum X]
    ring
  have hterms (X : ℝ) (hX : 0 ≤ X) : 0 ≤ ∑ e : Fin s, (ae e * X + be e) :=
    Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hae e) hX) (hbe e)
  have habsorb (X : ℝ) (hX : 0 ≤ X) : X ≤ kappa * X + offset := by
    rw [hident X]
    nlinarith [hc1, hc0, hMl0, hX, hterms X hX]
  have hpolyLe (X : ℝ) (hX : 0 ≤ X) :
      c1 * ∑ e : Fin s, (ae e * X + be e) + c0 ≤ kappa * X + offset := by
    rw [hident X]
    nlinarith [hc1, hMl0, hX, hterms X hX]
  have hleafLe (X : ℝ) (hX : 0 ≤ X) : Ml ≤ kappa * X + offset := by
    rw [hident X]
    nlinarith [hc1, hc0, hMl0, hX, hterms X hX]
  have hkappa0 : 0 ≤ kappa := by
    dsimp only [kappa]
    have hS : 0 ≤ ∑ e : Fin s, ae e := Finset.sum_nonneg fun e _ => hae e
    exact mul_nonneg (by linarith [hc1]) (by linarith)
  have hoffset0 : 0 ≤ offset := by
    dsimp only [offset]
    have hS : 0 ≤ ∑ e : Fin s, be e := Finset.sum_nonneg fun e _ => hbe e
    nlinarith [hc1, hc0, hMl0, hS]
  refine ⟨kappa, offset, hkappa0, hoffset0, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · intro eta c heta hc i sign j z cost hz hB
    set X := eta * cost + c with hXdef
    have hX0 : 0 ≤ X := by
      have hscale := hB.2 sign j j le_rfl hz
      exact le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)) hscale
    exact habsorb X hX0
  · intro eta c heta hc i sign j z cost hz hB sign' α hα word hw hd
    set X := eta * cost + c with hXdef
    have hX0 : 0 ≤ X := by
      have hscale := hB.2 sign j j le_rfl hz
      exact le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)) hscale
    let Y : ℝ := ∑ e : Fin s, (ae e * X + be e)
    have hY0 : 0 ≤ Y := hterms X hX0
    obtain ⟨d, β⟩ := α
    by_cases hdm : d.val < m
    · obtain ⟨j', rfl⟩ : ∃ j' : Fin m, d = j'.castSucc := ⟨⟨d.val, hdm⟩, Fin.ext rfl⟩
      have hzr : z ∈ ((A_base.test i).geometry.room sign' j').domain :=
        (A_base.test i).weaken_domain_subset hRO (PacketEvaluation.mem_room_of_mem_lossDomain
          (E := polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i))
          (α := ⟨j'.castSucc, β⟩) (by simp) hd)
      rw [ PacketEvaluation.lossDomain_castSucc] at hd
      have main : (A_base.test i).MainDemandAt R sign' ⟨j'.castSucc, β⟩ z :=
        polyLossDemand_band hα
      have hpoly := polyOutputLogOfInput A.toPacketTuple A.evaluationMap p h_src (E_base i) Y hY0
        sign' j' β main.requestedMainLabel word Q.derivatives
        ((polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw)
        z hzr hd.2 (fun e _ β' hβ' u hu => by
          have hL := hcut e eta c heta hc i sign j z cost hz hB
          have hd' := polyEvalOfBase_factor A.toPacketTuple A.evaluationMap p h_src (E_base i)
            (sign := sign') (j := j') (α := β) e β' hβ' hd.2
          have h1 := hL.1.1 sign' ⟨j'.castSucc, β'⟩
            (Or.inl (mainDemandAt_same_backstep (A_base.test i) hSO rfl
              (polyOperandDemand A p main β' hβ'))) u (hQ hw u hu)
            (PacketEvaluation.mem_lossDomain (fun _ => hd.1) hd')
          have hlin : (ae e * eta) * cost + (ae e * c + be e) = ae e * X + be e := by
            simp only [hXdef]; ring
          rw [hlin] at h1
          exact h1.trans (Finset.single_le_sum
            (f := fun e => ae e * X + be e)
            (fun e _ => add_nonneg (mul_nonneg (hae e) hX0) (hbe e)) (Finset.mem_univ e)))
      have hpoly' : logPlusNorm (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src
          (E_base i)).raw sign' ⟨j'.castSucc, β⟩).jet word z) ≤ c1 * Y + c0 := by
        simpa only [Y, c1, c0, Nf, Ns] using hpoly
      exact hpoly'.trans (hpolyLe X hX0)
    · obtain rfl : d = Fin.last m := Fin.ext (by have := d.isLt; simp only [Fin.val_last]; omega)
      have hMl := hleaf i sign' β hα.requestedMainLabel word hw z
        (PacketEvaluation.mem_domain_of_mem_lossDomain (Nat.lt_irrefl m) hd)
      exact hMl.trans (hleafLe X hX0)
  · intro eta c heta hc i j z hbase
    let V := (A_base.test i).path.joinCost j z.re
    let X := eta * V + c
    have hlevel : (kappa * eta) * (A_base.test i).path.joinCost j z.re + (kappa * c + offset) =
        kappa * X + offset := by
      dsimp only [X, V]; ring
    rw [hlevel]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign l α hjl hα word hw hz hzD
      have hzOut := hz
      have hz := (A_base.test i).weaken_domain_subset hRO hz
      have hV : 0 < V := joinCost_pos_of_room (A_base.test i) sign l j hz
      have hX0 : 0 ≤ X := add_nonneg (mul_nonneg heta hV.le) hc
      let Y : ℝ := ∑ e : Fin s, (ae e * X + be e)
      have hY0 : 0 ≤ Y := hterms X hX0
      have hIn : ∀ (e : Fin s), p.UsesInput e → ∀ (β : Space l.val),
          β ∈ polyRawSourcePrefixes A.toPacketTuple sign p l.castSucc α →
          ∀ (u : List (ComplexDerivativeSlot (n + k))), u.Sublist word →
          logPlusNorm ((((A.evaluationMap e).evaluateOverlay ((P_prep.source e).trans h_src)
            (E_base i)).raw sign ⟨l.castSucc, β⟩).jet u z) ≤ Y := by
        intro e _ β hβ u hu
        have hfactor := hjoin e eta c heta hc i j z hbase
        have hbound := hfactor.1 sign l β hjl
          (polyOperandDemand A p (R := R) (T := (A_base.test i).weaken hRO) hα β hβ) u (hQ hw u hu) hzOut
          (polyEvalOfBase_factor A.toPacketTuple A.evaluationMap p h_src (E_base i)
            (sign := sign) (j := l) (α := α) e β hβ hzD)
        refine (hbound.trans (le_of_eq ?_)).trans (Finset.single_le_sum
          (f := fun e => ae e * X + be e)
          (fun e _ => add_nonneg (mul_nonneg (hae e) hX0) (hbe e)) (Finset.mem_univ e))
        simp only [ControlledPacketTests.weaken, PacketTest.weaken]
        refine Eq.trans
          (b := (ae e * eta) * V + (ae e * c + be e)) ?_ ?_
        · rfl
        · dsimp only [X, V]; ring
      have hpoly := polyOutputLogOfInput A.toPacketTuple A.evaluationMap p h_src (E_base i) Y hY0
        sign l α hα.requestedMainLabel word Q.derivatives
        ((polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw)
        z hz hzD hIn
      have hpoly' : logPlusNorm (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src
          (E_base i)).raw sign ⟨l.castSucc, α⟩).jet word z) ≤ c1 * Y + c0 := by
        simpa only [Y, c1, c0, Nf, Ns] using hpoly
      exact hpoly'.trans (hpolyLe X hX0)
    · intro sign l α l' hjl hreq word hw hz demand hzD
      have hz := (A_base.test i).weaken_domain_subset hRO hz
      have hV : 0 ≤ V := (joinCost_pos_of_room (A_base.test i) sign l j hz).le
      have hX0 : 0 ≤ X := add_nonneg (mul_nonneg heta hV) hc
      have hreqQ : RequestedBackgroundLabel Q sign l α l' :=
        RequestedBackgroundLabel.mono (polyOverlay_refines_right A.toPacketTuple
          A.evaluationMap p h_src) hreq
      obtain ⟨v, hv, hs, hb, he, ho, hzv⟩ := demand
      have hbound := hbase.2.1 sign l α l' hjl hreqQ word
        ((polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw) hz
        ⟨v, (polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.2.1 v hv,
          hs, hb, he, ho, (A_base.test i).ownerRegion_weaken_subset hRO _ _ _ hzv⟩ hzD
      have hfield : (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src
          (E_base i)).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet word z) =
          (((E_base i).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet word z) := rfl
      rw [hfield]
      have hXeq : eta * (A_base.test i).path.joinCost j z.re + c = X := by
        dsimp only [X, V]
      rw [hXeq] at hbound
      exact hbound.trans (habsorb X hX0)
    · intro sign l l' hjl word hw hz
      have hz := (A_base.test i).weaken_domain_subset hRO hz
      have hV : 0 ≤ V := (joinCost_pos_of_room (A_base.test i) sign l j hz).le
      have hX0 : 0 ≤ X := add_nonneg (mul_nonneg heta hV) hc
      have hbound := hbase.2.2.1 sign l l' hjl word
        ((polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw) hz
      have hfield : (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src
          (E_base i)).background sign l l').jet word z) =
          (((E_base i).background sign l l').jet word z) := rfl
      rw [hfield]
      have hXeq : eta * (A_base.test i).path.joinCost j z.re + c = X := by
        dsimp only [X, V]
      rw [hXeq] at hbound
      exact hbound.trans (habsorb X hX0)
    · intro sign l l' hjl hll hz
      have hz := (A_base.test i).weaken_domain_subset hRO hz
      have hV : 0 ≤ V := (joinCost_pos_of_room (A_base.test i) sign l j hz).le
      have hX0 : 0 ≤ X := add_nonneg (mul_nonneg heta hV) hc
      have hbound := hbase.2.2.2 sign l l' hjl hll hz
      have hXeq : eta * (A_base.test i).path.joinCost j z.re + c = X := by
        dsimp only [X, V]
      rw [hXeq] at hbound
      exact hbound.trans (habsorb X hX0)

end Leaves

end Hilbert16.PacketCalculus
