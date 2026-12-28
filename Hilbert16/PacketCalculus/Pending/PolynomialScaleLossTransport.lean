import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyInputSideNeed
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyGrowth
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Fixed numerical factor transport for polynomial prepared maps -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Set Filter
open scoped Topology BigOperators
open Hilbert16.Blueprint

/- Proof sketch. Keep polyRawInput_exists and its output bounds fixed before all numerical levels.
Run hM at Rs = polyOrdinarySourceRequest A p (polyTransitionClosure A p R); choose fixed ki, di >= 0.
For Nf = polyRequestMaxFiberCard A p R.labels and Ns = 2^(O.derivatives.sup List.length), use the old
polyRawLogCoeff constants c1,c0 and polyLeafRaw_bounded constant Ml. Choose kappa=(1+c1)*(1+sum ki),
constant=(1+c1)*sum di+c0+Ml. Reuse liftedEvaluation_jet_agree and polyOutputLogOfInput on the summed
input numerical budgets; copy base normalizations via polyOutNormalization_jet_eq_base, retaining w.
Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429. -/
/-- Polynomial maps transport factor bounds with coefficients fixed before
all later numerical loss levels and additive constants.
Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429. -/
theorem polynomialScaleLossTransport {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (M : ∀ i, PreparedPacketEvaluationMap C (A.core i))
    (hM : ∀ i, PreparedScaleLossTransport (M i)) (p : PacketPolynomial s) :
    PreparedScaleLossTransport
      (Hilbert16.PacketCalculus.polyOrdinaryPreparedMap
        (Hilbert16.PacketCalculus.polySourceTuple A (fun i => (M i).toLoose)) p
        (fun i R => (M i).controlsSame R) (fun i => (M i).growthControlInvariant)) := by
  classical
  let evalMap := fun i => (M i).toLoose
  let S := polySourceTuple A evalMap
  intro ι R O hPO Tf Ev K B hG hside
  obtain ⟨H⟩ := polyRawInput_exists S p hPO ι Tf Ev B K hG hside
  let Bout := polyDifferentiatedBoundsOfBase A evalMap p hPO ι Tf Ev B H
  refine ⟨Bout, polyDifferentiatedBoundsOfBase_output A evalMap p hPO ι Tf Ev B H, ?_⟩
  let Rs := polyOrdinarySourceRequest A p (polyTransitionClosure A p R)
  let Pprep := commonSourcePreparation S Rs
  have hi := fun e : Fin s =>
    hM e ι Rs O ((Pprep.source e).trans hPO) Tf Ev K B
      (PacketLabelGrowth.of_refines (Pprep.source e) hG)
      (polyInput_sideNeed_le S p R K hside e)
  have hcross : ∀ e : Fin s, CrossFactorTransport B ((hi e).choose) :=
    fun e => (hi e).choose_spec.2
  unfold CrossFactorTransport NumericalCrossFactorTransport at hcross
  let ki : Fin s → ℝ := fun e => (hcross e).choose
  let di : Fin s → ℝ := fun e => (hcross e).choose_spec.choose
  have hki : ∀ e, 0 ≤ ki e := fun e => (hcross e).choose_spec.choose_spec.1
  have hdi : ∀ e, 0 ≤ di e := fun e => (hcross e).choose_spec.choose_spec.2.1
  have hcut := fun e => (hcross e).choose_spec.choose_spec.2.2.1
  have hjoinI := fun e => (hcross e).choose_spec.choose_spec.2.2.2
  have hQ : ∀ {w}, w ∈ (R.overlay O).derivatives → ∀ u, u.Sublist w →
      u ∈ (Rs.overlay O).derivatives :=
    fun {w} hw u hu =>
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R)).2.2.1
        ((polyTransitionClosure_refines A p R).2.2.1
          (R.derivatives_sublist w hw u hu))
  have hWQ := polyOverlay_refines_right A evalMap p hPO
  have hSO := PacketRequest.overlay_refines_right (Pprep.refines.trans hPO)
  let Nf : ℝ := (polyRequestMaxFiberCard A p (polyGrowthLabels R) : ℝ)
  let Ns : ℝ := ((2 ^ (O.derivatives.sup List.length) : ℕ) : ℝ)
  have hNf0 : 0 ≤ Nf := Nat.cast_nonneg _
  have hNs0 : 0 ≤ Ns := Nat.cast_nonneg _
  let c1 := polyRawLogCoeff₁ 1 Nf Ns p
  let c0 := polyRawLogCoeff₀ 1 0 Nf Ns p
  have hc1 : 0 ≤ c1 := polyRawLogCoeff₁_nonneg 1 Nf Ns zero_le_one hNf0 hNs0 p
  have hc0 : 0 ≤ c0 := polyRawLogCoeff₀_nonneg 1 0 Nf Ns le_rfl hNf0 hNs0 p
  obtain ⟨Ml, hMl, hleaf⟩ := polyLeafRaw_bounded S p hPO ι Tf Ev
  let kappa : ℝ := (1 + c1) * (1 + ∑ e : Fin s, ki e)
  let cout : ℝ := (1 + c1) * ∑ e : Fin s, di e + c0 + Ml
  have hident (Z : ℝ) :
      (1 + c1) * (Z + ∑ e : Fin s, (ki e * Z + di e)) + c0 + Ml = kappa * Z + cout := by
    have hsum : ∑ e : Fin s, (ki e * Z + di e) =
        (∑ e : Fin s, ki e) * Z + ∑ e : Fin s, di e := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp only [kappa, cout]
    rw [hsum]
    ring
  have habsorb (Z : ℝ) (hZ : 0 ≤ Z) : Z ≤ kappa * Z + cout := by
    rw [← hident Z]
    have hterms : 0 ≤ ∑ e : Fin s, (ki e * Z + di e) :=
      Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hki e) hZ) (hdi e)
    nlinarith [hc1, hc0, hMl, hZ, hterms]
  have hpolyLe (Z : ℝ) (hZ : 0 ≤ Z) :
      c1 * (Z + ∑ e : Fin s, (ki e * Z + di e)) + c0 ≤ kappa * Z + cout := by
    rw [← hident Z]
    have hterms : 0 ≤ ∑ e : Fin s, (ki e * Z + di e) :=
      Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hki e) hZ) (hdi e)
    nlinarith [hc1, hMl, hZ, hterms]
  have hleafLe (Z : ℝ) (hZ : 0 ≤ Z) : Ml ≤ kappa * Z + cout := by
    rw [← hident Z]
    have hterms : 0 ≤ ∑ e : Fin s, (ki e * Z + di e) :=
      Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hki e) hZ) (hdi e)
    nlinarith [hc1, hc0, hMl, hZ, hterms]
  have hkappa0 : 0 ≤ kappa := by
    dsimp only [kappa]
    have hS : 0 ≤ ∑ e : Fin s, ki e := Finset.sum_nonneg fun e _ => hki e
    exact mul_nonneg (add_nonneg zero_le_one hc1) (add_nonneg zero_le_one hS)
  have hcout0 : 0 ≤ cout := by
    dsimp only [cout]
    have hS : 0 ≤ ∑ e : Fin s, di e := Finset.sum_nonneg fun e _ => hdi e
    nlinarith [hc1, hc0, hMl, hS]
  unfold CrossFactorTransport NumericalCrossFactorTransport
  refine ⟨kappa, cout, hkappa0, hcout0, ?_, ?_⟩
  · intro eta c etaS cS hη hc hηS hcS i sign j z cost hz hscale hF
    set X := eta * cost + c with hXdef
    set XS := etaS * cost + cS with hXSdef
    have hXS0 : 0 ≤ XS :=
      le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)) (hscale sign j j le_rfl hz)
    have hbud : kappa * (X + XS) + cout =
        (kappa * (eta + etaS)) * cost + (kappa * (c + cS) + cout) := by
      dsimp only [X, XS]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign' α hα word hw hd
      have hder : word ∈ O.derivatives := hWQ.2.2.1 hw
      have hX0 : 0 ≤ X := le_trans (logPlusNorm_nonneg _) (hF.2.2.1 j word hder)
      have hZ0 : 0 ≤ X + XS := add_nonneg hX0 hXS0
      let Y : ℝ := X + XS + ∑ e : Fin s, (ki e * (X + XS) + di e)
      have hY0 : 0 ≤ Y :=
        add_nonneg hZ0 (Finset.sum_nonneg fun e _ =>
          add_nonneg (mul_nonneg (hki e) hZ0) (hdi e))
      obtain ⟨d, β⟩ := α
      by_cases hdm : d.val < m
      · obtain ⟨l, rfl⟩ : ∃ l : Fin m, d = l.castSucc := ⟨⟨d.val, hdm⟩, Fin.ext rfl⟩
        have hzr :=
          (Tf.test i).weaken_domain_subset hWQ
            (PacketEvaluation.mem_room_of_mem_lossDomain (α := ⟨l.castSucc, β⟩) (by simp) hd)
        erw [ PacketEvaluation.lossDomain_castSucc] at hd
        have main :
          (Tf.test i).MainDemandAt R sign' ⟨l.castSucc, β⟩ z :=
            PacketTest.mainDemandAt_mono ((Tf.test i).ownerRegion_weaken_subset hWQ)
              (polyLossDemand_band hα)
        have hpoly := polyOutputLogOfInput A evalMap p hPO (Ev i) Y hY0 sign' l β
          main.requestedMainLabel word
          O.derivatives hder z hzr hd.2 (fun e _ β' hβ' u hu => by
            have hL := hcut e eta c etaS cS hη hc hηS hcS i sign j z cost hz hscale hF
            have hd' := polyEvalOfBase_factor A evalMap p hPO (Ev i)
              (sign := sign') (j := l) (α := β) e β' hβ' hd.2
            have h1 := hL.1 sign' ⟨l.castSucc, β'⟩
              (Or.inl (mainDemandAt_same_backstep (Tf.test i) hSO rfl
                (polyOperandDemand S p main β' hβ'))) u (hQ hw u hu)
              (PacketEvaluation.mem_lossDomain (fun _ => hd.1) hd')
            have hlin : (ki e * (eta + etaS)) * cost + (ki e * (c + cS) + di e) =
                ki e * (X + XS) + di e := by
              dsimp only [X, XS]; ring
            rw [hlin] at h1
            exact (h1.trans (Finset.single_le_sum
              (f := fun e : Fin s => ki e * (X + XS) + di e)
              (fun e _ => add_nonneg (mul_nonneg (hki e) hZ0) (hdi e))
              (Finset.mem_univ e))).trans (le_add_of_nonneg_left hZ0))
        have hpoly' : logPlusNorm (((polyEvalOfBase A evalMap p hPO (Ev i)).raw
            sign' ⟨l.castSucc, β⟩).jet word z) ≤ c1 * Y + c0 := by
          simpa only [Y, c1, c0, Nf, Ns] using hpoly
        exact (hpoly'.trans (hpolyLe (X + XS) hZ0)).trans (le_of_eq hbud)
      · obtain rfl : d = Fin.last m :=
          Fin.ext (by have := d.isLt; simp only [Fin.val_last]; omega)
        have ht := hleaf i sign' β hα.requestedMainLabel word hw z
          (PacketEvaluation.mem_domain_of_mem_lossDomain (Nat.lt_irrefl m) hd)
        exact (ht.trans (hleafLe (X + XS) hZ0)).trans (le_of_eq hbud)
    · rintro sign' l α node hreq word hw demand hd
      obtain ⟨v, hv, rest⟩ := PacketTest.backgroundDemandAt_mono
        ((Tf.test i).ownerRegion_weaken_subset hWQ) demand
      have hder : word ∈ O.derivatives := hWQ.2.2.1 hw
      have hX0 : 0 ≤ X := le_trans (logPlusNorm_nonneg _) (hF.2.2.1 j word hder)
      have hZ0 : 0 ≤ X + XS := add_nonneg hX0 hXS0
      exact (hF.2.1 sign' l α node (RequestedBackgroundLabel.mono hWQ hreq) word hder
        ⟨v, hWQ.2.2.2.1 v hv, rest⟩ hd).trans
        (((le_add_of_nonneg_right hXS0).trans (habsorb (X + XS) hZ0)).trans (le_of_eq hbud))
    · intro node word hw
      have hder : word ∈ O.derivatives := hWQ.2.2.1 hw
      have hX0 : 0 ≤ X := le_trans (logPlusNorm_nonneg _) (hF.2.2.1 j word hder)
      have hZ0 : 0 ≤ X + XS := add_nonneg hX0 hXS0
      exact (hF.2.2.1 node word hder).trans
        (((le_add_of_nonneg_right hXS0).trans (habsorb (X + XS) hZ0)).trans (le_of_eq hbud))
    · intro r hr hband word hw
      have hder : word ∈ O.derivatives := hWQ.2.2.1 hw
      have hX0 : 0 ≤ X := le_trans (logPlusNorm_nonneg _) (hF.2.2.1 j word hder)
      have hZ0 : 0 ≤ X + XS := add_nonneg hX0 hXS0
      have hzr : z ∈ ((Tf.test i).geometry.room sign r.band).domain := hband ▸ hz
      change logPlusNorm ((polyOutNormalization A evalMap p R ι
        (Tf.weaken (polyOverlay_refines_right A evalMap p hPO) rfl)
        (fun t => polyEvalOfBase A evalMap p hPO (Ev t)) i sign r hr).jet word z) ≤ _
      rw [polyOutNormalization_jet_eq_base A evalMap p hPO Tf Ev i sign r hr
        (B.normalization i sign r hr) word hzr]
      exact (hF.2.2.2 r hr hband word hder).trans
        (((le_add_of_nonneg_right hXS0).trans (habsorb (X + XS) hZ0)).trans (le_of_eq hbud))
  · intro eta c hη hc w i sign j z hJ
    let V := (Tf.test i).path.joinCost j z.re
    set X := eta * V + c with hXdef
    have hrest : kappa * X + cout = (kappa * eta) * V + (kappa * c + cout) := by
      dsimp only [X, V]
      ring
    have hCur := hJ.1
    have hLater := hJ.2.1
    have hJF := hJ.2.2
    refine ⟨?_, ?_, ?_⟩
    · intro r hr hband word hw hcol
      have hcol := (Tf.test i).weaken_collar_subset hWQ hcol
      have hzr : z ∈ ((Tf.test i).geometry.room sign r.band).domain := hband ▸ hcol.1
      change logPlusNorm ((polyOutNormalization A evalMap p R ι
        (Tf.weaken (polyOverlay_refines_right A evalMap p hPO) rfl)
        (fun t => polyEvalOfBase A evalMap p hPO (Ev t)) i sign r hr).jet word z) ≤ _
      rw [polyOutNormalization_jet_eq_base A evalMap p hPO Tf Ev i sign r hr
        (B.normalization i sign r hr) word hzr]
      have hV : 0 < V :=
        Hilbert16.ExponentialMonomial.joinCost_pos_of_room (Tf.test i) sign j j hcol.1
      have hX0 : 0 ≤ X := add_nonneg (mul_nonneg hη hV.le) hc
      refine (hCur r hr hband word (hWQ.2.2.1 hw) hcol).trans ?_
      have hA := habsorb X hX0
      dsimp only [X] at hA
      have hR : kappa * (eta * V + c) + cout =
          (kappa * eta) * V + (kappa * c + cout) := by
        dsimp only [V]; ring
      have :
          w * (((Tf.test i).geometry.determination sign j).scale j z).re + eta * V + c ≤
          w * (((Tf.test i).geometry.determination sign j).scale j z).re +
            (kappa * eta) * V + (kappa * c + cout) := by
        linarith
      exact this
    · intro r hr hlt word hw hzr
      have hzr := (Tf.test i).weaken_domain_subset hWQ hzr
      change logPlusNorm ((polyOutNormalization A evalMap p R ι
        (Tf.weaken (polyOverlay_refines_right A evalMap p hPO) rfl)
        (fun t => polyEvalOfBase A evalMap p hPO (Ev t)) i sign r hr).jet word z) ≤ _
      rw [polyOutNormalization_jet_eq_base A evalMap p hPO Tf Ev i sign r hr
        (B.normalization i sign r hr) word hzr]
      have hV : 0 < V :=
        Hilbert16.ExponentialMonomial.joinCost_pos_of_room (Tf.test i) sign r.band j hzr
      have hX0 : 0 ≤ X := add_nonneg (mul_nonneg hη hV.le) hc
      exact (hLater r hr hlt word (hWQ.2.2.1 hw) hzr).trans
        ((habsorb X hX0).trans (le_of_eq hrest))
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign' l α hjl hα word hw hzl hd
        have hzOut := hzl
        have hzl := (Tf.test i).weaken_domain_subset hWQ hzl
        have hV : 0 < V :=
          Hilbert16.ExponentialMonomial.joinCost_pos_of_room (Tf.test i) sign' l j hzl
        have hX0 : 0 ≤ X := add_nonneg (mul_nonneg hη hV.le) hc
        let Y : ℝ := X + ∑ e : Fin s, (ki e * X + di e)
        have hY0 : 0 ≤ Y :=
          add_nonneg hX0 (Finset.sum_nonneg fun e _ =>
            add_nonneg (mul_nonneg (hki e) hX0) (hdi e))
        have hIn : ∀ e : Fin s, p.UsesInput e → ∀ β : Space l.val,
            β ∈ polyRawSourcePrefixes A sign' p l.castSucc α →
            ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist word →
            logPlusNorm ((((evalMap e).evaluateOverlay ((Pprep.source e).trans hPO) (Ev i)).raw
              sign' ⟨l.castSucc, β⟩).jet u z) ≤ Y := by
          intro e _ β hβ u hu
          have hJi := hjoinI e eta c hη hc w i sign j z hJ
          have hbound := hJi.2.2.1 sign' l β hjl
            (polyOperandDemand S p (R := R) (T := (Tf.test i).weaken hWQ) hα β hβ) u (hQ hw u hu) hzOut
            (polyEvalOfBase_factor A evalMap p hPO (Ev i) (sign := sign')
              (j := l) (α := α) e β hβ hd)
          refine ((hbound.trans (le_of_eq ?_)).trans (Finset.single_le_sum
            (f := fun e : Fin s => ki e * X + di e)
            (fun e _ => add_nonneg (mul_nonneg (hki e) hX0) (hdi e))
            (Finset.mem_univ e))).trans (le_add_of_nonneg_left hX0)
          simp only [ControlledPacketTests.weaken, PacketTest.weaken]
          refine Eq.trans (b := (ki e * eta) * V + (ki e * c + di e)) ?_ ?_
          · rfl
          · dsimp only [X, V]; ring
        have hpoly := polyOutputLogOfInput A evalMap p hPO (Ev i) Y hY0 sign' l α hα.requestedMainLabel word
          O.derivatives (hWQ.2.2.1 hw) z hzl hd hIn
        have hpoly' : logPlusNorm (((polyEvalOfBase A evalMap p hPO (Ev i)).raw
            sign' ⟨l.castSucc, α⟩).jet word z) ≤ c1 * Y + c0 := by
          simpa only [Y, c1, c0, Nf, Ns] using hpoly
        exact (hpoly'.trans (hpolyLe X hX0)).trans (le_of_eq hrest)
      · intro sign' l α node hjl hreq word hw hzl demand hd
        have hzl := (Tf.test i).weaken_domain_subset hWQ hzl
        obtain ⟨v, hv, rest⟩ := PacketTest.backgroundDemandAt_mono
          ((Tf.test i).ownerRegion_weaken_subset hWQ) demand
        have hV : 0 < V :=
          Hilbert16.ExponentialMonomial.joinCost_pos_of_room (Tf.test i) sign' l j hzl
        have hX0 : 0 ≤ X := add_nonneg (mul_nonneg hη hV.le) hc
        exact (hJF.2.1 sign' l α node hjl (RequestedBackgroundLabel.mono hWQ hreq) word
          (hWQ.2.2.1 hw) hzl ⟨v, hWQ.2.2.2.1 v hv, rest⟩ hd).trans ((habsorb X hX0).trans (le_of_eq hrest))
      · intro sign' l node hjl word hw hzl
        have hzl := (Tf.test i).weaken_domain_subset hWQ hzl
        have hV : 0 < V :=
          Hilbert16.ExponentialMonomial.joinCost_pos_of_room (Tf.test i) sign' l j hzl
        have hX0 : 0 ≤ X := add_nonneg (mul_nonneg hη hV.le) hc
        exact (hJF.2.2.1 sign' l node hjl word (hWQ.2.2.1 hw) hzl).trans
          ((habsorb X hX0).trans (le_of_eq hrest))
      · intro sign' l l' hjl hll hzl
        have hzl := (Tf.test i).weaken_domain_subset hWQ hzl
        have hV : 0 < V :=
          Hilbert16.ExponentialMonomial.joinCost_pos_of_room (Tf.test i) sign' l j hzl
        have hX0 : 0 ≤ X := add_nonneg (mul_nonneg hη hV.le) hc
        exact (hJF.2.2.2 sign' l l' hjl hll hzl).trans
          ((habsorb X hX0).trans (le_of_eq hrest))

end Hilbert16.PacketCalculus
