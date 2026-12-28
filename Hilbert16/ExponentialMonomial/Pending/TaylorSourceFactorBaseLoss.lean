import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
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
import Hilbert16.ExponentialMonomial.BackgroundBound
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.CurrentRoomInputValues
import Hilbert16.ExponentialMonomial.Pending.SourceFactorEnvelopeBound
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceAtomJets
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceControl
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.SourceFactorEnvelope
import Hilbert16.ExponentialMonomial.SourceFormulaControl
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual Taylor source coefficients on original base active sets -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- At a cutoff source, use the supplied numerical factor and scale bounds.
At a join source its node is earlier than the current band, so the same
numerical join-factor bound applies. Convert the join cost to the source cost
using cost_comparison and B.sourcePrecision. The Taylor control gives an
affine coefficient bound whose two constants precede every numerical level,
member, source, point and room.
Source: 03-separation.tex:174–205; 04-calculus.tex:95–109,315–367,407–452. -/
theorem sourceTaylorFactor_baseLoss {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E)
    (sign : Bool) (band : Fin m) (terms : List (TaylorTerm m band.val)) (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ K' : ℝ, 0 ≤ K' ∧
      ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ H : RateThreshold m,
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c H →
      ∀ (s : PacketSourceIndex B.toUniformPacketBounds), s.sign = sign → s.band = band →
      ∀ (S : TaylorRoom C sign band terms) (V : TaylorSourceRealization S),
      S.room.lift = (E s.member).lift sign band →
      ∀ (word : List (ComplexDerivativeSlot (n + k))), word.length ≤ N →
      word ∈ Q.derivatives →
      (∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
        RequestedSourceObject Q sign band a) →
      ∀ q ∈ formulaSourceExpansion (sourceTaylorSeriesFormula C sign band terms) word,
      ∀ (z : ℂ), z ∈ s.active → H.Ready (A.test s.member).path z.re →
      (∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms, (A.test s.member).SourceDemandAt a z) →
      (A.test s.member).input z ∈ S.domain →
        logPlusNorm (q.factor.eval V.valuation ((A.test s.member).input z)) ≤
          K * (eta * s.term.cost z + c) + K' := by
  obtain ⟨Kc, hKc, hcontrol⟩ :=
    sourceTaylorSeriesFormula_control C sign band terms N
  obtain ⟨Kf, hKf, hfactor⟩ :=
    sourceFactor_logBound_of_envelope (sourceTaylorSeriesFormula C sign band terms) N
  let M : ℝ := (Q.taylorOrder + 2 : ℝ) * A.commonBound *
    (1 + A.commonBound ^ 2) ^ (Q.taylorOrder + 1)
  let D : ℝ := max 1 (B.sourcePrecision⁻¹)
  let C0 : ℝ := Kf * (Kc * (M + 1) + 1)
  let K0 : ℝ := 2 * Kf * Kc * D
  refine ⟨max 1 K0, le_max_left _ _, max 0 C0, le_max_left _ _, ?_⟩
  intro eta c heta hc H hB s hsSign hsBand S V hlift word hword hwordReq hrequested q hq z hz hH used hS
  subst sign
  subst band
  let T := A.test s.member
  let x := T.input z
  have hActive : z ∈ s.active := hz
  have hzRoom := hz.1.1.1.1
  have hready := hz.1.1.2.2
  have hvalue := hz.2
  have hcostPos : 0 < s.term.cost z := s.term.cost_positive z hzRoom hready hvalue
  have hcostNonneg : 0 ≤ s.term.cost z := hcostPos.le
  have hlossNonneg : 0 ≤ eta := heta
  have hlossTerm : 0 ≤ eta * s.term.cost z :=
    mul_nonneg hlossNonneg hcostNonneg
  have hDnonneg : 0 ≤ D := le_trans (by norm_num) (le_max_left _ _)
  have hDone : 1 ≤ D := le_max_left _ _
  have hDinv : B.sourcePrecision⁻¹ ≤ D := le_max_right _ _
  have hprecD : 1 ≤ B.sourcePrecision * D := by
    calc
      1 = B.sourcePrecision * B.sourcePrecision⁻¹ := by
        exact (mul_inv_cancel₀ B.sourcePrecision_positive.ne').symm
      _ ≤ B.sourcePrecision * D :=
        mul_le_mul_of_nonneg_left hDinv B.sourcePrecision_positive.le
  let g : ℝ := D * (eta * s.term.cost z) + c
  have hgNonneg : 0 ≤ g :=
    add_nonneg (mul_nonneg hDnonneg hlossTerm) hc
  have hcutBound : eta * s.term.cost z + c ≤ g := by
    dsimp [g]
    have hmul := mul_le_mul_of_nonneg_right hDone hlossTerm
    nlinarith
  have hjoinLossBound (node : Fin m) (hearlier : node < s.band)
      (hmech : s.term.mechanism = SourceMechanism.join node hearlier) :
      eta * (A.test s.member).path.joinCost node z.re +
          c ≤ g := by
    have hcostLower : B.sourcePrecision ≤ s.term.costLower :=
      B.source_cost_lower s.member s.sign s.band s.atom s.requested s.word
        s.word_requested s.direction s.index
    have hstart : (T.geometry.room s.sign s.band).start < z.re := hzRoom.1
    have hlog := T.geometry.reference_positive s.sign s.band node z.re hstart
    have hrate := (T.geometry.real_rate_bounds s.sign s.band node z.re hstart).1
    have hratePos : 0 < T.path.rate node z.re :=
      lt_of_lt_of_le (div_pos (lt_trans zero_lt_one hlog) T.geometry.constant_positive) hrate
    have hjoinPos : 0 < T.path.joinCost node z.re :=
      div_pos (Real.exp_pos _) hratePos
    have hcostCompare := s.term.cost_comparison z hzRoom hready hvalue
    have hjoinCost : s.term.costLower *
        (A.test s.member).path.joinCost node z.re ≤ s.term.cost z := by
      simpa [hmech, SourceMechanism.baseline] using hcostCompare
    have hprecisionCost : B.sourcePrecision *
        (A.test s.member).path.joinCost node z.re ≤ s.term.cost z :=
      (mul_le_mul_of_nonneg_right hcostLower hjoinPos.le).trans hjoinCost
    have hscaledLoss : eta *
        (A.test s.member).path.joinCost node z.re ≤
          D * (eta * s.term.cost z) := by
      have hleft : eta *
          (A.test s.member).path.joinCost node z.re ≤
            (B.sourcePrecision * D) *
              (eta * (A.test s.member).path.joinCost node z.re) := by
        calc
          _ = 1 * (eta *
              (A.test s.member).path.joinCost node z.re) := by ring
          _ ≤ (B.sourcePrecision * D) *
              (eta * (A.test s.member).path.joinCost node z.re) :=
            mul_le_mul_of_nonneg_right hprecD
              (mul_nonneg hlossNonneg hjoinPos.le)
      have hmiddle : B.sourcePrecision *
          (eta * (A.test s.member).path.joinCost node z.re) ≤
            eta * s.term.cost z := by
        calc
          _ = eta *
              (B.sourcePrecision * (A.test s.member).path.joinCost node z.re) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hprecisionCost hlossNonneg
      calc
        _ ≤ (B.sourcePrecision * D) *
            (eta * (A.test s.member).path.joinCost node z.re) := hleft
        _ = D * (B.sourcePrecision *
            (eta * (A.test s.member).path.joinCost node z.re)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmiddle hDnonneg
    have hadd := add_le_add_right hscaledLoss c
    simpa [g] using hadd
  have hscope := sourceTaylorSeriesFormula_scope C s.sign s.band terms
  have hAtomDomain : ∀ a ∈ (sourceTaylorSeriesFormula C s.sign s.band terms).atoms,
      z ∈ a.domain (E s.member) := by
    intro a ha
    exact (B.sources s.member s.sign s.band a (hrequested a ha) word hwordReq
      DefectDirection.path).atom_domain ⟨hz.1.1, used a ha⟩
  have hSroom : x ∈ S.room.domain := ((S.mem_domain x).mp hS).1
  have hinputValues := currentRoom_inputValues (E s.member) s.sign s.band S.room hlift hzRoom hSroom
  have hAtomJets := taylorSourceRealization_atomJets (E s.member) S V hlift hAtomDomain hS
  have hJetBound : ∀ a ∈ (sourceTaylorSeriesFormula C s.sign s.band terms).atoms,
      formulaSubJetLogBound (.atom a) V.valuation x word g := by
    intro a ha u hu
    change logPlusNorm (complexIndependentJet u (V.valuation a) x) ≤ g
    rw [hAtomJets a ha u]
    have huReq : u ∈ Q.derivatives := Q.derivatives_sublist word hwordReq u hu
    have hdom : z ∈ a.domain (E s.member) := hAtomDomain a ha
    cases hscope.2 a ha with
    | inl hbackground =>
        rcases hbackground with ⟨l, rfl⟩
        cases hm : s.term.mechanism with
        | cutoff c node hnode hdep hchild cosine hlater =>
            have hnone : s.term.mechanism.joinIndex = none := by rw [hm]; rfl
            have hcontrolled := B.lossControlledAt_of_source hB s hnone hActive hH
            have hbound := hcontrolled.1.2.2.1 l u huReq
            exact hbound.trans hcutBound
        | join node hearlier =>
            have hindex : s.term.mechanism.joinIndex = some node := by
              rw [hm]
              rfl
            have hcontrolled := hB.join_factor_loss s node hindex z hActive hH
            change JoinFactorsBoundedAt A E s.member node z
              (eta * (A.test s.member).path.joinCost node z.re +
                c) at hcontrolled
            have hjoinbound := hjoinLossBound node hearlier hm
            have hbound := hcontrolled.2.2.1 s.sign s.band l hearlier u huReq hzRoom
            exact hbound.trans hjoinbound
    | inr hfactorScope =>
        have read := used a ha
        rcases hfactorScope with ⟨l, α, hfactor, rfl⟩
        have hlabel : RequestedBackgroundLabel Q s.sign s.band α l := by
          rcases hrequested (.backgroundRaw l s.sign ⟨s.band.castSucc, α⟩) ha with
            hraw | hbackground | hrawBackground
          · rcases hraw with ⟨β, hEq, _⟩
            cases hEq
          · rcases hbackground with ⟨j, hEq⟩
            cases hEq
          · rcases hrawBackground with ⟨l', β, hEq, hreq⟩
            cases hEq
            exact hreq
        cases hm : s.term.mechanism with
        | cutoff c node hnode hdep hchild cosine hlater =>
            have hnone : s.term.mechanism.joinIndex = none := by rw [hm]; rfl
            have hcontrolled := B.lossControlledAt_of_source hB s hnone hActive hH
            have hbound := hcontrolled.1.2.1 s.sign s.band α l hlabel u huReq read hdom
            exact hbound.trans hcutBound
        | join node hearlier =>
            have hindex : s.term.mechanism.joinIndex = some node := by
              rw [hm]
              rfl
            have hcontrolled := hB.join_factor_loss s node hindex z hActive hH
            change JoinFactorsBoundedAt A E s.member node z
              (eta * (A.test s.member).path.joinCost node z.re +
                c) at hcontrolled
            have hjoinBound := hjoinLossBound node hearlier hm
            have hbound := hcontrolled.2.1 s.sign s.band α l hearlier hlabel u huReq
              hzRoom read hdom
            exact hbound.trans hjoinBound
  have hscalesBound : ∀ l : Fin m, s.band ≤ l →
      |((T.geometry.determination s.sign s.band).scale l z).re| +
        logPlusNorm ((T.geometry.determination s.sign s.band).scale l z) ≤ g := by
    intro l hbandl
    cases hm : s.term.mechanism with
    | cutoff c node hnode hdep hchild cosine hlater =>
        have hnone : s.term.mechanism.joinIndex = none := by rw [hm]; rfl
        have hcontrolled := B.lossControlledAt_of_source hB s hnone hActive hH
        have hbound := hcontrolled.2 s.sign s.band l hbandl hzRoom
        exact hbound.trans hcutBound
    | join node hearlier =>
        have hindex : s.term.mechanism.joinIndex = some node := by
          rw [hm]
          rfl
        have hcontrolled := hB.join_factor_loss s node hindex z hActive hH
        change JoinFactorsBoundedAt A E s.member node z
          (eta * (A.test s.member).path.joinCost node z.re +
            c) at hcontrolled
        have hjoinBound := hjoinLossBound node hearlier hm
        have hbound := hcontrolled.2.2.2 s.sign s.band l hearlier hbandl hzRoom
        have hbound' := hbound.trans hjoinBound
        exact hbound'
  have hscaleValues : ∀ l : Fin m, s.band ≤ l →
      |(S.room.scaleValue l x).re| + logPlusNorm (S.room.scaleValue l x) ≤ g := by
    intro l hl
    rw [hinputValues.1 l]
    exact hscalesBound l hl
  have hbackgroundValues : ∀ l : Fin m,
      ((C.background s.sign s.band l).value (S.room.background l) x).re ≤ M := by
    intro l
    rw [hinputValues.2 l]
    have hnorm := norm_band_background_le_room A s.member s.sign s.band l hzRoom
    exact (Complex.re_le_norm _).trans hnorm
  have hKcNonneg : 0 ≤ Kc := le_trans zero_le_one hKc
  have hMnonneg : 0 ≤ M := by
    have horder : (0 : ℝ) ≤ (Q.taylorOrder + 2 : ℝ) := by
      exact_mod_cast (Nat.zero_le (Q.taylorOrder + 2))
    have hbase : 0 ≤ 1 + A.commonBound ^ 2 := by positivity
    have hpower : 0 ≤ (1 + A.commonBound ^ 2) ^ (Q.taylorOrder + 1) :=
      pow_nonneg hbase _
    dsimp [M]
    exact mul_nonneg (mul_nonneg horder A.commonBound_positive.le) hpower
  have hformulaControl := hcontrol S V x hS word hword g g M
    hgNonneg hgNonneg hMnonneg hJetBound hbackgroundValues hscaleValues
  have hcontrolNonneg : 0 ≤ Kc * (g + g + M + 1) :=
    mul_nonneg hKcNonneg
      (add_nonneg (add_nonneg (add_nonneg hgNonneg hgNonneg) hMnonneg) zero_le_one)
  have hresult := hfactor word hword V.valuation x
    (Kc * (g + g + M + 1)) hcontrolNonneg hformulaControl.2 q hq
  let L : ℝ := eta * s.term.cost z
  have hLNonneg : 0 ≤ L := hlossTerm
  have hcore : Kf * (Kc * (g + g + M + 1) + 1) =
      K0 * L + (2 * Kf * Kc) * c + C0 := by
    dsimp [g, K0, C0, L]
    ring
  have hcoef : 2 * Kf * Kc ≤ K0 := by
    have hnonneg : 0 ≤ 2 * Kf * Kc := by positivity
    simpa [K0] using mul_le_mul_of_nonneg_left hDone hnonneg
  have hlinear : Kf * (Kc * (g + g + M + 1) + 1) ≤
      max 1 K0 * (L + c) + max 0 C0 := by
    rw [hcore]
    calc
      _ ≤ max 1 K0 * L + max 1 K0 * c + max 0 C0 :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hLNonneg)
            (mul_le_mul_of_nonneg_right (hcoef.trans (le_max_right _ _)) hc))
          (le_max_right _ _)
      _ = _ := by ring
  simpa [L] using hresult.trans hlinear

end Hilbert16.ExponentialMonomial
