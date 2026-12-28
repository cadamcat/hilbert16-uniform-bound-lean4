import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
/-! # The loss of the other tail at a retained source

Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S W : PacketRequest m n k b}
  {V V' : PacketAtlas Tag F n b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {L : ∀ i, TailEvalOn R V (E i)} {M : ∀ i, TailEvalOn S V' (E i)}
  {B : DifferentiatedPacketBounds A E}

/-- A retained term has the same join index as its source.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
private theorem retained_join_index {i j : Fin m} {a : SourceMechanism C i}
    {b' : SourceMechanism C j} (h : j = i) (h' : HEq a b') :
    a.joinIndex = b'.joinIndex := by
  subst j
  rw [eq_of_heq h']

/-- The factor left over in a product is from a later band than a join
supporting the differentiated factor. Source: 04-calculus.tex:417–429. -/
private theorem retained_join_lt {j p : Fin m} {a : SourceMechanism C j}
    (h : a.joinIndex = some p) : p < j := by
  cases a with
  | cutoff => cases h
  | join q hq =>
    have : q = p := Option.some.inj h
    exact this ▸ hq

/-- Absorb the competing jet's loss into the reserved part of this source cost.
Source: 04-calculus.tex:407–429. -/
private theorem retained_multiplier_budget {f δ l p p' k s u : ℝ}
    (hf : 0 ≤ f) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hkeep : k < 1)
    (hlevel : f * δ ≤ (1 - k) * p * l)
    (hprec : p ≤ p') (hu : 0 ≤ u) (hs : l * s ≤ u) :
    f * (δ * s) ≤ (1 - k) * p' * u := by
  have hk := sub_nonneg.mpr hkeep.le
  by_cases hn : 0 ≤ s
  · calc
      _ = f * δ * s := (mul_assoc ..).symm
      _ ≤ (1 - k) * p * l * s := mul_le_mul_of_nonneg_right hlevel hn
      _ = (1 - k) * p * (l * s) := mul_assoc ..
      _ ≤ (1 - k) * p * u := mul_le_mul_of_nonneg_left hs (mul_nonneg hk hp)
      _ ≤ (1 - k) * p' * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprec hk) hu
  · exact (mul_nonpos_of_nonneg_of_nonpos hf
      (mul_nonpos_of_nonneg_of_nonpos hδ (le_of_not_ge hn))).trans
      (mul_nonneg (mul_nonneg hk (hp.trans hprec)) hu)

/-- At the active points of a retained source the same packet supplies
the numerical loss estimates for its competing jet. The two tails are
evaluated on their own admitted regions on this test.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
theorem TailSourceFactorOutput.multiplier_bounds
    {X : TailLabelBoundsOn R V A E B L} {θ : ℝ} (origin : TailSourceFactorOutput B X θ)
    (Y : TailLabelBoundsOn S V' A E B M) {keep : ℝ} (hk : keep < 1) :
    ∃ K : ℝ, ∃ G : RateThreshold m, 0 ≤ K ∧
      (∀ e ∈ G.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j α ha word hw dir (q : Fin (X.sources i sign j α ha word hw dir).count)
        β, ∀ w ∈ S.derivatives, ∀ D : Set ℂ,
        D ⊆ ((A.test i).onTail R (L i).room).mainRegion R X.threshold sign j α →
        D ⊆ ((A.test i).onTail S (M i).room).mainRegion S Y.threshold sign j β →
        (∀ z ∈ D, G.Ready (A.test i).path z.re) →
        SourceMultiplierBound
          (sourceOnUse D ((X.sources i sign j α ha word hw dir).source q))
          (((M i).raw sign ⟨j.castSucc, β⟩).jet w) keep K := by
  let l := min X.sourcePrecision 1
  have hp := X.sourcePrecision_positive
  have hl : 0 < l := lt_min hp zero_lt_one
  have hf := Y.lossFactor_nonnegative
  let δ := (1 - keep) * X.sourcePrecision * l / (Y.lossFactor + 1)
  have hden : 0 < Y.lossFactor + 1 := by linarith
  have hδ : 0 < δ := div_pos (mul_pos (mul_pos (sub_pos.mpr hk) hp) hl) hden
  have hlevel : Y.lossFactor * δ ≤ (1 - keep) * X.sourcePrecision * l := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    rw [mul_comm]
    exact div_mul_cancel₀ _ hden.ne'
  obtain ⟨c, H, he, h⟩ := B.sourceLossEvent δ hδ
  let G : RateThreshold m := ⟨H.comparisons ++ B.threshold.comparisons⟩
  obtain ⟨hc, hG⟩ := h c G le_rfl (fun _ hx => List.mem_append_left _ hx)
  have hn := hG (fun _ hx => List.mem_append_right _ hx)
  refine ⟨Y.lossFactor * c + Y.lossOffset, G,
    add_nonneg (mul_nonneg hf hc) Y.lossOffset_nonnegative, ?_, ?_⟩
  · intro e he'
    exact (List.mem_append.mp he').elim (he e) (B.threshold_expressions e)
  intro i sign j α ha word hw dir q β w hw' D hX hY ready z hz hr active
  let s := (X.sources i sign j α ha word hw dir).source q
  obtain ⟨hzD, hv⟩ := sourceOnUse_active D s active
  have hact : z ∈ (X.sources i sign j α ha word hw dir).active q := ⟨hX hzD, hv⟩
  obtain ⟨a, hi, hsign, hj, hmech, hcost, _, _, hsub⟩ :=
    origin.sources_retained i sign j α ha word hw dir q
  have hjoint : s.mechanism.joinIndex = a.term.mechanism.joinIndex :=
    retained_join_index hj hmech
  have hready : G.Ready (A.test a.member).path z.re := by
    rw [hi]
    exact ready z hzD
  have hy := hY hzD
  have own := (A.test i).ownerRegion_onTail_subset (M i).room
  have demand := PacketTest.mainDemandAt_mono own hy.2
  have hdom := Y.coverage i sign ⟨j.castSucc, β⟩ z hy.1.2 demand
  have loss : logPlusNorm (((M i).raw sign ⟨j.castSucc, β⟩).jet w z) ≤
      Y.lossFactor * (δ * sourceLossScale s z + c) + Y.lossOffset := by
    cases hm : s.mechanism.joinIndex with
    | none =>
      have hcut := B.lossControlledAt_of_source hn a (hjoint.symm.trans hm) (hsub hact) hready
      have hlocal : B.LossControlledAt δ c i sign j z (s.cost z) := by
        simpa only [s, hi, hsign, hj, hcost] using hcut
      have hmem : z ∈ (M i).lossDomain sign ⟨j.castSucc, β⟩ :=
        TailEvalOn.mem_lossDomain (fun _ => own sign j .band hy.1.1) hdom
      simp only [sourceLossScale, hm]
      exact Y.losses δ c hδ.le hc i sign j z (s.cost z) hz hlocal.1 hlocal.2
        sign ⟨j.castSucc, β⟩ (Or.inl demand) w hw' hmem
    | some p =>
      have hj' := hn.join_factor_loss a p (hjoint.symm.trans hm) z (hsub hact) hready
      rw [hi] at hj'
      simp only [sourceLossScale, hm]
      exact Y.join_losses δ c hδ.le hc i p z hj' sign j β (retained_join_lt hm)
        demand w hw' hz hdom
  have bound := retained_multiplier_budget hf hδ.le hp.le hk hlevel
    (X.source_precision i sign j α ha word hw dir q) (s.cost_positive z hz hr hv).le
    (sourceLossScale_le s hl.le (min_le_right _ _)
      ((min_le_left _ _).trans (X.source_cost i sign j α ha word hw dir q)) hz hr hv)
  change _ ≤ (1 - keep) * s.precision * s.cost z + (Y.lossFactor * c + Y.lossOffset)
  rw [mul_add, add_assoc] at loss
  exact loss.trans (add_le_add bound le_rfl)

end Hilbert16.IndependentDerivatives
