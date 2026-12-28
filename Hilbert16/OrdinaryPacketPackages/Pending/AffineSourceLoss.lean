import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

local notation "Slot" => ComplexDerivativeSlot (n + k)

private theorem pullControlled_threshold :
    (pullControlled b c L A).threshold = A.threshold := rfl

private theorem pullUniformBounds_comparisons (U : UniformPacketBounds A E) :
    (pullUniformBounds b c L U).threshold.comparisons =
      U.threshold.comparisons ++
        (List.finRange m).map fun j => (RateExpression.logarithm j, logFloor A) := rfl

/-- Move the coefficient logarithm from an expanded jet into the additive constant. -/
private theorem expand_numerical_jet (J : List Slot → ℂ → ℂ)
    {word : List Slot} (hw : word ∈ (pullRequest b c L R).derivatives) (z : ℂ)
    {a Kold K : ℝ} (hX : 0 ≤ a + Kold)
    (hK : Kold + Real.log (coeffBound L (pullRequest b c L R).derivatives) = K)
    (hJ : ∀ σ : Fin word.length → Slot, wordCoeff L word (List.ofFn σ) ≠ 0 →
      logPlusNorm (J (List.ofFn σ) z) ≤ a + Kold) :
    logPlusNorm (expandJet L J word z) ≤ a + K :=
  le_of_le_of_eq
    (logPlusNorm_expandJet_le_loss' (W := (pullRequest b c L R).derivatives) L J hw z hX hJ)
    (congrArg (fun t => a + t) hK)

/-- The join cost of any band is nonnegative at an active point. -/
private theorem active_joinCost_nonneg
    {U : UniformPacketBounds (pullControlled b c L A) (fun i => pullEvaluation b c L (E i))}
    (s : PacketSourceIndex U) {z : ℂ} (hz : z ∈ s.active) (j : Fin m) :
    0 ≤ ((pullControlled b c L A).test s.member).path.joinCost j z.re := by
  have hstart :
      (((pullControlled b c L A).test s.member).geometry.room s.sign s.band).start < z.re :=
    (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz).1
  have hlog := ((pullControlled b c L A).test s.member).geometry.reference_positive
    s.sign s.band j z.re hstart
  have hrate := (((pullControlled b c L A).test s.member).geometry.real_rate_bounds
    s.sign s.band j z.re hstart).1
  have hrate_pos : 0 < ((pullControlled b c L A).test s.member).path.rate j z.re :=
    lt_of_lt_of_le (div_pos (lt_trans zero_lt_one hlog)
      ((pullControlled b c L A).test s.member).geometry.constant_positive) hrate
  exact (div_pos (Real.exp_pos _) hrate_pos).le

private theorem pull_numerical_bounds (DB : DifferentiatedPacketBounds A E)
    {epsilon Kold K : ℝ} {H : RateThreshold m} (hε : 0 < epsilon) (hKnn : 0 ≤ Kold)
    (hK : Kold + Real.log (coeffBound L (pullRequest b c L R).derivatives) = K)
    (Bold : NumericalSourceLossBounds A E DB.toUniformPacketBounds DB.fixedSourceLossData
      epsilon Kold H) :
    NumericalSourceLossBounds (pullControlled b c L A) (fun i => pullEvaluation b c L (E i))
      (pullUniformBounds b c L DB.toUniformPacketBounds) (pullFixedSourceLossData b c L DB)
      epsilon K H := by
  have hδ : 0 ≤ Real.log (coeffBound L (pullRequest b c L R).derivatives) :=
    Real.log_nonneg (one_le_coeffBound L _)
  refine
    { cost_large := fun s z hz hready =>
        Bold.cost_large (oldIndex b c L s) z (oldIndex_active b c L s hz) hready
      cutoff_raw_loss := by
        intro s hjoin sign α word hw z hz hready hdemand hdom
        have hX : 0 ≤ epsilon * s.term.cost z + Kold :=
          add_nonneg (mul_nonneg hε.le (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le) hKnn
        exact expand_numerical_jet b c L ((E s.member).raw sign α).jet hw z hX hK fun σ hσ =>
          Bold.cutoff_raw_loss (oldIndex b c L s) ((oldIndex_joinIndex b c L s).symm.trans hjoin)
            sign α _ (mem_derivatives_of_pull b c L hw hσ) z (oldIndex_active b c L s hz)
            hready hdemand hdom
      cutoff_background_raw_loss := by
        intro s hjoin sign j α l hl word hw z hz hready hdemand hdom
        have hX : 0 ≤ epsilon * s.term.cost z + Kold :=
          add_nonneg (mul_nonneg hε.le (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le) hKnn
        exact expand_numerical_jet b c L ((E s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet
          hw z hX hK fun σ hσ =>
          Bold.cutoff_background_raw_loss (oldIndex b c L s)
            ((oldIndex_joinIndex b c L s).symm.trans hjoin) sign j α l hl _
            (mem_derivatives_of_pull b c L hw hσ) z (oldIndex_active b c L s hz) hready hdemand hdom
      cutoff_background_loss := by
        intro s hjoin l word hw z hz hready
        have hX : 0 ≤ epsilon * s.term.cost z + Kold :=
          add_nonneg (mul_nonneg hε.le (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le) hKnn
        exact expand_numerical_jet b c L ((E s.member).background s.sign s.band l).jet hw z hX hK
          fun σ hσ =>
          Bold.cutoff_background_loss (oldIndex b c L s)
            ((oldIndex_joinIndex b c L s).symm.trans hjoin) l _
            (mem_derivatives_of_pull b c L hw hσ) z (oldIndex_active b c L s hz) hready
      cutoff_rule_loss := by
        intro s rule node _ _ _ cos _ hs word hw z hz hready
        have hm := oldIndex_mechanism b c L s
        rw [hs] at hm
        revert hm
        generalize hμ : (oldIndex b c L s).term.mechanism = μ
        intro hm
        cases μ with
        | cutoff rule' node' hr' hd' hl' cos' hc' =>
          simp only [newMechanism] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          have hX : 0 ≤ epsilon * s.term.cost z + Kold :=
            add_nonneg (mul_nonneg hε.le (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le) hKnn
          exact expand_numerical_jet b c L ((E s.member).cutoff rule).jet hw z hX hK fun σ hσ =>
            Bold.cutoff_rule_loss (oldIndex b c L s) rule node hr' hd' hl' cos hc' hμ _
              (mem_derivatives_of_pull b c L hw hσ) z (oldIndex_active b c L s hz) hready
        | join _ _ => cases hm
      cutoff_normalization_loss := by
        intro s hjoin r hr hband word hw z hz hready
        have hX : 0 ≤ epsilon * s.term.cost z + Kold :=
          add_nonneg (mul_nonneg hε.le (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le) hKnn
        exact expand_numerical_jet b c L ((DB.normalization s.member s.sign r hr).jet) hw z hX hK
          fun σ hσ =>
          Bold.cutoff_normalization_loss (oldIndex b c L s)
            ((oldIndex_joinIndex b c L s).symm.trans hjoin) r hr hband _
            (mem_derivatives_of_pull b c L hw hσ) z (oldIndex_active b c L s hz) hready
      cutoff_scale_loss := by
        intro s hjoin sign j l hjl z hz hready hroom
        have h1 := Bold.cutoff_scale_loss (oldIndex b c L s)
          ((oldIndex_joinIndex b c L s).symm.trans hjoin) sign j l hjl z
          (oldIndex_active b c L s hz) hready hroom
        have hle : epsilon * (oldIndex b c L s).term.cost z + Kold ≤
            epsilon * s.term.cost z + K := by
          rw [oldIndex_cost b c L s]
          linarith [hK, hδ]
        exact h1.trans hle
      join_normalization_loss := by
        intro s j hjoin r hr hband word hw z hz hready hcol
        have hs' := (oldIndex_joinIndex b c L s).symm.trans hjoin
        have hword := Bold.join_normalization_loss (oldIndex b c L s) j hs' r hr hband
          (oldIndex b c L s).word (oldIndex b c L s).word_requested z
          (oldIndex_active b c L s hz) hready hcol
        exact expand_numerical_jet b c L ((DB.normalization s.member s.sign r hr).jet) hw z
          ((logPlusNorm_nonneg _).trans hword) hK fun σ hσ =>
          Bold.join_normalization_loss (oldIndex b c L s) j hs' r hr hband _
            (mem_derivatives_of_pull b c L hw hσ) z (oldIndex_active b c L s hz) hready hcol
      later_join_normalization_loss := by
        intro s j hjoin r hr hlt word hw z hz hready hdom
        have hs' := (oldIndex_joinIndex b c L s).symm.trans hjoin
        have hword := Bold.later_join_normalization_loss (oldIndex b c L s) j hs' r hr hlt
          (oldIndex b c L s).word (oldIndex b c L s).word_requested z
          (oldIndex_active b c L s hz) hready hdom
        exact expand_numerical_jet b c L ((DB.normalization s.member s.sign r hr).jet) hw z
          ((logPlusNorm_nonneg _).trans hword) hK fun σ hσ =>
          Bold.later_join_normalization_loss (oldIndex b c L s) j hs' r hr hlt _
            (mem_derivatives_of_pull b c L hw hσ) z (oldIndex_active b c L s hz) hready hdom
      join_factor_loss := by
        intro s j hjoin z hz hready
        have hV : 0 ≤ epsilon *
            ((pullControlled b c L A).test s.member).path.joinCost j z.re + Kold :=
          add_nonneg (mul_nonneg hε.le (active_joinCost_nonneg b c L s hz j)) hKnn
        have hfac := Bold.join_factor_loss (oldIndex b c L s) j
          ((oldIndex_joinIndex b c L s).symm.trans hjoin) z (oldIndex_active b c L s hz) hready
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro sign l α hjl hα word hw hzroom hzdom
          exact expand_numerical_jet b c L ((E s.member).raw sign ⟨l.castSucc, α⟩).jet hw z hV hK
            fun σ hσ =>
            hfac.1 sign l α hjl hα _ (mem_derivatives_of_pull b c L hw hσ) hzroom hzdom
        · intro sign l α l' hjl hl word hw hzroom hdemand hzdom
          exact expand_numerical_jet b c L
            ((E s.member).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet hw z hV hK fun σ hσ =>
            hfac.2.1 sign l α l' hjl hl _ (mem_derivatives_of_pull b c L hw hσ) hzroom hdemand hzdom
        · intro sign l l' hjl word hw hzroom
          exact expand_numerical_jet b c L ((E s.member).background sign l l').jet hw z hV hK
            fun σ hσ =>
            hfac.2.2.1 sign l l' hjl _ (mem_derivatives_of_pull b c L hw hσ) hzroom
        · intro sign l l' hjl hll hzroom
          have hle : epsilon * (A.test (oldIndex b c L s).member).path.joinCost j z.re + Kold ≤
              epsilon * ((pullControlled b c L A).test s.member).path.joinCost j z.re + K := by
            have hm : (oldIndex b c L s).member = s.member := rfl
            have hp : ((pullControlled b c L A).test s.member).path =
                (A.test s.member).path := rfl
            rw [hm, hp]
            linarith [hK, hδ]
          exact (hfac.2.2.2 sign l l' hjl hll hzroom).trans hle }

/-- Numerical losses of the pulled sources with fixed normalization and
join data. Source: 04-calculus.tex:407–452. -/
/- Proof sketch. At each epsilon add log (coeffBound L pulledWords) to the
old K0; keep H0. At later K/H use the old event at K minus that logarithm.
The pulled threshold contains the old one; paths and family comparisons agree.
Transport all ten fields along oldIndex, including cost_large and H readiness.
Use the existing expanded-jet bound and actual old-word certificates for
nonnegativity; retain all join-factor clauses, scales and containing rooms. -/
theorem pullSourceLossEvent (DB : DifferentiatedPacketBounds A E) :
    FixedSourceLossEvent (pullControlled b c L A) (fun i => pullEvaluation b c L (E i))
      (pullUniformBounds b c L DB.toUniformPacketBounds) (pullFixedSourceLossData b c L DB) := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hallowed, htail⟩ := DB.sourceLossEvent epsilon hε
  let δ : ℝ := Real.log (coeffBound L (pullRequest b c L R).derivatives)
  have hδ : 0 ≤ δ := Real.log_nonneg (one_le_coeffBound L _)
  refine ⟨K₀ + δ, H₀, ?_, ?_⟩
  · simpa only [pullControlled_threshold] using hallowed
  · intro K H hK hH
    have hge : K₀ ≤ K - δ := by linarith
    obtain ⟨hnn, hrest⟩ := htail (K - δ) H hge hH
    refine ⟨by linarith, ?_⟩
    intro hcmp
    rw [pullUniformBounds_comparisons b c L DB.toUniformPacketBounds] at hcmp
    have hcmpOld : ∀ e ∈ DB.toUniformPacketBounds.threshold.comparisons, e ∈ H.comparisons :=
      fun e he => hcmp e (List.mem_append_left _ he)
    exact pull_numerical_bounds b c L DB hε hnn (sub_add_cancel K δ) (hrest hcmpOld)

end Hilbert16.OrdinaryPacketPackages
