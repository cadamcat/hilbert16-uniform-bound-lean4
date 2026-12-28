import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SumLabelBounds
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.SumLabelBounds
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-! # Retained factors of the literal sum source bounds

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem sumLabel_mem' {p : Fin m} {π : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (R : PacketRequest m n k b)
    {sign : Bool} {α : PacketLabel m}
    (hα : (sign, α) ∈ (tailRequested p π R).labels) :
    (sign, α) ∈ (tailRequested p π (summandRequest V₁ V₂ R)).labels := hα

/-- The selected sum takes the larger of the two join reserves.
Each contributing term belongs to its original summand with the
same cutoff evaluation and cost on the used region.
Source: 03-separation.tex:174–205 and 04-calculus.tex:245–313,407–453. -/
theorem sumLabelBoundsOfInputs_factor_output {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
    (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a))
    (hL : ∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a))
    (TB₁ : OwningSymbols.TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B L₁)
    (TB₂ : OwningSymbols.TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B L₂)
    (theta : ℝ) (h₁ : TailSourceFactorOutput B TB₁.toTailLabelBoundsOn theta)
    (h₂ : TailSourceFactorOutput B TB₂.toTailLabelBoundsOn theta) :
    TailSourceFactorOutput B (sumLabelBoundsOfInputs T₁ T₂ R A E B L₁ L₂ Ls hL TB₁ TB₂) theta := by
  let S := tailRequested p π R
  let Q := tailRequested p π (summandRequest T₁.atlas T₂.atlas R)
  have hl : S.labels ⊆ Q.labels := by
    rintro ⟨sign, α⟩ ha
    exact sumLabel_mem' R ha
  have hu : ∀ v ∈ S.domainUses, v ∈ Q.domainUses :=
    fun v hv => List.mem_append_left _ hv
  obtain ⟨r₁, hr₁, lt₁, join₁⟩ := h₁.reserve_dominates
  obtain ⟨r₂, hr₂, lt₂, join₂⟩ := h₂.reserve_dominates
  refine ⟨h₁.factor_nonnegative, le_min h₁.common_precision h₂.common_precision,
    ⟨max r₁ r₂, hr₁.trans (le_max_left _ _), max_lt lt₁ lt₂, ?_⟩, ?_⟩
  · intro i sign j α ha word hw direction q
    have ha' := tail_requested_inclusion hl hu ha
    refine Fin.addCases ?_ ?_ q
    · intro a
      dsimp only [sumLabelBoundsOfInputs, sumLabelBoundsData, TailSourcesOn.active,
        sumTailSourcesOfUses]
      rw [localSourcePair_left]
      intro l hj
      obtain ⟨v, hjoin, hi, hs, hb, active, pay⟩ :=
        join₁ i sign j α ha' word hw direction a l hj
      refine ⟨v, hjoin, hi, hs, hb, ?_, ?_⟩
      · intro z hz
        exact active ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he =>
          hz.1.1.2.2 e (List.mem_append_left _ (List.mem_append_left _ he))⟩,
          tail_demand_inclusion (T := (A.test i).onTail S (Ls i).room) hl hu hz.1.2⟩, hz.2⟩
      · let src := (TB₁.sources i sign j α ha' word hw direction).source a
        exact pay.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg src.precision_positive.le src.costLower_positive.le))
    · intro a
      dsimp only [sumLabelBoundsOfInputs, sumLabelBoundsData, TailSourcesOn.active,
        sumTailSourcesOfUses]
      rw [localSourcePair_right]
      intro l hj
      obtain ⟨v, hjoin, hi, hs, hb, active, pay⟩ :=
        join₂ i sign j α ha' word hw direction a l hj
      refine ⟨v, hjoin, hi, hs, hb, ?_, ?_⟩
      · intro z hz
        exact active ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he =>
          hz.1.1.2.2 e (List.mem_append_left _ (List.mem_append_right _ he))⟩,
          tail_demand_inclusion (T := (A.test i).onTail S (Ls i).room) hl hu hz.1.2⟩, hz.2⟩
      · let src := (TB₂.sources i sign j α ha' word hw direction).source a
        exact pay.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg src.precision_positive.le src.costLower_positive.le))
  · intro i sign j α ha word hw direction q
    have ha' := tail_requested_inclusion hl hu ha
    refine Fin.addCases ?_ ?_ q
    · intro a
      dsimp only [sumLabelBoundsOfInputs, sumLabelBoundsData, TailSourcesOn.active,
        sumTailSourcesOfUses]
      rw [localSourcePair_left]
      obtain ⟨v, hi, hs, hb, mech, cost, prec, lower, active⟩ :=
        h₁.sources_retained i sign j α ha' word hw direction a
      refine ⟨v, hi, hs, hb, mech, cost, prec, lower, ?_⟩
      intro z hz
      exact active ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he =>
        hz.1.1.2.2 e (List.mem_append_left _ (List.mem_append_left _ he))⟩,
        tail_demand_inclusion (T := (A.test i).onTail S (Ls i).room) hl hu hz.1.2⟩, hz.2⟩
    · intro a
      dsimp only [sumLabelBoundsOfInputs, sumLabelBoundsData, TailSourcesOn.active,
        sumTailSourcesOfUses]
      rw [localSourcePair_right]
      obtain ⟨v, hi, hs, hb, mech, cost, prec, lower, active⟩ :=
        h₂.sources_retained i sign j α ha' word hw direction a
      refine ⟨v, hi, hs, hb, mech, cost, prec, lower, ?_⟩
      intro z hz
      exact active ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he =>
        hz.1.1.2.2 e (List.mem_append_left _ (List.mem_append_right _ he))⟩,
        tail_demand_inclusion (T := (A.test i).onTail S (Ls i).room) hl hu hz.1.2⟩, hz.2⟩

end Hilbert16.IndependentDerivatives
