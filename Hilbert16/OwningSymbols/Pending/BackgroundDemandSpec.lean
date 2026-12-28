import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-!
# Bookkeeping of the demand of a background tail

Source: 03-separation.tex:91–112; 04-calculus.tex:101–109,141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The demand facts recorded by a tail. -/
structure TailDemandSpec (p : Fin m) (π : Space p.val)
    (dm : PacketRequest m n k b → PacketRequest m n k b) : Prop where
  refines : ∀ R : PacketRequest m n k b, PrefixTailRequest p π R → R.Refines (dm R)
  tail : ∀ R : PacketRequest m n k b, PrefixTailRequest p π R → PrefixTailRequest p π (dm R)
  root : ∀ (R : PacketRequest m n k b) (sign : Bool), (sign, ⟨p.castSucc, π⟩) ∈ (dm R).labels
  guarded : ∀ R : PacketRequest m n k b, TailUsesGuarded R → TailUsesGuarded (dm R)
  loose : ∀ R : PacketRequest m n k b, RequestControlsLoose (dm R) R
  raiseSideWeight : ∀ (R : PacketRequest m n k b) (W : ℝ),
    dm (R.raiseSideWeight W) = (dm R).raiseSideWeight W
  growthExtension : ∀ L R : PacketRequest m n k b, L.GrowthExtension R →
    (dm L).GrowthExtension (dm R)

private lemma labelBackgroundUse_backgroundNode {l : Fin m} {x : Bool × PacketLabel m}
    {u : PacketDomainUse m} (h : labelBackgroundUse l x = some u) :
    u.backgroundNode = some l := by
  unfold labelBackgroundUse at h
  split at h
  · cases h
    rfl
  · contradiction

private lemma toBackground_backgroundNode {l : Fin m} {v : PacketDomainUse m} :
    (PacketDomainUse.toBackground l v).backgroundNode = some l :=
  rfl

private lemma transitionBackgroundUse_backgroundNode {l : Fin m} {t : TransitionRequest m} :
    (transitionBackgroundUse l t).backgroundNode = some l :=
  rfl

/-- The demand of a background tail has the recorded properties.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–109. -/
theorem backgroundDemand_spec (l p : Fin m) (π : Space p.val) :
    TailDemandSpec (n := n) (k := k) (b := b) p π (backgroundDemand l p π) where
  refines := by
    intro R _
    refine ⟨Finset.subset_union_left, Finset.Subset.refl _, Finset.Subset.refl _, ?_,
      le_rfl, fun _ => le_rfl, fun _ ht => ht, Finset.Subset.refl _,
      le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
    intro u hu
    exact (mem_backgroundDemand_uses l p π R u).mpr (Or.inl hu)
  tail := by
    intro R hR
    refine ⟨?_, ?_⟩
    · intro sign α hα
      rcases Finset.mem_union.mp hα with h | h
      · exact hR.1 sign α h
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact le_rfl
    · intro t ht
      exact hR.2 t ht
  root := fun R sign => tailRequested_root p π R sign
  guarded := by
    intro R hG u hu hnone
    simp only [mem_backgroundDemand_uses, backgroundGeneratedUses, List.mem_append, or_assoc] at hu
    rcases hu with hu | hu | hu | hu
    · exact hG u hu hnone
    · rw [List.mem_filterMap] at hu
      rcases hu with ⟨x, _, hx⟩
      have := labelBackgroundUse_backgroundNode hx
      rw [this] at hnone
      contradiction
    · rw [List.mem_map] at hu
      rcases hu with ⟨v, _, rfl⟩
      rw [toBackground_backgroundNode] at hnone
      contradiction
    · rw [List.mem_map] at hu
      rcases hu with ⟨t, _, rfl⟩
      rw [transitionBackgroundUse_backgroundNode] at hnone
      contradiction
  loose := by
    intro R
    exact ⟨rfl, Finset.Subset.refl _, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩
  raiseSideWeight := by
    intro R W
    rfl
  growthExtension := by
    intro L R h
    exact ⟨backgroundDemand_mono l p π h.refines, h.retainedJoins, h.derivatives,
      h.maximumJoinEpsilon, h.normalizations, h.jetOrder, h.taylorOrder, h.backstep,
      h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩

end Hilbert16.OwningSymbols
