import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
/-! # Finite frame covers retaining their literal preparation domains

Source: 03-separation.tex:91–112; 04-calculus.tex:280–313,407–429;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FrameMaps
open Hilbert16.Blueprint Hilbert16.FramePolynomial
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Cover a fixed finite family using its actual mapped entries and one
specified context packet of the original library. Retain the literal map
preparation, domain pullbacks and all previous library sources and growth.
Source: 03-separation.tex:91–112; 04-calculus.tex:280–313,407–429;
11-counting.tex:838–879. -/
/- Enumerate K={e // (source e).isRight} once. Read each actual getRight map
and its domain certificate from the same source equation. Apply the finite
map extension at the given contextIndex/context_core. Its old-member and
context metadata are the required identities. Define index by the old left
source or the enum inverse; the right core identity is enum cancellation. -/
theorem frameLibraryData_cover_with_literalPreparation_and_domainPullbacks_and_recipes
    {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
    (contextIndex : ι) (context_core : (W contextIndex).core = C)
    (hprepare : PreparationDomainPullbacks C prepare)
    {s : ℕ} (Y : Fin s → FrameAtom C)
    (source : ∀ e, {c : ι // (W c).core = (Y e).core} ⊕
      {M : PreparedPacketEvaluationMap C (Y e).core // PreparedScaleLossTransport M})
    (sourceDomains : ∀ e
      (M : {M : PreparedPacketEvaluationMap C (Y e).core // PreparedScaleLossTransport M}),
      source e = Sum.inr M → PreparationDomainPullbacks C M.val.prepare)
    (cutoff_values : ∀ e c r t, ((Y e).core.cutoff c).value r = ((Y e).core.cutoff c).value t) :
    ∃ (r : ℕ) (enum : Fin r ≃ {e : Fin s // (source e).isRight})
      (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
      PreparationDomainPullbacks C prepare' ∧
      prepare' = frameFiniteMapLibraryPreparation r prepare (fun _ => C)
        (fun x => (Y (enum x).val).core)
        (fun x => ((source (enum x).val).getRight (enum x).property).val)
        (fun _ => L.growthBound contextIndex) ∧
      (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
      ∃ L' : FrameLibraryData D Src prepare' refines'
          (Sum.elim W (fun x => Y (enum x).val)),
        L'.contextSource = L.contextSource ∧
        L'.contextGrowthBound = L.contextGrowthBound ∧
        L'.plannedSeeds = L.plannedSeeds ∧
        (∀ i, L'.growthBound (Sum.inl i) = L.growthBound i ∧
          (L'.recipe (Sum.inl i)).sourceCount = (L.recipe i).sourceCount ∧
          HEq (L'.recipe (Sum.inl i)).source (L.recipe i).source) ∧
        (∀ maps, LiteralFrameLibrary maps L →
          (∀ x : Fin r, maps ((source (enum x).val).getRight (enum x).property).val) →
          LiteralFrameLibrary maps L') ∧
        ∃ index : Fin s → ι ⊕ Fin r,
          ∀ e, (Sum.elim W (fun x => Y (enum x).val) (index e)).core = (Y e).core := by
  classical
  let K := {e : Fin s // (source e).isRight}
  haveI : Fintype K := Fintype.ofFinite K
  let enum : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  have hdomains : ∀ x : Fin (Fintype.card K), PreparationDomainPullbacks C
      ((source (enum x).val).getRight (enum x).property).val.prepare := by
    intro x
    apply sourceDomains (enum x).val
    exact Sum.eq_right_iff_getRight_eq.mpr ⟨(enum x).property, rfl⟩
  obtain ⟨prepare', refines', hprepare', hliteral, hrefines, L', hcontext,
      hgrowth, hseeds, hold, hrecipes⟩ :=
    frameLibrary_extend_maps_with_domainPullbacks_and_recipes (Fintype.card K) L hprepare
      (fun _ => contextIndex) (fun _ => C) (fun _ => context_core)
      (fun x => Y (enum x).val)
      (fun x => ((source (enum x).val).getRight (enum x).property).val)
      (fun x => ((source (enum x).val).getRight (enum x).property).property)
      hdomains (fun x => cutoff_values (enum x).val)
  have hleft : ∀ e, ¬ (source e).isRight → (source e).isLeft := by
    intro e h
    cases hs : source e with
    | inl c => rfl
    | inr M => exact (h (by rw [hs]; rfl)).elim
  let index : Fin s → ι ⊕ Fin (Fintype.card K) := fun e =>
    if h : (source e).isRight then Sum.inr (enum.symm (⟨e, h⟩ : K))
    else Sum.inl ((source e).getLeft (hleft e h)).val
  refine ⟨Fintype.card K, enum, prepare', refines', hprepare', hliteral,
    hrefines, L', hcontext, hgrowth, hseeds, hold, hrecipes, index, ?_⟩
  intro e
  by_cases h : (source e).isRight
  · have hidx : index e = Sum.inr (enum.symm (⟨e, h⟩ : K)) := by
      exact dif_pos h
    rw [hidx]
    show (Y (enum (enum.symm (⟨e, h⟩ : K))).val).core = (Y e).core
    rw [Equiv.apply_symm_apply]
  · have hidx : index e = Sum.inl ((source e).getLeft (hleft e h)).val := by
      exact dif_neg h
    rw [hidx]
    exact ((source e).getLeft (hleft e h)).property

/-- The selected cover retains the preparation and old library metadata. -/
theorem frameLibraryData_cover_with_literalPreparation_and_domainPullbacks
    {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
    (contextIndex : ι) (context_core : (W contextIndex).core = C)
    (hprepare : PreparationDomainPullbacks C prepare)
    {s : ℕ} (Y : Fin s → FrameAtom C)
    (source : ∀ e, {c : ι // (W c).core = (Y e).core} ⊕
      {M : PreparedPacketEvaluationMap C (Y e).core // PreparedScaleLossTransport M})
    (sourceDomains : ∀ e
      (M : {M : PreparedPacketEvaluationMap C (Y e).core // PreparedScaleLossTransport M}),
      source e = Sum.inr M → PreparationDomainPullbacks C M.val.prepare)
    (cutoff_values : ∀ e c r t, ((Y e).core.cutoff c).value r = ((Y e).core.cutoff c).value t) :
    ∃ (r : ℕ) (enum : Fin r ≃ {e : Fin s // (source e).isRight})
      (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
      PreparationDomainPullbacks C prepare' ∧
      prepare' = frameFiniteMapLibraryPreparation r prepare (fun _ => C)
        (fun x => (Y (enum x).val).core)
        (fun x => ((source (enum x).val).getRight (enum x).property).val)
        (fun _ => L.growthBound contextIndex) ∧
      (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
      ∃ L' : FrameLibraryData D Src prepare' refines'
          (Sum.elim W (fun x => Y (enum x).val)),
        L'.contextSource = L.contextSource ∧
        L'.contextGrowthBound = L.contextGrowthBound ∧
        L'.plannedSeeds = L.plannedSeeds ∧
        (∀ i, L'.growthBound (Sum.inl i) = L.growthBound i ∧
          (L'.recipe (Sum.inl i)).sourceCount = (L.recipe i).sourceCount ∧
          HEq (L'.recipe (Sum.inl i)).source (L.recipe i).source) ∧
        ∃ index : Fin s → ι ⊕ Fin r,
          ∀ e, (Sum.elim W (fun x => Y (enum x).val) (index e)).core = (Y e).core := by
  obtain ⟨r, enum, prepare', refines', domains, literal, hrefines, L', context, growth, seeds,
    hold, _, index, cores⟩ :=
    frameLibraryData_cover_with_literalPreparation_and_domainPullbacks_and_recipes L contextIndex context_core hprepare Y source
      sourceDomains cutoff_values
  exact ⟨r, enum, prepare', refines', domains, literal, hrefines, L', context, growth, seeds,
    hold, index, cores⟩

end Hilbert16.FrameMaps
