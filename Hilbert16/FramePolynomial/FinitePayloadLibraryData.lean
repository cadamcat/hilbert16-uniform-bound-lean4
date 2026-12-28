import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadLibraryData
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-! # Finite polynomial payload libraries at their literal preparation

Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:245–313;
11-counting.tex:871–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private lemma recipeOverlayFrameEstimates_congr {C : PacketCore Tag F n b} {D : PacketData C}
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {s : ℕ}
    {Y Y' : Fin s → FrameAtom C} (hY : Y' = Y)
    {ρ : ∀ e, SeedRecipe Src prepare refines (Y e)}
    {ρ' : ∀ e, SeedRecipe Src prepare refines (Y' e)} (hρ : ∀ e, HEq (ρ' e) (ρ e))
    {g g' : Fin s → PacketRequest m n k b → ℝ} (hg : g' = g)
    {keeps keeps' : Fin s → Prop} (hk : keeps' = keeps)
    (H : RecipeOverlayFrameEstimates D Src prepare refines s Y ρ g keeps) :
    RecipeOverlayFrameEstimates D Src prepare refines s Y' ρ' g' keeps' := by
  subst hY
  have hρ' : ρ' = ρ := funext fun e => eq_of_heq (hρ e)
  subst hρ'
  subst hg
  subst hk
  exact H

private def retainedReindex {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C} {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι ι' : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
    (e : ι' ≃ ι) :
    FrameLibraryData D Src prepare refines (fun i' => W (e i')) := by
  refine {
    recipe := fun i' => L.recipe (e i')
    context_cutoff_values := L.context_cutoff_values
    cutoff_values := fun i' => L.cutoff_values (e i')
    growthBound := fun i' => L.growthBound (e i')
    seeds := fun i' => L.seeds (e i')
    contextSource := L.contextSource
    contextSource_core := L.contextSource_core
    contextGrowthBound := L.contextGrowthBound
    growthBound_sameShape := ?_
    contextGrowthBound_sameShape := L.contextGrowthBound_sameShape
    contextSeeds := L.contextSeeds
    plannedSeeds := L.plannedSeeds
    prepare_joinControls := L.prepare_joinControls
    prepare_held := L.prepare_held
    estimates := ?_ }
  · intro i' R R' hRR'
    exact L.growthBound_sameShape (e i') R R' hRR'
  · intro s index
    refine recipeOverlayFrameEstimates_congr ?_ ?_ ?_ ?_
      (L.estimates s (fun x => Option.map e (index x)))
    · funext x
      cases hx : index x <;> rfl
    · intro x
      cases hx : index x <;> rfl
    · funext x
      cases hx : index x <;> rfl
    · funext x
      cases index x <;> simp


/-- The equivalence `ι ⊕ Fin (r + 1) ≃ Option (ι ⊕ Fin r)` sending the last index to `none`. -/
private def frameSuccEquiv (ι : Type) (r : ℕ) : ι ⊕ Fin (r + 1) ≃ Option (ι ⊕ Fin r) where
  toFun := Sum.elim (fun i => some (Sum.inl i))
    (fun j => Fin.lastCases none (fun j' => some (Sum.inr j')) j)
  invFun := fun o => Option.elim o (Sum.inr (Fin.last r))
    (Sum.elim Sum.inl (fun j' => Sum.inr (Fin.castSucc j')))
  left_inv := by
    intro x
    rcases x with i | j
    · rfl
    · cases j using Fin.lastCases with
      | last => simp
      | cast j' => simp
  right_inv := by
    intro o
    rcases o with _ | (i | j)
    · simp
    · rfl
    · simp

/-- Successively join polynomial payloads using the original tuple growths.
Each step retains the entire prefix preparation at the canonical source cut. -/
def frameFinitePolynomialLibraryPreparation {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) :
    (r : ℕ) → (PacketRequest m n k b → PacketRequest m n k b) →
    (Fin r → PacketPolynomial s) →
    (Fin s → PacketRequest m n k b → ℝ) → (PacketRequest m n k b → ℝ) →
    PacketRequest m n k b → PacketRequest m n k b
  | 0, prepare, _, _, _ => prepare
  | r + 1, prepare, p, growth, growth₀ =>
      let preparedPrefix := frameFinitePolynomialLibraryPreparation A r prepare
        (fun j => p j.castSucc) growth growth₀
      let Q := fun R => frameContextSourceRequest C
        (frameJointRequest A (p (Fin.last r)) growth growth₀ R)
      fun R => OwningSymbols.unionReq (preparedPrefix R) (preparedPrefix (Q R))

/-- The finite polynomial preparation preserves word inclusion at each extension. -/
theorem frameFinitePolynomialLibraryPreparation_readsWords {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (r : ℕ) {prepare : PacketRequest m n k b → PacketRequest m n k b} (words : PreparationReadsWords prepare)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ) :
    ∀ p : Fin r → PacketPolynomial s,
      PreparationReadsWords (frameFinitePolynomialLibraryPreparation A r prepare p G G₀) := by
  induction r with
  | zero => intro p; exact words
  | succ r ih =>
    intro p
    exact framePolynomialExtension_readsWords A (p (Fin.last r)) G G₀ (ih fun j => p j.castSucc)

/-- Join a fixed finite family of polynomial payload atoms to one full
library. Payload lists are selected before this construction; their complete
packet data may be retained separately on those same atoms. Old source and
growth metadata, all new growth functions and the exact recursive
preparation belong to the one returned library.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:245–313;
11-counting.tex:871–879. -/
theorem frameLibrary_extend_polynomialPayloads_and_recipes (r : ℕ) :
    ∀ {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
      {Src : β → SeededFrameAtom C}
      {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
      (hprepare : PreparationDomainPullbacks C prepare)
      {s : ℕ} (A : PacketTuple C s) (index : Fin s → ι)
      (hindex : ∀ e, (W (index e)).core = A.core e)
      (p : Fin r → PacketPolynomial s) (Z : Fin r → ItemDomainLists m n b),
      ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
        PreparationDomainPullbacks C prepare' ∧
        prepare' = frameFinitePolynomialLibraryPreparation A r prepare p
          (fun e => L.growthBound (index e)) L.contextGrowthBound ∧
        (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
        ∃ L' : FrameLibraryData D Src prepare' refines'
          (Sum.elim W (fun j => framePolyPayloadAtom A (p j) (Z j))),
          L'.contextSource = L.contextSource ∧
          L'.contextGrowthBound = L.contextGrowthBound ∧
          L'.plannedSeeds = L.plannedSeeds ∧
          (∀ i, L'.growthBound (Sum.inl i) = L.growthBound i ∧
            (L'.recipe (Sum.inl i)).sourceCount = (L.recipe i).sourceCount ∧
            HEq (L'.recipe (Sum.inl i)).source (L.recipe i).source) ∧
          (∀ j, L'.growthBound (Sum.inr j) = framePolyGrowthBound A (p j)
            (fun e => L.growthBound (index e)) L.contextGrowthBound) ∧
          ∀ maps, LiteralFrameLibrary maps L → LiteralFrameLibrary maps L' := by
  induction r with
  | zero =>
      intro C D β Src prepare refines ι W L hprepare s A index hindex p Z
      refine ⟨prepare, refines, hprepare, rfl, (fun R => PacketRequest.refines_refl _), ?_⟩
      have hfun : Sum.elim W (fun j => framePolyPayloadAtom A (p j) (Z j)) =
          fun i' => W (Equiv.sumEmpty ι (Fin 0) i') := by
        funext x
        rcases x with i | j
        · rfl
        · exact j.elim0
      rw [hfun]
      exact ⟨retainedReindex L (Equiv.sumEmpty ι (Fin 0)), rfl, rfl, rfl,
        (fun _ => ⟨rfl, rfl, HEq.rfl⟩), (fun j => j.elim0),
        fun _ source i => source (Equiv.sumEmpty ι (Fin 0) i)⟩
  | succ r ih =>
      intro C D β Src prepare refines ι W L hprepare s A index hindex p Z
      obtain ⟨prep₁, ref₁, hdomains₁, hliteral₁, h₁, L₁, hsrc₁, hgrowth₁, hplanned₁,
          hold₁, hnew₁, hliteralRecipes₁⟩ := ih L hprepare A index hindex (fun j => p j.castSucc) (fun j => Z j.castSucc)
      let Y := fun j : Fin r => framePolyPayloadAtom A (p j.castSucc) (Z j.castSucc)
      let growth := fun e => L₁.growthBound (Sum.inl (index e))
      let Q := fun R => frameContextSourceRequest C
        (frameJointRequest A (p (Fin.last r)) growth L₁.contextGrowthBound R)
      let prep₂ := fun R => OwningSymbols.unionReq (prep₁ R) (prep₁ (Q R))
      let ref₂ : ∀ R : PacketRequest m n k b, R.Refines (prep₂ R) :=
        fun R => (ref₁ R).trans (OwningSymbols.unionReq_refines_left _ _)
      let L₂ := framePolyPayloadLibraryData D Src prep₁ ref₁ (Sum.elim W Y) L₁ A
        (fun e => Sum.inl (index e)) hindex (p (Fin.last r)) (Z (Fin.last r))
      have hgrowth : growth = (fun e => L.growthBound (index e)) :=
        funext fun e => (hold₁ (index e)).1
      have hdomains₂ : PreparationDomainPullbacks C prep₂ :=
        hdomains₁.polynomialExtension A (p (Fin.last r)) growth L₁.contextGrowthBound
      have hliteral₂ : prep₂ = frameFinitePolynomialLibraryPreparation A (r + 1) prepare p
          (fun e => L.growthBound (index e)) L.contextGrowthBound := by
        dsimp only [prep₂, Q, frameFinitePolynomialLibraryPreparation]
        rw [hgrowth, hgrowth₁, hliteral₁]
      refine ⟨prep₂, ref₂, hdomains₂, hliteral₂,
        (fun R => (h₁ R).trans (OwningSymbols.unionReq_refines_left _ _)), ?_⟩
      have hfun : Sum.elim W (fun j => framePolyPayloadAtom A (p j) (Z j)) =
          fun x => (fun o => Option.elim o (framePolyPayloadAtom A (p (Fin.last r)) (Z (Fin.last r)))
            (Sum.elim W Y)) (frameSuccEquiv ι r x) := by
        funext x
        rcases x with i | j
        · rfl
        · cases j using Fin.lastCases with
          | last => simp [frameSuccEquiv]
          | cast j' => simp [frameSuccEquiv, Y]
      rw [hfun]
      refine ⟨retainedReindex L₂ (frameSuccEquiv ι r), hsrc₁, hgrowth₁, hplanned₁,
        (fun i => ⟨(hold₁ i).1, (hold₁ i).2.1, (hold₁ i).2.2⟩), ?_, ?_⟩
      · intro j
        cases j using Fin.lastCases with
        | last =>
            change L₂.growthBound (frameSuccEquiv ι r (Sum.inr (Fin.last r))) = _
            have he : frameSuccEquiv ι r (Sum.inr (Fin.last r)) = none := by
              simp [frameSuccEquiv]
            rw [he]
            change framePolyGrowthBound A (p (Fin.last r)) growth L₁.contextGrowthBound = _
            rw [hgrowth, hgrowth₁]
        | cast j' =>
            change L₂.growthBound (frameSuccEquiv ι r (Sum.inr j'.castSucc)) = _
            have he : frameSuccEquiv ι r (Sum.inr j'.castSucc) = some (Sum.inr j') := by
              simp [frameSuccEquiv]
            rw [he]
            change L₁.growthBound (Sum.inr j') = _
            exact hnew₁ j'
      · intro maps source i
        exact framePolyPayloadLibraryData_literal D Src prep₁ ref₁ (Sum.elim W Y) L₁ A
          (fun e => Sum.inl (index e)) hindex (p (Fin.last r)) (Z (Fin.last r)) maps
          (hliteralRecipes₁ maps source) (frameSuccEquiv ι r i)

/-- The extension preserves the underlying library and its preparation. -/
theorem frameLibrary_extend_polynomialPayloads (r : ℕ) :
    ∀ {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
      {Src : β → SeededFrameAtom C}
      {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
      (hprepare : PreparationDomainPullbacks C prepare)
      {s : ℕ} (A : PacketTuple C s) (index : Fin s → ι)
      (hindex : ∀ e, (W (index e)).core = A.core e)
      (p : Fin r → PacketPolynomial s) (Z : Fin r → ItemDomainLists m n b),
      ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
        PreparationDomainPullbacks C prepare' ∧
        prepare' = frameFinitePolynomialLibraryPreparation A r prepare p
          (fun e => L.growthBound (index e)) L.contextGrowthBound ∧
        (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
        ∃ L' : FrameLibraryData D Src prepare' refines'
          (Sum.elim W (fun j => framePolyPayloadAtom A (p j) (Z j))),
          L'.contextSource = L.contextSource ∧
          L'.contextGrowthBound = L.contextGrowthBound ∧
          L'.plannedSeeds = L.plannedSeeds ∧
          (∀ i, L'.growthBound (Sum.inl i) = L.growthBound i ∧
            (L'.recipe (Sum.inl i)).sourceCount = (L.recipe i).sourceCount ∧
            HEq (L'.recipe (Sum.inl i)).source (L.recipe i).source) ∧
          ∀ j, L'.growthBound (Sum.inr j) = framePolyGrowthBound A (p j)
            (fun e => L.growthBound (index e)) L.contextGrowthBound := by
  intro C D β Src prepare refines ι W L hprepare s A index hindex p Z
  obtain ⟨prepare', refines', domains, literal, hrefines, L', context, growth, seeds, hold, fresh, _⟩ :=
    frameLibrary_extend_polynomialPayloads_and_recipes r L hprepare A index hindex p Z
  exact ⟨prepare', refines', domains, literal, hrefines, L', context, growth, seeds, hold, fresh⟩

end Hilbert16.FramePolynomial
