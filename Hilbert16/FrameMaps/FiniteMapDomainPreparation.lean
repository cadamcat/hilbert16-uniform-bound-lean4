import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.LiteralLibraryPreparation
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
/-! # Finite map extensions retaining domain pullbacks

Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:34–77,245–354.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FrameMaps
open Hilbert16.Blueprint Hilbert16.FramePolynomial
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

/-- The successive literal preparations of a finite family of maps. Each
source growth function is retained from the original library. -/
def frameFiniteMapLibraryPreparation :
    (r : ℕ) → (PacketRequest m n k b → PacketRequest m n k b) →
    (P Q : Fin r → PacketCore Tag F n b) →
    (∀ j, PreparedPacketEvaluationMap (P j) (Q j)) →
    (Fin r → PacketRequest m n k b → ℝ) →
    PacketRequest m n k b → PacketRequest m n k b
  | 0, prepare, _, _, _, _ => prepare
  | r + 1, prepare, P, Q, M, growth =>
      frameMapLibraryPreparation (M (Fin.last r)) (growth (Fin.last r))
        (frameFiniteMapLibraryPreparation r prepare
          (fun j => P j.castSucc) (fun j => Q j.castSucc)
          (fun j => M j.castSucc) (fun j => growth j.castSucc))

/-- Adding finitely many maps preserves the word monotonicity of the preparation. -/
theorem frameFiniteMapLibraryPreparation_readsWords (r : ℕ)
    {prepare : PacketRequest m n k b → PacketRequest m n k b} (words : PreparationReadsWords prepare) :
    ∀ (P Q : Fin r → PacketCore Tag F n b)
      (M : ∀ j, PreparedPacketEvaluationMap (P j) (Q j)) (G : Fin r → PacketRequest m n k b → ℝ),
      PreparationReadsWords (frameFiniteMapLibraryPreparation r prepare P Q M G) := by
  induction r with
  | zero => intro P Q M G; exact words
  | succ r ih =>
    intro P Q M G
    exact frameMapLibraryPreparation_readsWords (M (Fin.last r)) (G (Fin.last r))
      (ih (fun j => P j.castSucc) (fun j => Q j.castSucc) (fun j => M j.castSucc) (fun j => G j.castSucc))

/-- Finitely many maps join the actual library while retaining the domain
certificate of its successive literal preparations. Old source indices,
growth functions, context source and planned seeds belong to the same
returned library. The initial and map certificates are retained explicitly.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:34–77,245–354. -/
theorem frameLibrary_extend_maps_with_domainPullbacks_and_recipes
    {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C} (r : ℕ) :
    ∀ {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
      (hprepare : PreparationDomainPullbacks C prepare)
      (c : Fin r → ι) (P : Fin r → PacketCore Tag F n b) (hc : ∀ j, (W (c j)).core = P j)
      (Y : Fin r → FrameAtom C) (M : ∀ j, PreparedPacketEvaluationMap (P j) (Y j).core)
      (hM : ∀ j, PreparedScaleLossTransport (M j))
      (hMprepare : ∀ j, PreparationDomainPullbacks C (M j).prepare)
      (hYcutoff : ∀ j c r s, ((Y j).core.cutoff c).value r = ((Y j).core.cutoff c).value s),
      ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
        PreparationDomainPullbacks C prepare' ∧
        prepare' = frameFiniteMapLibraryPreparation r prepare P (fun j => (Y j).core) M
          (fun j => L.growthBound (c j)) ∧
        (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
        ∃ L' : FrameLibraryData D Src prepare' refines' (Sum.elim W Y),
          L'.contextSource = L.contextSource ∧
          L'.contextGrowthBound = L.contextGrowthBound ∧
          L'.plannedSeeds = L.plannedSeeds ∧
          (∀ i, L'.growthBound (Sum.inl i) = L.growthBound i ∧
    (L'.recipe (Sum.inl i)).sourceCount = (L.recipe i).sourceCount ∧
    HEq (L'.recipe (Sum.inl i)).source (L.recipe i).source) ∧
          ∀ maps, LiteralFrameLibrary maps L → (∀ j, maps (M j)) → LiteralFrameLibrary maps L' := by
  induction r with
  | zero =>
    intro prepare refines ι W L hprepare c P hc Y M hM hMprepare hYcutoff
    refine ⟨prepare, refines, hprepare, rfl, (fun R => PacketRequest.refines_refl _), ?_⟩
    have hfun : Sum.elim W Y = fun i' => W (Equiv.sumEmpty ι (Fin 0) i') := by
      funext x
      rcases x with i | j
      · rfl
      · exact j.elim0
    rw [hfun]
    exact ⟨retainedReindex L (Equiv.sumEmpty ι (Fin 0)), rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, HEq.rfl⟩, fun _ source _ i => source (Equiv.sumEmpty ι (Fin 0) i)⟩
  | succ r ih =>
    intro prepare refines ι W L hprepare c P hc Y M hM hMprepare hYcutoff
    obtain ⟨prep₁, ref₁, hdomains₁, hliteral₁, h₁, L₁, hsrc₁, hgrowth₁, hplanned₁, hold₁, hliteralRecipes₁⟩ :=
      ih L hprepare (fun j => c j.castSucc) (fun j => P j.castSucc)
        (fun j => hc j.castSucc) (fun j => Y j.castSucc) (fun j => M j.castSucc)
        (fun j => hM j.castSucc) (fun j => hMprepare j.castSucc) (fun j => hYcutoff j.castSucc)
    let prepare₂ := frameMapLibraryPreparation (M (Fin.last r))
      (L₁.growthBound (Sum.inl (c (Fin.last r)))) prep₁
    obtain ⟨ref₂, h₂, L₂, hinv₂, hsrc₂, hgrowth₂, hplanned₂, holdgrowth₂, hnew₂, holdrecipe₂, hliteralRecipes₂⟩ :=
      frameLibrary_extend_map_literal_with_recipes L₁ (Sum.inl (c (Fin.last r))) (hc (Fin.last r))
        (Y (Fin.last r)) (M (Fin.last r)) (hM (Fin.last r)) (hYcutoff (Fin.last r))
        (M (Fin.last r)).growthControlInvariant
        ⟨L₁.growthBound_sameShape, L₁.contextGrowthBound_sameShape⟩
    have hdomains₂ : PreparationDomainPullbacks C prepare₂ :=
      hdomains₁.mapExtension (M (Fin.last r))
        (L₁.growthBound (Sum.inl (c (Fin.last r)))) (hMprepare (Fin.last r))
    have hliteral₂ : prepare₂ = frameFiniteMapLibraryPreparation (r + 1) prepare P
        (fun j => (Y j).core) M (fun j => L.growthBound (c j)) := by
      dsimp only [prepare₂, frameFiniteMapLibraryPreparation]
      rw [(hold₁ (c (Fin.last r))).1, hliteral₁]
    refine ⟨prepare₂, ref₂, hdomains₂, hliteral₂, (fun R => (h₁ R).trans (h₂ R).1), ?_⟩
    have hfun : Sum.elim W Y = fun x => (fun o => Option.elim o (Y (Fin.last r))
        (Sum.elim W (fun j => Y j.castSucc))) (frameSuccEquiv ι r x) := by
      funext x
      rcases x with i | j
      · rfl
      · cases j using Fin.lastCases with
        | last => simp [frameSuccEquiv]
        | cast j' => simp [frameSuccEquiv]
    rw [hfun]
    refine ⟨retainedReindex L₂ (frameSuccEquiv ι r),
      hsrc₂.trans hsrc₁, hgrowth₂.trans hgrowth₁, hplanned₂.trans hplanned₁, ?_, ?_⟩
    · intro i
      exact ⟨(holdgrowth₂ (Sum.inl i)).trans (hold₁ i).1,
        (holdrecipe₂ (Sum.inl i)).1.trans (hold₁ i).2.1,
        (holdrecipe₂ (Sum.inl i)).2.trans (hold₁ i).2.2⟩
    · intro maps source actual i
      exact hliteralRecipes₂ maps (hliteralRecipes₁ maps source (fun j => actual j.castSucc))
        (actual (Fin.last r)) (frameSuccEquiv ι r i)

/-- The extension preserves the underlying library and its preparation. -/
theorem frameLibrary_extend_maps_with_domainPullbacks
    {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C} (r : ℕ) :
    ∀ {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
      (hprepare : PreparationDomainPullbacks C prepare)
      (c : Fin r → ι) (P : Fin r → PacketCore Tag F n b) (hc : ∀ j, (W (c j)).core = P j)
      (Y : Fin r → FrameAtom C) (M : ∀ j, PreparedPacketEvaluationMap (P j) (Y j).core)
      (hM : ∀ j, PreparedScaleLossTransport (M j))
      (hMprepare : ∀ j, PreparationDomainPullbacks C (M j).prepare)
      (hYcutoff : ∀ j c r s, ((Y j).core.cutoff c).value r = ((Y j).core.cutoff c).value s),
      ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
        PreparationDomainPullbacks C prepare' ∧
        prepare' = frameFiniteMapLibraryPreparation r prepare P (fun j => (Y j).core) M
          (fun j => L.growthBound (c j)) ∧
        (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
        ∃ L' : FrameLibraryData D Src prepare' refines' (Sum.elim W Y),
          L'.contextSource = L.contextSource ∧
          L'.contextGrowthBound = L.contextGrowthBound ∧
          L'.plannedSeeds = L.plannedSeeds ∧
          ∀ i, L'.growthBound (Sum.inl i) = L.growthBound i ∧
    (L'.recipe (Sum.inl i)).sourceCount = (L.recipe i).sourceCount ∧
    HEq (L'.recipe (Sum.inl i)).source (L.recipe i).source := by
  intro prepare refines ι W L hprepare c P hc Y M hM hMprepare hYcutoff
  obtain ⟨prepare', refines', domains, literal, hrefines, L', context, growth, seeds, hold, _⟩ :=
    frameLibrary_extend_maps_with_domainPullbacks_and_recipes r L hprepare c P hc Y M hM hMprepare hYcutoff
  exact ⟨prepare', refines', domains, literal, hrefines, L', context, growth, seeds, hold⟩

end Hilbert16.FrameMaps
