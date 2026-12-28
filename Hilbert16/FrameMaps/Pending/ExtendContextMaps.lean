import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FrameExtendContextMap
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.LibraryReindex
/-! # Finitely many packets with full maps from the context join the frame library

Source: 03-separation.tex:93–103,142–147,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The packet indices of the extension step: `inl i ↦ some (inl i)`,
`inr (Fin.castSucc j) ↦ some (inr j)` and `inr (Fin.last s) ↦ none`. -/
private def sumFinSuccEquivOption (ι : Type) (s : ℕ) :
    ι ⊕ Fin (s + 1) ≃ Option (ι ⊕ Fin s) where
  toFun x := match x with
    | Sum.inl i => some (Sum.inl i)
    | Sum.inr j => Option.map Sum.inr (finSuccEquivLast j)
  invFun o := match o with
    | none => Sum.inr (Fin.last s)
    | some (Sum.inl i) => Sum.inl i
    | some (Sum.inr j) => Sum.inr (Fin.castSucc j)
  left_inv x := by
    rcases x with i | j
    · rfl
    · induction j using Fin.lastCases with
      | last =>
          change (match (Option.map Sum.inr (finSuccEquivLast (Fin.last s)) : Option (ι ⊕ Fin s)) with
            | none => Sum.inr (Fin.last s)
            | some (Sum.inl i) => Sum.inl i
            | some (Sum.inr j) => Sum.inr (Fin.castSucc j)) = Sum.inr (Fin.last s)
          rw [finSuccEquivLast_last]
          rfl
      | cast i =>
          change (match (Option.map Sum.inr (finSuccEquivLast (Fin.castSucc i)) : Option (ι ⊕ Fin s)) with
            | none => Sum.inr (Fin.last s)
            | some (Sum.inl i) => Sum.inl i
            | some (Sum.inr j) => Sum.inr (Fin.castSucc j)) = Sum.inr (Fin.castSucc i)
          rw [finSuccEquivLast_castSucc]
          rfl
  right_inv o := by
    rcases o with _ | (i | j)
    · change Option.map Sum.inr (finSuccEquivLast (Fin.last s)) = none
      rw [finSuccEquivLast_last]
      rfl
    · rfl
    · change Option.map Sum.inr (finSuccEquivLast (Fin.castSucc j)) = some (Sum.inr j)
      rw [finSuccEquivLast_castSucc]
      rfl

/-- Joint estimates are insensitive to the labelling of the tuple members: replacing the packets,
recipes, growth constants and kept members by equal ones, member by member, gives the same statement. -/
private theorem recipeOverlayFrameEstimates_congr {C : PacketCore Tag F n b} {D : PacketData C}
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {s : ℕ}
    {Y₁ : Fin s → FrameAtom C} {ρ₁ : ∀ e, SeedRecipe Src prepare refines (Y₁ e)}
    {G₁ : Fin s → PacketRequest m n k b → ℝ}
    {Y₂ : Fin s → FrameAtom C} {ρ₂ : ∀ e, SeedRecipe Src prepare refines (Y₂ e)}
    {G₂ : Fin s → PacketRequest m n k b → ℝ}
    {keeps₁ keeps₂ : Fin s → Prop}
    (hY : Y₁ = Y₂) (hρ : ∀ e, HEq (ρ₁ e) (ρ₂ e)) (hG : G₁ = G₂) (hK : keeps₁ = keeps₂)
    (h : RecipeOverlayFrameEstimates D Src prepare refines s Y₁ ρ₁ G₁ keeps₁) :
    RecipeOverlayFrameEstimates D Src prepare refines s Y₂ ρ₂ G₂ keeps₂ := by
  subst hY
  have hρ' : ρ₁ = ρ₂ := funext fun e => eq_of_heq (hρ e)
  subst hρ'
  subst hG
  subst hK
  exact h

/-- A frame library reindexed along an equivalence of index types, with its growth-control
invariant carried along. -/
private theorem exists_frameLibraryData_reindex {C : PacketCore Tag F n b} {D : PacketData C}
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι ι' : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
    (e : ι' ≃ ι) :
    ∃ L' : FrameLibraryData D Src prepare refines (fun i' => W (e i')),
      (L.GrowthControlInvariant → L'.GrowthControlInvariant) := by
  classical
  refine ⟨{ recipe := fun i' => L.recipe (e i')
            context_cutoff_values := L.context_cutoff_values
            cutoff_values := fun i' => L.cutoff_values (e i')
            growthBound := fun i' => L.growthBound (e i')
            seeds := fun i' => L.seeds (e i')
            contextSource := L.contextSource
            contextSource_core := L.contextSource_core
            contextGrowthBound := L.contextGrowthBound
            growthBound_sameShape := fun i' => L.growthBound_sameShape (e i')
            contextGrowthBound_sameShape := L.contextGrowthBound_sameShape
            contextSeeds := L.contextSeeds
            plannedSeeds := L.plannedSeeds
            prepare_joinControls := L.prepare_joinControls
            prepare_held := L.prepare_held
            estimates := fun s index =>
              recipeOverlayFrameEstimates_congr
                (Y₁ := fun e' => Option.elim (Option.map e (index e')) (FrameAtom.context C) W)
                (ρ₁ := fun e' => SeedRecipe.withContext
                  (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
                  (Option.map e (index e')))
                (G₁ := fun e' => Option.elim (Option.map e (index e')) L.contextGrowthBound
                  L.growthBound)
                (Y₂ := fun e' => Option.elim (index e') (FrameAtom.context C) (fun i' => W (e i')))
                (ρ₂ := fun e' => SeedRecipe.withContext
                  (SeedRecipe.context Src prepare refines L.contextSource)
                  (fun i' => L.recipe (e i')) (index e'))
                (G₂ := fun e' => Option.elim (index e') L.contextGrowthBound
                  (fun i' => L.growthBound (e i')))
                (by funext e'; cases index e' <;> rfl)
                (by
                  intro e'
                  generalize h : index e' = o
                  cases o with
                  | none => exact HEq.rfl
                  | some i' => exact HEq.rfl)
                (by funext e'; cases index e' <;> rfl)
                (by funext e'; cases index e' <;> simp)
                (L.estimates s (fun e' => Option.map e (index e'))) }, ?_⟩
  intro hL
  obtain ⟨h1, h2⟩ := hL
  exact ⟨fun i' R R' h => h1 (e i') R R' h, h2⟩

/- Proof sketch. Induction on `s`, generalizing `prepare`, `refines`, `W` and `L`.
- `s = 0`: `prepare' := prepare`; the library `Sum.elim W Y` is `L` reindexed along
  `Equiv.sumEmpty ι (Fin 0)` (`frameLibraryData_reindex`; `Sum.elim W Y (Sum.inl i) = W i` by `rfl`).
- Step `s + 1`: the hypothesis for `Y ∘ Fin.castSucc` gives `prepare₁ ⊒ prepare` and `L₁` over
  `Sum.elim W (Y ∘ Fin.castSucc)`. `L₁` satisfies `GrowthControlInvariant` by its two fields
  (`⟨L₁.growthBound_sameShape, L₁.contextGrowthBound_sameShape⟩`), and the last map does by its field
  `(M (Fin.last s)).growthControlInvariant`. `FrameLibraryData.extend_context_map L₁ (Y (Fin.last s))
  (M (Fin.last s)) (hM (Fin.last s))` gives `prepare₂ ⊒ prepare₁` and `L₂` over
  `fun o => Option.elim o (Y (Fin.last s)) (Sum.elim W (Y ∘ Fin.castSucc))`. Reindex `L₂` along the
  equivalence `ι ⊕ Fin (s + 1) ≃ Option (ι ⊕ Fin s)` sending `inl i ↦ some (inl i)`,
  `inr (castSucc x) ↦ some (inr x)`, `inr (last s) ↦ none` (`finSuccEquivLast` after `Equiv.sumCongr`);
  the members agree by `Fin.lastCases`. `prepare' := prepare₂`, refinement by transitivity.
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:245–313,407–429. -/
/-- **Finitely many packets with full maps from the context join the library.** Let `Y` be finitely
many packets on the frame, each with a full map from the context carrying the factor-transport
sidecar. Then the library extended by them is again a frame library over the same base packets, at a
preparation containing the old one.
Source: 03-separation.tex:93–103,142–147,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem frameLibraryData_extend_context_maps {C : PacketCore Tag F n b} {D : PacketData C}
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
    {s : ℕ} (Y : Fin s → FrameAtom C) (M : ∀ e, PreparedPacketEvaluationMap C (Y e).core)
    (hM : ∀ e, PreparedScaleLossTransport (M e))
    (hYcutoff : ∀ e c r s, ((Y e).core.cutoff c).value r = ((Y e).core.cutoff c).value s) :
    ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
      (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
        Nonempty (FrameLibraryData D Src prepare' refines' (Sum.elim W Y)) := by
  classical
  have key : ∀ (s : ℕ) (Y : Fin s → FrameAtom C)
      (M : ∀ e, PreparedPacketEvaluationMap C (Y e).core),
      (∀ e, PreparedScaleLossTransport (M e)) →
      (∀ e c r s, ((Y e).core.cutoff c).value r = ((Y e).core.cutoff c).value s) →
      ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
        (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
          ∃ L' : FrameLibraryData D Src prepare' refines' (Sum.elim W Y),
            L'.GrowthControlInvariant := by
    intro s
    induction s with
    | zero =>
        intro Y M hM hYcutoff
        obtain ⟨L', hinv⟩ := exists_frameLibraryData_reindex L (Equiv.sumEmpty ι (Fin 0))
        have hW : (fun x : ι ⊕ Fin 0 => W (Equiv.sumEmpty ι (Fin 0) x)) = Sum.elim W Y := by
          funext x
          rcases x with i | j
          · rfl
          · exact j.elim0
        have hlib : (fun F : ι ⊕ Fin 0 → FrameAtom C =>
            ∃ L' : FrameLibraryData D Src prepare refines F, L'.GrowthControlInvariant)
            (fun x : ι ⊕ Fin 0 => W (Equiv.sumEmpty ι (Fin 0) x)) :=
          ⟨L', hinv ⟨L.growthBound_sameShape, L.contextGrowthBound_sameShape⟩⟩
        exact ⟨prepare, refines, fun R => PacketRequest.refines_refl (prepare R),
          Eq.mp (congrArg (fun F : ι ⊕ Fin 0 → FrameAtom C =>
            ∃ L' : FrameLibraryData D Src prepare refines F, L'.GrowthControlInvariant) hW) hlib⟩
    | succ s ih =>
        intro Y M hM hYcutoff
        obtain ⟨prepare₁, refines₁, href₁, L₁, hL₁⟩ :=
          ih (fun e => Y (Fin.castSucc e)) (fun e => M (Fin.castSucc e))
            (fun e => hM (Fin.castSucc e)) (fun e => hYcutoff (Fin.castSucc e))
        obtain ⟨prepare₂, refines₂, hstep, L₂, hL₂⟩ :=
          L₁.extend_context_map (Y (Fin.last s)) (M (Fin.last s)) (hM (Fin.last s))
            (hYcutoff (Fin.last s))
            (M (Fin.last s)).growthControlInvariant
            ⟨L₁.growthBound_sameShape, L₁.contextGrowthBound_sameShape⟩
        obtain ⟨L₃, hL₃⟩ := exists_frameLibraryData_reindex L₂ (sumFinSuccEquivOption ι s)
        have hW : (fun x : ι ⊕ Fin (s + 1) =>
              Option.elim (sumFinSuccEquivOption ι s x) (Y (Fin.last s))
                (Sum.elim W (fun j => Y (Fin.castSucc j)))) = Sum.elim W Y := by
          funext x
          rcases x with i | j
          · rfl
          · induction j using Fin.lastCases with
            | last =>
                change (Option.elim (Option.map Sum.inr (finSuccEquivLast (Fin.last s)))
                  (Y (Fin.last s)) (Sum.elim W (fun j => Y (Fin.castSucc j)))) = Y (Fin.last s)
                rw [finSuccEquivLast_last]
                rfl
            | cast i =>
                change (Option.elim (Option.map Sum.inr (finSuccEquivLast (Fin.castSucc i)))
                  (Y (Fin.last s)) (Sum.elim W (fun j => Y (Fin.castSucc j)))) = Y (Fin.castSucc i)
                rw [finSuccEquivLast_castSucc]
                rfl
        refine ⟨prepare₂, refines₂, fun R => (href₁ R).trans (hstep R).1, ?_⟩
        have hlib : (fun F : ι ⊕ Fin (s + 1) → FrameAtom C =>
            ∃ L' : FrameLibraryData D Src prepare₂ refines₂ F, L'.GrowthControlInvariant)
            (fun x : ι ⊕ Fin (s + 1) =>
              Option.elim (sumFinSuccEquivOption ι s x) (Y (Fin.last s))
                (Sum.elim W (fun j => Y (Fin.castSucc j)))) := ⟨L₃, hL₃ hL₂⟩
        exact Eq.mp (congrArg (fun F : ι ⊕ Fin (s + 1) → FrameAtom C =>
          ∃ L' : FrameLibraryData D Src prepare₂ refines₂ F, L'.GrowthControlInvariant) hW) hlib
  obtain ⟨prepare', refines', href', L', _⟩ := key s Y M hM hYcutoff
  exact ⟨prepare', refines', href', ⟨L'⟩⟩

end Hilbert16.FrameMaps
