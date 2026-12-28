import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.MapRecipe
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.GuardedPlan
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.FramePolyRecipe
import Hilbert16.FramePolynomial.Recipes
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Literal source-seed recipes on a prepared frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FrameMaps

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {β : Type}

/-- Source provenance for maps used in the preparation of a frame library. -/
abbrev FrameRecipeMaps (_ : PacketCore Tag F n b) :=
  ∀ {P Q : PacketCore Tag F n b}, PreparedPacketEvaluationMap P Q → Prop

/-- The selected preparation, packet and evaluator of a single library entry. -/
structure FrameRecipeEntry {β : Type} {C : PacketCore Tag F n b} (Src : β → SeededFrameAtom C) where
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)
  atom : FrameAtom C
  recipe : SeedRecipe Src prepare refines atom

private def frameRecipeEntry {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {Y : FrameAtom C}
    (ρ : SeedRecipe Src prepare refines Y) : FrameRecipeEntry Src :=
  ⟨prepare, refines, Y, ρ⟩

/-- A property of prepared entries is closed under the literal recipe
constructors when it is preserved by each of these operations.
Source: `04-calculus.tex:95–109,245–313,1107–1135`. -/
structure LiteralRecipeRules (Src : β → SeededFrameAtom C) (maps : FrameRecipeMaps C) (context : β)
    (valid : FrameRecipeEntry Src → Prop) : Prop where
  base : ∀ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) (i : β),
      valid (frameRecipeEntry (SeedRecipe.base Src prepare refines i))
  mono : ∀ {prepare prepare' : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)}
      {Y : FrameAtom C} (ρ : SeedRecipe Src prepare refines Y)
      (hmono : ∀ R, (prepare R).Refines (prepare' R)) (source : valid (frameRecipeEntry ρ)),
      valid (frameRecipeEntry (ρ.mono (refines' := refines') hmono))
  map : ∀ {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {X : FrameAtom C} (ρ : SeedRecipe Src prepare refines X)
      {P : PacketCore Tag F n b} (hX : X.core = P) (Y : FrameAtom C)
      (M : PreparedPacketEvaluationMap P Y.core) (w : PacketRequest m n k b → ℝ)
      (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
      (hsrc : ∀ R, (prepare (M.prepare (R.raiseSideWeight (w R)))).Refines (prepare' R))
      (source : valid (frameRecipeEntry ρ)) (actual : maps M),
      valid (frameRecipeEntry (literalMapSeedRecipe ρ hX Y M w prepare' refines' hsrc))
  polynomial : ∀ {D : PacketData C}
      {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
      {s : ℕ} (A : PacketTuple C s) (index : Fin s → ι)
      (hindex : ∀ e, (W (index e)).core = A.core e) (p : PacketPolynomial s)
      (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
      (Q : PacketRequest m n k b → PacketRequest m n k b)
      (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
      (hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R))
      (_contextSource : L.contextSource = context)
      (source : ∀ e, valid (frameRecipeEntry (L.recipe (index e)))),
      valid (frameRecipeEntry
        (literalPolynomialSeedRecipe D Src prepare refines W L A index hindex p
          prepare' refines' Q hQ hQprep).val)
  guarded : ∀ {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {s : ℕ} (A : PacketTuple C s) (p : PacketPolynomial s)
      (ρ : SeedRecipe Src prepare refines (framePolyAtom A p))
      (source : valid (frameRecipeEntry ρ)),
      valid (frameRecipeEntry (framePolyGuardedRecipe A p ρ))
  payload : ∀ {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {s : ℕ} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
      (ρ : SeedRecipe Src prepare refines (framePolyGuardedAtom A p))
      (source : valid (frameRecipeEntry ρ)),
      valid (frameRecipeEntry (framePolyPayloadRecipe A p Z ρ))

/-- The selected entry belongs to the closure of the literal recipe
constructors. The whole evaluator is part of each entry. -/
def LiteralSeedRecipe (Src : β → SeededFrameAtom C) (maps : FrameRecipeMaps C) (context : β)
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {Y : FrameAtom C}
    (ρ : SeedRecipe Src prepare refines Y) : Prop :=
  ∀ valid : FrameRecipeEntry Src → Prop, LiteralRecipeRules Src maps context valid → valid (frameRecipeEntry ρ)

theorem LiteralSeedRecipe.base {Src : β → SeededFrameAtom C} {maps : FrameRecipeMaps C} {context : β}
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) (i : β) :
    LiteralSeedRecipe Src maps context (SeedRecipe.base Src prepare refines i) :=
  fun valid rules => rules.base prepare refines i

theorem LiteralSeedRecipe.mono {Src : β → SeededFrameAtom C} {maps : FrameRecipeMaps C} {context : β}
    {prepare prepare' : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)}
      {Y : FrameAtom C} (ρ : SeedRecipe Src prepare refines Y)
      (hmono : ∀ R, (prepare R).Refines (prepare' R)) (source : LiteralSeedRecipe Src maps context ρ) :
    LiteralSeedRecipe Src maps context (ρ.mono (refines' := refines') hmono) :=
  fun valid rules => rules.mono ρ hmono (source valid rules)

theorem LiteralSeedRecipe.map {Src : β → SeededFrameAtom C} {maps : FrameRecipeMaps C} {context : β}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {X : FrameAtom C} (ρ : SeedRecipe Src prepare refines X)
      {P : PacketCore Tag F n b} (hX : X.core = P) (Y : FrameAtom C)
      (M : PreparedPacketEvaluationMap P Y.core) (w : PacketRequest m n k b → ℝ)
      (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
      (hsrc : ∀ R, (prepare (M.prepare (R.raiseSideWeight (w R)))).Refines (prepare' R))
      (source : LiteralSeedRecipe Src maps context ρ) (actual : maps M) :
    LiteralSeedRecipe Src maps context (literalMapSeedRecipe ρ hX Y M w prepare' refines' hsrc) :=
  fun valid rules => rules.map ρ hX Y M w prepare' refines' hsrc (source valid rules) actual

theorem LiteralSeedRecipe.polynomial {Src : β → SeededFrameAtom C} {maps : FrameRecipeMaps C} {context : β}
    {D : PacketData C}
      {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
      {s : ℕ} (A : PacketTuple C s) (index : Fin s → ι)
      (hindex : ∀ e, (W (index e)).core = A.core e) (p : PacketPolynomial s)
      (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
      (Q : PacketRequest m n k b → PacketRequest m n k b)
      (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
      (hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R))
      (contextSource : L.contextSource = context)
      (source : ∀ e, LiteralSeedRecipe Src maps context (L.recipe (index e))) :
    LiteralSeedRecipe Src maps context
        (literalPolynomialSeedRecipe D Src prepare refines W L A index hindex p
          prepare' refines' Q hQ hQprep).val :=
  fun valid rules => rules.polynomial L A index hindex p prepare' refines' Q hQ hQprep contextSource (fun e => source e valid rules)

theorem LiteralSeedRecipe.guarded {Src : β → SeededFrameAtom C} {maps : FrameRecipeMaps C} {context : β}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {s : ℕ} (A : PacketTuple C s) (p : PacketPolynomial s)
      (ρ : SeedRecipe Src prepare refines (framePolyAtom A p))
      (source : LiteralSeedRecipe Src maps context ρ) :
    LiteralSeedRecipe Src maps context (framePolyGuardedRecipe A p ρ) :=
  fun valid rules => rules.guarded A p ρ (source valid rules)

theorem LiteralSeedRecipe.payload {Src : β → SeededFrameAtom C} {maps : FrameRecipeMaps C} {context : β}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {s : ℕ} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
      (ρ : SeedRecipe Src prepare refines (framePolyGuardedAtom A p))
      (source : LiteralSeedRecipe Src maps context ρ) :
    LiteralSeedRecipe Src maps context (framePolyPayloadRecipe A p Z ρ) :=
  fun valid rules => rules.payload A p Z ρ (source valid rules)

/-- A library built from literal recipes has one such recipe at each index. -/
def LiteralFrameLibrary {D : PacketData C} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (maps : FrameRecipeMaps C)
    (L : FrameLibraryData D Src prepare refines W) : Prop :=
  ∀ i : ι, LiteralSeedRecipe (C := C) (β := β) Src maps L.contextSource (L.recipe i)

end Hilbert16.FramePolynomial
