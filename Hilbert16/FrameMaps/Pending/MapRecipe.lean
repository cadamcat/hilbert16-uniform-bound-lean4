import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
/-! # The source-seed recipe of a packet given by a map

Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Sources: those of `ρc`, `sourceCount := ρc.sourceCount`, `source := ρc.source`,
`σ := Equiv.refl _`, the source clause `rfl`.
Result at `(R', O, hPO)`, `T`, `E`, `Es`, `hEs`: let `R'' := R'.raiseSideWeight (w R')`, `R₁ := M.prepare R''`,
`h₁ : (prepare R₁).Refines O := (hsrc R').trans hPO` and `hR₁O : R₁.Refines O := (refines R₁).trans h₁`. The
source's result `ρc.target R₁ O h₁ T E Es hEs` is an evaluation of `X.core` on the test `T` weakened to
`R₁.frameOverlay O`. Since `R₁` refines its own frame overlay on `O`, `M.evaluateOn R'' (R₁.frameOverlay O)` applies
to it, giving an evaluation of `Y.core` on `T` weakened to `R''.overlay (R₁.frameOverlay O)` (nested weakenings of
one test are one weakening, `PacketTest.weaken_trans` is `rfl`). Both that request and `R'.frameOverlay O` carry the
backstep of `O`, so `PacketEvaluation.ofWeakenLabels` (PreparedWeakening.lean:17; the labels, uses, transitions and
words of `R'.frameOverlay O` are those of `R'`, hence of `R''`: `Subset.rfl`, `fun _ h => h`) places it on
`R'.frameOverlay O`. `target_lifts`: `M.evaluateOn_lift`, the weakenings keep `lift`, and `ρc.target_lifts … hEs`.
Seeds: given `hρc : FrameStateSeeds D Src prepare refines ρc` and a history `h`, take its `Es` unchanged (same
sources, `σ = refl`); `Good` and the lifts are the same statements.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/

/-- A request refining `O` refines its own frame overlay on `O`: the finite demands of the frame
overlay are those of the request itself, and the other controls are those of `O`. -/
private theorem refines_frameOverlay_self {R O : PacketRequest m n k b} (h : R.Refines O) :
    R.Refines (R.frameOverlay O) := by
  rcases h with ⟨_, hj, _, hu, hw, he, ht, _, hjet, hTaylor, hb, hs, hg⟩
  exact ⟨Finset.Subset.refl _, hj, Finset.Subset.refl _, fun _ h => h, hw, he, fun _ h => h,
    Finset.Subset.refl _, hjet, hTaylor, hb, hs, hg⟩

/-- **A recipe through a map.** For a source recipe `ρc` of a packet whose core is the map's source, and a
preparation containing the library's preparation of the map's preparation of each raised request, the packet `Y` has
a recipe with the same sources (and seeds whenever `ρc` has them): its result applies the map to the source's result
at the map's preparation of the request with the side weight raised by `w`.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
def literalMapSeedRecipe {C : PacketCore Tag F n b} {β : Type}
    {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {X : FrameAtom C} (ρc : SeedRecipe Src prepare refines X)
    {P : PacketCore Tag F n b} (hX : X.core = P) (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (w : PacketRequest m n k b → ℝ)
    (prepare' : PacketRequest m n k b → PacketRequest m n k b)
    (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
    (hsrc : ∀ R, (prepare (M.prepare (R.raiseSideWeight (w R)))).Refines (prepare' R)) :
    SeedRecipe Src prepare' refines' Y := by
  subst hX
  let tgt : ∀ (R' O : PacketRequest m n k b) (hPO : (prepare' R').Refines O)
      (T : PacketTest F n b O) (E : PacketEvaluation C T)
      (Es : ∀ x, PacketEvaluation (Src (ρc.source x)).core T),
      (∀ x sign j, (Es x).lift sign j = E.lift sign j) →
      PacketEvaluation Y.core
        (T.weaken (PacketRequest.frameOverlay_refines_right ((refines' R').trans hPO))) :=
    fun R' O hPO T E Es hEs =>
      have h₁ : (prepare (M.prepare (R'.raiseSideWeight (w R')))).Refines O :=
        (hsrc R').trans hPO
      have hR₁O : (M.prepare (R'.raiseSideWeight (w R'))).Refines O :=
        (refines _).trans h₁
      have hX : ((M.prepare (R'.raiseSideWeight (w R'))).frameOverlay O).Refines O :=
        PacketRequest.frameOverlay_refines_right ((refines _).trans h₁)
      have hPO' : (M.prepare (R'.raiseSideWeight (w R'))).Refines
          ((M.prepare (R'.raiseSideWeight (w R'))).frameOverlay O) :=
        refines_frameOverlay_self hR₁O
      PacketEvaluation.ofWeakenLabels
        ((PacketRequest.overlay_refines_right
          ((M.refines (R'.raiseSideWeight (w R'))).trans hPO')).trans hX)
        (PacketRequest.frameOverlay_refines_right ((refines' R').trans hPO))
        (Finset.Subset.refl _)
        (fun _ h => h)
        (le_of_eq rfl)
        (M.evaluateOn (R'.raiseSideWeight (w R')) _ hPO' (T.weaken hX)
          (ρc.target _ O h₁ T E Es hEs))
  have tgt_lifts : ∀ (R' O : PacketRequest m n k b) (hPO : (prepare' R').Refines O)
      (T : PacketTest F n b O) (E : PacketEvaluation C T)
      (Es : ∀ x, PacketEvaluation (Src (ρc.source x)).core T)
      (hEs : ∀ x sign j, (Es x).lift sign j = E.lift sign j) (sign : Bool) (j : Fin m),
      (tgt R' O hPO T E Es hEs).lift sign j = E.lift sign j := by
    intro R' O hPO T E Es hEs sign j
    have h₁ : (prepare (M.prepare (R'.raiseSideWeight (w R')))).Refines O :=
      (hsrc R').trans hPO
    have hR₁O : (M.prepare (R'.raiseSideWeight (w R'))).Refines O :=
      (refines _).trans h₁
    have hPO' : (M.prepare (R'.raiseSideWeight (w R'))).Refines
        ((M.prepare (R'.raiseSideWeight (w R'))).frameOverlay O) :=
      refines_frameOverlay_self hR₁O
    have hM := congrFun (congrFun (M.evaluateOn_lift (R'.raiseSideWeight (w R')) _ hPO'
      (T.weaken (PacketRequest.frameOverlay_refines_right ((refines _).trans h₁)))
      (ρc.target _ O h₁ T E Es hEs)) sign) j
    exact hM.trans (ρc.target_lifts _ O h₁ T E Es hEs sign j)
  exact ⟨ρc.sourceCount, ρc.source, tgt, tgt_lifts⟩
/-- The literal map recipe preserves the source indices and state seeds. -/
theorem literalMapSeedRecipe_sources {C : PacketCore Tag F n b} (D : PacketData C) {β : Type}
    {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {X : FrameAtom C} (ρc : SeedRecipe Src prepare refines X)
    {P : PacketCore Tag F n b} (hX : X.core = P) (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (w : PacketRequest m n k b → ℝ)
    (prepare' : PacketRequest m n k b → PacketRequest m n k b)
    (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
    (hsrc : ∀ R, (prepare (M.prepare (R.raiseSideWeight (w R)))).Refines (prepare' R)) :
    let ρ := literalMapSeedRecipe ρc hX Y M w prepare' refines' hsrc
    ∃ (σ : Fin ρc.sourceCount ≃ Fin ρ.sourceCount),
      (∀ y, ρ.source (σ y) = ρc.source y) ∧
        (FrameStateSeeds D Src prepare refines ρc → FrameStateSeeds D Src prepare' refines' ρ) := by
  subst hX
  exact ⟨Equiv.refl _, fun _ => rfl, fun h => h⟩

/-- The selected map provides a seed recipe on the extended preparation. -/
theorem seedRecipe_map_exists {C : PacketCore Tag F n b} (D : PacketData C) {β : Type}
    {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {X : FrameAtom C} (ρc : SeedRecipe Src prepare refines X)
    {P : PacketCore Tag F n b} (hX : X.core = P) (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (w : PacketRequest m n k b → ℝ)
    (prepare' : PacketRequest m n k b → PacketRequest m n k b)
    (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
    (hsrc : ∀ R, (prepare (M.prepare (R.raiseSideWeight (w R)))).Refines (prepare' R)) :
    ∃ (ρ : SeedRecipe Src prepare' refines' Y) (σ : Fin ρc.sourceCount ≃ Fin ρ.sourceCount),
      (∀ y, ρ.source (σ y) = ρc.source y) ∧
        (FrameStateSeeds D Src prepare refines ρc → FrameStateSeeds D Src prepare' refines' ρ) := by
  obtain ⟨σ, source, seeds⟩ := literalMapSeedRecipe_sources D ρc hX Y M w prepare' refines' hsrc
  exact ⟨literalMapSeedRecipe ρc hX Y M w prepare' refines' hsrc, σ, source, seeds⟩

end Hilbert16.FrameMaps
