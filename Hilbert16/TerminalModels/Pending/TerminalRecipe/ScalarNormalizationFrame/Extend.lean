import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FrameExtendMap
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FrameMaps.Pending.FramePolynomialFamily
import Hilbert16.FrameMaps.Pending.LibraryReindex
import Hilbert16.RawPackets.Scalar
/-! # Extending a frame library by selected monomials

The monomials of a finite raw tuple join the library one map at a time.
Source: `03-separation.tex:149–204`; `04-calculus.tex:245–313,407–429`.
-/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets

/-- Reflexivity of the refinement of requests (all fourteen clauses are inclusions or inequalities). -/
theorem frame_refines_self {m n k : ℕ} {b : Space n} (A : PacketRequest m n k b) :
    A.Refines A :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

/-- The equivalence `ι ⊕ Fin (r + 1) ≃ Option (ι ⊕ Fin r)` sending the last index to `none`. -/
def frameSuccEquiv (ι : Type) (r : ℕ) : ι ⊕ Fin (r + 1) ≃ Option (ι ⊕ Fin r) where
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

/-- Finitely many packets with full maps from library members join one frame library: the library
extended by all the maps, over `Sum.elim W Y`, at a preparation containing the old one. The
induction adds one map at a time (`FrameLibraryData.extend_map`) and reindexes along
`frameSuccEquiv`. -/
theorem frame_extend_monomials {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C} (r : ℕ) :
    ∀ {prepare : PacketRequest m n k b → PacketRequest m n k b}
      {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
      {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
      (c : Fin r → ι) (P : Fin r → PacketCore Tag F n b) (hc : ∀ j, (W (c j)).core = P j)
      (Y : Fin r → FrameAtom C) (M : ∀ j, PreparedPacketEvaluationMap (P j) (Y j).core)
      (hM : ∀ j, PreparedScaleLossTransport (M j))
      (hYcutoff : ∀ j c r s, ((Y j).core.cutoff c).value r = ((Y j).core.cutoff c).value s),
      ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
        (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
          Nonempty (FrameLibraryData D Src prepare' refines' (Sum.elim W Y)) := by
  induction r with
  | zero =>
    intro prepare refines ι W L c P hc Y M hM hYcutoff
    refine ⟨prepare, refines, fun R => frame_refines_self _, ?_⟩
    have hfun : Sum.elim W Y = fun i' => W (Equiv.sumEmpty ι (Fin 0) i') := by
      funext x
      rcases x with i | j
      · rfl
      · exact j.elim0
    rw [hfun]
    exact FrameMaps.frameLibraryData_reindex L (Equiv.sumEmpty ι (Fin 0))
  | succ r ih =>
    intro prepare refines ι W L c P hc Y M hM hYcutoff
    obtain ⟨prep₁, ref₁, h₁, ⟨L₁⟩⟩ := ih L (fun j => c j.castSucc) (fun j => P j.castSucc)
      (fun j => hc j.castSucc) (fun j => Y j.castSucc) (fun j => M j.castSucc)
      (fun j => hM j.castSucc) (fun j => hYcutoff j.castSucc)
    obtain ⟨prep₂, ref₂, h₂, ⟨L₂, -⟩⟩ := FrameLibraryData.extend_map L₁
      (Sum.inl (c (Fin.last r))) (hc (Fin.last r)) (Y (Fin.last r)) (M (Fin.last r))
      (hM (Fin.last r)) (hYcutoff (Fin.last r)) (M (Fin.last r)).growthControlInvariant
      (by
        unfold FrameLibraryData.GrowthControlInvariant
        exact ⟨L₁.growthBound_sameShape, L₁.contextGrowthBound_sameShape⟩)
    refine ⟨prep₂, ref₂, fun R => (h₁ R).trans (h₂ R).1, ?_⟩
    have hfun : Sum.elim W Y = fun x => (fun o => Option.elim o (Y (Fin.last r))
        (Sum.elim W (fun j => Y j.castSucc))) (frameSuccEquiv ι r x) := by
      funext x
      rcases x with i | j
      · rfl
      · cases j using Fin.lastCases with
        | last => simp [frameSuccEquiv]
        | cast j' => simp [frameSuccEquiv]
    rw [hfun]
    exact FrameMaps.frameLibraryData_reindex L₂ (frameSuccEquiv ι r)

end Hilbert16.TerminalModels.TerminalRecipe
