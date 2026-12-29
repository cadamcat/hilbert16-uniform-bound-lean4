import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
/-!
# Actual old tails closed under finite implicit coefficient formulas

Every library entry is an actual smooth tail with its old packet data.
The library retains the background and implicit correction tails, and
its coefficient constructor is the complete original raw Taylor formula.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Forget only the central designation of an actual full packet atlas.
No new central function is assigned to a later smooth tail. -/
def PacketAtlas.asLaterTail {d : ℕ} {c : Space d} (C : PacketAtlas Tag F d c) :
    LaterTailAtlas Tag F d c 0 where
  tree := C.tree
  raw := C.raw
  raw_independent := fun sign α _ => C.raw_independent sign α
  earlier_zero := by
    intro sign ν _ j hj
    exact False.elim (Nat.not_lt_zero _ hj)
  coefficient := C.coefficient
  terminal_identity := fun sign ν r x _ => C.terminal_identity sign ν r x
  absent_raw := fun sign j α a _ => C.absent_raw sign j α a

/-- Full recursive data for each actual background atlas, at every
prefix. Zero-prefix background transitions alone do not supply these
later transitions. Each tail retains the old packet as its source chart.
Source: 03-separation.tex:62–76,132–147;
04-calculus.tex:101–127,141–158,325–336. -/
def BackgroundTailData (C : PacketCore Tag F n b) : Type 1 :=
  ∀ l : Fin m, LaterTailData C (C.backgroundAtlas l).asLaterTail

/-- Additional original tails are accompanied by their actual old data.
This may be empty when only the solved graph and its backgrounds are needed. -/
structure OldImplicitTailBasis (S : RealSquarePacketSystem P) where
  Index : Type
  start : Index → Fin (m + 1)
  atlas : ∀ i, LaterTailAtlas Tag F (n + q) (Fin.append b root) (start i)
  data : ∀ i, LaterTailData S.context (atlas i)
  PrimitiveLift : Index → Type
  primitiveLift : ∀ i, Tag → PrimitiveLift i

/-- The old, independent-input finite grammar. All entries retain genuine
tails and their quantitative data; every coefficient entry is tied to
its fixed actual finite formula by two local lifted inclusions.
Source: 04-calculus.tex:245–402,1033–1048,1068–1105. -/
structure OldImplicitTailLibrary (S : RealSquarePacketSystem P)
    (tails : AmbientCoefficientTails S) (basis : OldImplicitTailBasis S) where
  Index : Type
  start : Index → Fin (m + 1)
  atlas : ∀ i, LaterTailAtlas Tag F (n + q) (Fin.append b root) (start i)
  data : ∀ i, LaterTailData S.context (atlas i)
  basisIndex : basis.Index → Index
  basis_start : ∀ i, start (basisIndex i) = basis.start i
  basis_atlas : ∀ i, HEq (atlas (basisIndex i)) (basis.atlas i)
  backgroundIndex : Fin m → Index
  background_start : ∀ l, start (backgroundIndex l) = 0
  background_atlas : ∀ l,
    HEq (atlas (backgroundIndex l)) (S.context.backgroundAtlas l).asLaterTail
  correctionIndex : Fin m → ℝ → Fin q → Index
  correction_start : ∀ j a i, start (correctionIndex j a i) = owningTailStart j
  correction_atlas : ∀ j a i, HEq (atlas (correctionIndex j a i)) (tails j a i).atlas
  coefficient : ∀ (i : Index) (j : Fin m) (α : Space j.val),
    IsLaterTailLabel (start i) ⟨j.castSucc, α⟩ → ∀ a : ℝ,
      RawTaylorCoefficientTail S (atlas i) j α a
  coefficientIndex : ∀ (i : Index) (j : Fin m) (α : Space j.val),
    IsLaterTailLabel (start i) ⟨j.castSucc, α⟩ → ℝ → Index
  coefficient_start : ∀ i j α h a, start (coefficientIndex i j α h a) = owningTailStart j
  coefficient_atlas : ∀ i j α h a,
    HEq (atlas (coefficientIndex i j α h a)) (coefficient i j α h a).atlas

namespace Packages

end Packages

end Hilbert16.Blueprint
