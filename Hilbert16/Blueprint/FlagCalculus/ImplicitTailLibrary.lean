import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorTailFactory
import Hilbert16.Blueprint.FlagCalculus.RawTaylorSupport
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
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

def OldImplicitTailBasis.empty (S : RealSquarePacketSystem P) : OldImplicitTailBasis S where
  Index := PEmpty
  start := fun i => nomatch i
  atlas := fun i => nomatch i
  data := fun i => nomatch i
  PrimitiveLift := fun i => nomatch i
  primitiveLift := fun i => nomatch i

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

private abbrev ActualImplicitTailEntry {Tag : Type} {m n k q : ℕ}
    {F : FlagSignature m k} {b : Space n} {root : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b root}
    (S : RealSquarePacketSystem P) :=
  Σ start : Fin (m + 1),
    Σ atlas : LaterTailAtlas Tag F (n + q) (Fin.append b root) start,
      LaterTailData S.context atlas

/-- Finite expressions for tails supplied by a basis, by the backgrounds
or corrections, and by the original raw Taylor coefficient operation. -/
inductive ImplicitTailRecipe {Tag : Type} {m n k q : ℕ}
    {F : FlagSignature m k} {b : Space n} {root : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b root}
    {S : RealSquarePacketSystem P} (basis : OldImplicitTailBasis S) : Type where
  | basisEntry (i : basis.Index)
  | backgroundEntry (l : Fin m)
  | correctionEntry (band : Fin m) (a : ℝ) (i : Fin q)
  | coefficientEntry (old : ImplicitTailRecipe basis) (band : Fin m)
      (oldPrefix : Space band.val) (a : ℝ)

/-- Evaluate a recipe to an actual old tail and its complete later data.
Invalid coefficient labels use an existing background as a total fallback;
the library's coefficient operation is only called with valid labels. -/
private noncomputable def evaluateImplicitTailRecipe
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
    {S : RealSquarePacketSystem P} (tails : AmbientCoefficientTails S)
    (backgrounds : BackgroundTailData S.context)
    (factory : RawTaylorTailFactory S) (basis : OldImplicitTailBasis S)
    : ImplicitTailRecipe basis → ActualImplicitTailEntry S
  | .basisEntry i => ⟨basis.start i, basis.atlas i, basis.data i⟩
  | .backgroundEntry l => ⟨0, (S.context.backgroundAtlas l).asLaterTail, backgrounds l⟩
  | .correctionEntry band a i =>
      ⟨owningTailStart band, (tails band a i).atlas, (tails band a i).data⟩
  | .coefficientEntry old band oldPrefix a => by
      classical
      let oldEntry := evaluateImplicitTailRecipe tails backgrounds factory basis old
      if h : IsLaterTailLabel oldEntry.1 ⟨band.castSucc, oldPrefix⟩ then
        let selected := Classical.choice
          (factory.construct oldEntry.1 oldEntry.2.1 oldEntry.2.2 band oldPrefix h a)
        exact ⟨owningTailStart band, selected.atlas, selected.data⟩
      else
        exact ⟨0, (S.context.backgroundAtlas S.context.firstBand).asLaterTail,
          backgrounds S.context.firstBand⟩

namespace Packages

/-- Regard the actual positive background atlases as tails at depth zero.
Retain the actual correction tails and the supplied additional tails.
Close this collection under finite original raw Taylor coefficient
construction, choosing each formula's tail once before later requests.
The index can be the finite recipe syntax; every selected entry retains
the old independent atlas and its complete later packet data.
Source: 04-calculus.tex:141–158,245–402,1033–1048,1068–1105. -/
theorem packet_implicit_tail_library (S : RealSquarePacketSystem P)
    (planned : PlannedPacketEstimates S.contextData)
    (backgrounds : BackgroundTailData S.context)
    (tails : AmbientCoefficientTails S) (factory : RawTaylorTailFactory S)
    (basis : OldImplicitTailBasis S) : Nonempty (OldImplicitTailLibrary S tails basis) := by
  let evaluate := Hilbert16.Blueprint.evaluateImplicitTailRecipe
    tails backgrounds factory basis
  refine ⟨{
    Index := Hilbert16.Blueprint.ImplicitTailRecipe basis
    start := fun i => (evaluate i).1
    atlas := fun i => (evaluate i).2.1
    data := fun i => (evaluate i).2.2
    basisIndex := Hilbert16.Blueprint.ImplicitTailRecipe.basisEntry
    basis_start := by intro i; rfl
    basis_atlas := by intro i; rfl
    backgroundIndex := Hilbert16.Blueprint.ImplicitTailRecipe.backgroundEntry
    background_start := by intro l; rfl
    background_atlas := by intro l; rfl
    correctionIndex := Hilbert16.Blueprint.ImplicitTailRecipe.correctionEntry
    correction_start := by intro j a i; rfl
    correction_atlas := by intro j a i; rfl
    coefficient := by
      intro i j α h a
      exact Classical.choice (factory.construct (evaluate i).1 (evaluate i).2.1
        (evaluate i).2.2 j α h a)
    coefficientIndex := fun i j α _ a =>
      Hilbert16.Blueprint.ImplicitTailRecipe.coefficientEntry i j α a
    coefficient_start := by
      intro i j α h a
      change (evaluate (.coefficientEntry i j α a)).1 = owningTailStart j
      have h' : IsLaterTailLabel (evaluate i).1 ⟨j.castSucc, α⟩ := h
      simp [evaluate, Hilbert16.Blueprint.evaluateImplicitTailRecipe, h']
    coefficient_atlas := by
      intro i j α h a
      classical
      let chosen (hp : IsLaterTailLabel (evaluate i).1 ⟨j.castSucc, α⟩) :=
        Classical.choice (factory.construct (evaluate i).1 (evaluate i).2.1
          (evaluate i).2.2 j α hp a)
      let successful (hp : IsLaterTailLabel (evaluate i).1 ⟨j.castSucc, α⟩) :
          Hilbert16.Blueprint.ActualImplicitTailEntry S :=
        ⟨owningTailStart j, ⟨(chosen hp).atlas, (chosen hp).data⟩⟩
      let fallback : Hilbert16.Blueprint.ActualImplicitTailEntry S :=
        ⟨0, ⟨(S.context.backgroundAtlas S.context.firstBand).asLaterTail,
          backgrounds S.context.firstBand⟩⟩
      change HEq ((if hp : IsLaterTailLabel (evaluate i).1 ⟨j.castSucc, α⟩ then
        successful hp else fallback).2.1) (chosen h).atlas
      rw [dif_pos h]
  }⟩

end Packages

/-- Background entries prevent the old library from using an empty
index type: the original packet has an actual first band. -/
theorem OldImplicitTailLibrary.index_nonempty {S : RealSquarePacketSystem P}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    (L : OldImplicitTailLibrary S tails basis) : Nonempty L.Index :=
  ⟨L.backgroundIndex S.context.firstBand⟩

/-- A completed old tail library already retains the full background
data. This forgetful map does not infer the library from zero-prefix
estimates. -/
private def transportLaterTailData {d : ℕ} {c : Space d}
    {C : PacketCore Tag F d c} {a a' : Fin (m + 1)}
    {V : LaterTailAtlas Tag F d c a} {W : LaterTailAtlas Tag F d c a'}
    (ha : a = a') (hV : HEq V W) (D : LaterTailData C V) : LaterTailData C W := by
  cases ha
  cases hV
  exact D

def OldImplicitTailLibrary.backgroundTailData {S : RealSquarePacketSystem P}
    {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
    (L : OldImplicitTailLibrary S tails basis) : BackgroundTailData S.context := by
  exact fun l => transportLaterTailData (L.background_start l) (L.background_atlas l)
    (L.data (L.backgroundIndex l))

#print axioms PacketAtlas.asLaterTail
#print axioms OldImplicitTailBasis.empty
#print axioms Packages.packet_implicit_tail_library
#print axioms OldImplicitTailLibrary.index_nonempty
#print axioms OldImplicitTailLibrary.backgroundTailData

end Hilbert16.Blueprint
