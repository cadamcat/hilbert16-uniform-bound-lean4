import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.BandAtlas
import Hilbert16.OwningSymbols.Pending.BandNonneg
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.Step
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolEstimates
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeArrays
/-! # Dependent owning tails with their coefficient recursion -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A dependent node has a band after its owning band. -/
theorem dependent_has_next (j : Fin m) (hj : j ∉ Set.range F.freeNode) :
    j.val + 1 < m := by
  obtain ⟨q, hjq, _, _⟩ := F.leading j hj
  have hlt := Fin.lt_iff_val_lt_val.mp hjq
  have := q.isLt
  omega

/-- A dependent owning tail can be constructed using the supplied later
symbols while retaining its entire coefficient recursion. -/
theorem dependentTail_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hi : j.val + 1 < m)
    (hj : j ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand j hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D j hi slot σ) :
    ∃ T : SymbolTail C D j slot, ∀ sign ν,
      (T.atlas.tree.array sign).coeff ν =
        if ∀ q : Fin m, q < j → exponentCoordinates m ν q = 0 then
          ((((symbolSeries C D j hi slot σ hsource).coef
            (exponentCoordinates m ν j)).tail.atlas.tree.array sign).coeff ν)
        else 0 := by
  classical
  let BD := symbolBandData C D j hi slot σ hsource
  obtain ⟨BA, hpath⟩ := bandAtlas_exists_path BD
  obtain ⟨RE⟩ := symbolBandEstimates C D j hi slot σ hsource hj BA
  obtain ⟨T, hT, hTk⟩ := tailCore_of_band BA RE
  let Q : SymbolTail C D j slot := {
    toPacketTailCore := T
    nonneg := fun sign ν hν => by
      rw [hT] at hν
      exact bandAtlas_nonneg BA (symbolBandData_nonneg C D j hi slot σ hsource) sign ν hν
    zero_reachable := fun sign q hq => by
      rw [hT]
      exact hpath sign q (Fin.lt_def.mp hq)
    keeps := hTk }
  refine ⟨Q, ?_⟩
  intro sign ν
  change (T.atlas.tree.array sign).coeff ν = _
  rw [hT, BA.array]
  have he : (∀ (q : Fin m) (hq : q.val < j.val),
      exponentCoordinates m ν q = (0 : Space j.val) ⟨q.val, hq⟩) ↔
      ∀ q : Fin m, q < j → exponentCoordinates m ν q = 0 := by
    constructor
    · intro h q hq
      exact h q (Fin.lt_def.mp hq)
    · intro h q hq
      exact h q (Fin.lt_def.mpr hq)
  rw [if_congr he rfl rfl]
  rfl

/-- A chosen dependent tail remembers the displayed coefficient recursion. -/
def dependentTail (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hi : j.val + 1 < m)
    (hj : j ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand j hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D j hi slot σ) : SymbolTail C D j slot :=
  (dependentTail_exists C D j slot hi hj σ hsource).choose

theorem dependentTail_array (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hi : j.val + 1 < m)
    (hj : j ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand j hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k),
      SymbolTail C D q s)
    (hsource : LaterSlotSources C D j hi slot σ) (sign : Bool) (ν : Retest.FlagExponent m) :
    ((dependentTail C D j slot hi hj σ hsource).atlas.tree.array sign).coeff ν =
      if ∀ q : Fin m, q < j → exponentCoordinates m ν q = 0 then
        ((((symbolSeries C D j hi slot σ hsource).coef
          (exponentCoordinates m ν j)).tail.atlas.tree.array sign).coeff ν)
      else 0 :=
  (dependentTail_exists C D j slot hi hj σ hsource).choose_spec sign ν

/-- Retain the supplied atlas and the actual free-node tail construction.
Source: 04-calculus.tex:101–127,356–363,407–415. -/
def selectedFreeTail (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k))
    (hj : j ∈ Set.range F.freeNode) : SymbolTail C D j slot :=
  Hilbert16.IndependentDerivatives.freeSymbolTailOfAtlas C D j slot hj.choose hj.choose_spec
    (freeSymbolAtlas_exists C j slot hj.choose hj.choose_spec).some

theorem selectedFreeTail_zero (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (i : Fin n) (imaginary : Bool) (hj : j ∈ Set.range F.freeNode) :
    (selectedFreeTail C D j (Fin.castAdd k i, imaginary) hj).atlas.tree.array.IsZero := by
  exact freeAtlas_zero C j _
    (freeSymbolAtlas_exists C j (Fin.castAdd k i, imaginary) hj.choose hj.choose_spec).some
    (freeSymbolValue_ordinary i imaginary hj.choose)

end Hilbert16.RetestCompatibility.DerivativePassive
