import Mathlib.Analysis.Calculus.FDeriv.Comp
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FlagRefinement
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeConstruction
/-! # Zero ordinary derivative arrays at free nodes -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OwningSymbols Filter Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A free-symbol atlas of value zero has zero terminal germs. -/
theorem freeAtlas_zero (C : PacketCore Tag F n b) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) {c : ℂ}
    (V : FreeSymbolAtlas C j slot c) (hc : c = 0) :
    V.atlas.tree.array.IsZero := by
  intro sign ν
  suffices h : (V.atlas.tree.array sign).coeff
      (exponentOfCoordinates m (exponentCoordinates m ν)) = 0 by
    simpa only [exponentOfCoordinates_coordinates] using h
  apply Subtype.ext
  rw [← (V.atlas.coefficient sign (exponentCoordinates m ν)).coefficient_germ]
  apply Germ.coe_eq.mpr
  let a := V.atlas.coefficient sign (exponentCoordinates m ν)
  have hcont : Continuous (fun t : Space n => fun l => (t l : ℂ)) :=
    continuous_pi fun l => Complex.continuous_ofReal.comp (continuous_apply l)
  have ht : ∀ᶠ t in 𝓝 b, (fun l => (t l : ℂ)) ∈ a.domain :=
    hcont.continuousAt.preimage_mem_nhds (a.domain_open.mem_nhds a.contains_germ)
  filter_upwards [ht] with t ht
  let α := PacketLabel.leaf m (exponentCoordinates m ν)
  have hα : α ≠ (⟨j.castSucc, 0⟩ : PacketLabel m) := by
    intro h
    have hv := congrArg (fun q : PacketLabel m => q.1.val) h
    change m = j.val at hv
    have := j.isLt
    omega
  obtain ⟨r, _, hr⟩ := V.other_cover sign α hα (C.realLift 0)
  let x : ComplexSpace (n + k) := Fin.append (fun l => (t l : ℂ)) 0
  have hx : x ∈ (V.atlas.raw sign α).domain r := by rw [hr]; trivial
  have hz : (V.atlas.raw sign α).value r x = 0 := by
    simpa [hc] using V.other_value sign α hα r x
  have hterm := V.atlas.terminal_identity sign (exponentCoordinates m ν) r x hx
    (by simpa [x, a] using ht)
  simpa [x, a] using hterm.symm.trans hz

/-- An ordinary slot cannot read an independent free coordinate. -/
theorem freeSymbolValue_ordinary (i : Fin n) (imaginary : Bool) (l : Fin k) :
    freeSymbolValue (Fin.castAdd k i, imaginary) l = 0 := by
  have hne : Fin.natAdd n l ≠ Fin.castAdd k i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    have := i.isLt
    omega
  simp [freeSymbolValue, hne]

/-- Free-node owning symbols in an ordinary direction can be chosen with
zero arrays, retaining their actual symbols on every current room. -/
theorem freeSymbol_zero_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (l : Fin k) (i : Fin n) (imaginary : Bool) :
    ∃ S : OwningDerivativeSymbol C (F.freeNode l) (Fin.castAdd k i, imaginary),
      S.atlas.tree.array.IsZero := by
  let slot : ComplexDerivativeSlot (n + k) := (Fin.castAdd k i, imaginary)
  obtain ⟨V⟩ := freeSymbolAtlas_exists C (F.freeNode l) slot l rfl
  obtain ⟨T, hT⟩ := FreeSymbols.tail_with_atlas C D (F.freeNode l) slot l rfl V
  refine ⟨T.toSymbol, ?_⟩
  change T.atlas.tree.array.IsZero
  rw [hT]
  have hc : freeSymbolValue slot l = 0 := freeSymbolValue_ordinary i imaginary l
  exact freeAtlas_zero C (F.freeNode l) slot V hc

end Hilbert16.RetestCompatibility.DerivativePassive
