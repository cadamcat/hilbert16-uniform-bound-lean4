import Mathlib.Analysis.Calculus.FDeriv.Comp
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.IndependentDerivatives.SourceControls.FreeTailTransport
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeEvaluation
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

end Hilbert16.RetestCompatibility.DerivativePassive
