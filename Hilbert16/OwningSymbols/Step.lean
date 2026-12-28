import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.FreeCore
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundDemandShape
import Hilbert16.OwningSymbols.Pending.BackgroundDemandSpec
import Hilbert16.OwningSymbols.Pending.BackgroundEvalWeaken
import Hilbert16.OwningSymbols.Pending.BackgroundGrowth
import Hilbert16.OwningSymbols.Pending.BackgroundItemFits
import Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds
import Hilbert16.OwningSymbols.Pending.BackgroundTransitions
import Hilbert16.OwningSymbols.Pending.BandAtlas
import Hilbert16.OwningSymbols.Pending.BandNonneg
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.LeafRoomSpec
import Hilbert16.OwningSymbols.Pending.OpenBackgroundDemandFloor
import Hilbert16.OwningSymbols.Pending.RestrictedAtlasFormula
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.SymbolEstimates
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# One band of the owning symbols

At a dependent node `i`, with the symbol tails of all later bands known, the
symbol `D log W_i = -D Z_{i,i}` expands on the owning fringes of band `i`.
Triangular differentiation of the flag identities expresses `D Z_{i,·}`
through the current background derivatives `D b_{i,·}`; differentiating the
band-`i` background transitions before truncation, the only unknown on the
right is `D Z_{i,i}` again, multiplied by weights `a W_i^a` with `a > 0`. The
resulting finite system `(I - E_i) D b_i = H_i` has `E_i` of strictly positive
local order; its inverse gives the coefficient tails at band `i + 1` (derivatives
of the background children, using the later symbols, finite products, and the
later shifts of the dependent scales) and the differentiated remainder.
Source: 04-calculus.tex:315–354,363–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The band-`i` expansion of a dependent symbol from the tail tools: the
coefficient tails at band `i + 1` are finite combinations of background child
tails, their independent derivatives (using the later symbols), the tails of the
later scales and the finite inverse of `I - E_i`; the band estimates are the
differentiated background transitions, the numerical inverse bound
`‖E_i‖ ≤ 1/2` on far fringes and its finite geometric remainder. Its children are
nonnegative: background children at the zero prefix and the weights of `E_i`.
Source: 04-calculus.tex:315–354,363–390. -/
theorem symbolBand_of_tools (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (hi : i.val + 1 < m)
    (hdep : i ∉ Set.range F.freeNode)
    (later : ∀ q : Fin m, i < q → ∀ slot' : ComplexDerivativeSlot (n + k),
      Nonempty (SymbolTail C D q slot'))
 :
    ∃ BD : BandData C D i hi 0 (fun sign => owningDerivativeFunction C sign i slot),
      (∀ sign a, a ∈ BD.children sign → 0 ≤ a) ∧
        ∀ BA : BandAtlas BD, Nonempty (BandRootEstimates BA) := by
  let selected := IndependentDerivatives.symbolTail_all_with_source_controls C D
  let σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot' := fun q _ s => (selected q s).choose
  have sources : LaterSlotSources C D i hi slot σ := fun q _ => (selected q slot).choose_spec
  exact ⟨symbolBandData C D i hi slot σ sources, symbolBandData_nonneg C D i hi slot σ sources,
    symbolBandEstimates C D i hi slot σ sources hdep⟩

/-- The band-`i` expansion of a dependent symbol with coefficient tails at band
`i + 1` and its band estimates. Source: 04-calculus.tex:315–354,363–390. -/
theorem symbolBand_exists (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (hi : i.val + 1 < m)
    (hdep : i ∉ Set.range F.freeNode)
    (later : ∀ q : Fin m, i < q → ∀ slot' : ComplexDerivativeSlot (n + k),
      Nonempty (SymbolTail C D q slot')) :
    ∃ BD : BandData C D i hi 0 (fun sign => owningDerivativeFunction C sign i slot),
      (∀ sign a, a ∈ BD.children sign → 0 ≤ a) ∧
        ∀ BA : BandAtlas BD, Nonempty (BandRootEstimates BA) :=
  symbolBand_of_tools C D i slot hi hdep later

/-- The last band carries no dependent node: a dependent row has a positive
coefficient at a strictly later node. Source: 02-flags.tex:33–49. -/
theorem symbolTail_lastBand (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (hlast : i.val + 1 = m)
    (hdep : i ∉ Set.range F.freeNode) : Nonempty (SymbolTail C D i slot) := by
  obtain ⟨j, hij, _, _⟩ := F.leading i hdep
  have h1 := Fin.lt_iff_val_lt_val.mp hij
  have h2 := j.isLt
  omega

/-- One band of the descending construction. Source: 04-calculus.tex:363–390. -/
theorem symbolTail_step (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k))
    (later : ∀ q : Fin m, i < q → ∀ slot' : ComplexDerivativeSlot (n + k),
      Nonempty (SymbolTail C D q slot')) :
    Nonempty (SymbolTail C D i slot) := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · exact symbolTail_free C D i slot hfree
  · by_cases hi : i.val + 1 < m
    · obtain ⟨BD, hnn, hRE⟩ := symbolBand_exists C D i slot hi hfree later
      obtain ⟨BA, hpath⟩ := bandAtlas_exists_path BD
      obtain ⟨RE⟩ := hRE BA
      obtain ⟨T, hT, hTk⟩ := tailCore_of_band BA RE
      refine ⟨{ toPacketTailCore := T, nonneg := ?_, keeps := hTk,
                zero_reachable := fun sign j hj => by
                  rw [hT]; exact hpath sign j (Fin.lt_def.mp hj) }⟩
      intro sign ν h
      rw [hT] at h
      exact bandAtlas_nonneg BA hnn sign ν h
    · exact symbolTail_lastBand C D i slot (by omega) hfree

/-- Symbol tails at every band, by descending induction on the band.
Source: 04-calculus.tex:363–390. -/
theorem symbolTail_all (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : Nonempty (SymbolTail C D i slot) := by
  suffices h : ∀ d : ℕ, ∀ i : Fin m, m - i.val ≤ d →
      ∀ slot : ComplexDerivativeSlot (n + k), Nonempty (SymbolTail C D i slot) from
    h m i (Nat.sub_le _ _) slot
  intro d
  induction d with
  | zero =>
    intro i hi
    have := i.isLt
    omega
  | succ d ih =>
    intro i hi slot
    refine symbolTail_step C D i slot (fun q hq slot' => ih q ?_ slot')
    have := Fin.lt_iff_val_lt_val.mp hq
    have := q.isLt
    omega

end Hilbert16.OwningSymbols
