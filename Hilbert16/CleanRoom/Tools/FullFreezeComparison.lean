import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.TrackedRegime
/-! # Restricting the replay comparison to the whole free family

The calibration freezes every retained free input. Its scalar estimates
follow by restricting the comparison on the chosen slice to that smaller
slice, where the full derivatives have the same bounds.
Source: `05-elimination.tex:319–332,383–400,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {pw order loss : ℕ}
  {s t : ℕ → Set (Space N)} {f g : ℕ → Space N → ℝ}

private theorem near_smaller_slice (h : NearIn a ρ pw t order loss f g)
    (sub : ∀ i, s i ⊆ t i) : NearIn a ρ pw s order loss f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  exact ⟨c, K, hc, hK, ev.mono fun i hi x hx => hi x ⟨hx.1, sub i hx.2⟩⟩

private theorem grow_smaller_slice (h : GrowIn a ρ pw t order loss f)
    (sub : ∀ i, s i ⊆ t i) : GrowIn a ρ pw s order loss f := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  exact ⟨c, K, hc, hK, ev.mono fun i hi x hx => hi x ⟨hx.1, sub i hx.2⟩⟩

variable {T : Type} {m n k e r budget cnt l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E U : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {time : ℕ → ℕ} {w : ℕ → ℝ}
  {old : J.Earlier U} {after : U.Earlier D} {fr : Fin l → Fin X.k}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

theorem comparedSel.full_freeze (h : R.comparedSel fr V old after p proj time w pw budget γ) :
    R.compared V old after p proj time w pw budget γ := by
  have sub := fun i => frozenSlice_subset_comp V.oldFree fr E.anchors.point i
  obtain ⟨ret, clk, strict, idx, keep, low, align, lim, unit, slots, inputs⟩ := h
  obtain ⟨base, monomial, track, inside, center, slot, factor⟩ := slots
  refine ⟨ret, clk, strict, idx, keep, low, align, lim, unit, ?_, ?_⟩
  · refine ⟨base, monomial, track, inside.slice_mono sub, center.slice_mono sub, ?_, ?_⟩
    · intro o A fit j
      obtain ⟨near, grow⟩ := slot o A fit j
      exact ⟨near_smaller_slice near sub, grow_smaller_slice grow sub⟩
    · intro o A fit j
      obtain ⟨near, grow⟩ := factor o A fit j
      exact ⟨near_smaller_slice near sub, grow_smaller_slice grow sub⟩
  · intro o A fit j
    exact near_smaller_slice (inputs o A fit j) sub

#print axioms comparedSel.full_freeze

end Hilbert16.CleanRoom.LiftRequest
