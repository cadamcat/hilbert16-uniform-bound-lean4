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
import Hilbert16.CleanRoom.TrackedRegime
/-! # Restricting a finite comparison to a smaller order and accuracy

Each step of the replay uses only part of the estimates from the
preceding position. The inputs, selected indices and cut power
are unchanged when the remaining budget is decreased.
Source: `05-elimination.tex:264–281,307–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r small budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space U.m}

theorem SlotsTrack.mono {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
    {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW} {k₁ : ℕ} {freeW : Fin k₁ → Fin KW}
    {γs : Fin cnt → Space MU}
    (h : SlotsTrack YU BU YW BW σ τF freeW ρ time pw budget γs) (le : small ≤ budget) :
    SlotsTrack YU BU YW BW σ τF freeW ρ time pw small γs := by
  obtain ⟨base, mono, track, here, there, slots, factors⟩ := h
  exact ⟨base, mono, track, here, there, fun o a h => slots o a (h.trans le),
    fun o a h => factors o a (h.trans le)⟩

theorem LiftRequest.compared.mono (h : R.compared V old after p proj time ρ pw budget γ)
    (le : small ≤ budget) : R.compared V old after p proj time ρ pw small γ := by
  obtain ⟨retain, clock, strict, idx, hp, lower, aligned, lim, unit, slots, inputs⟩ := h
  exact ⟨retain, clock, strict, idx, hp, lower, aligned, lim, unit, slots.mono le,
    fun o a h => inputs o a (h.trans le)⟩

#print axioms SlotsTrack.mono
#print axioms LiftRequest.compared.mono

end Hilbert16.CleanRoom
