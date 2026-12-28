import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.StructuralList
/-! # The lift hypothesis for a member of the common center family

Read the generator bounds at the center hit on the selected
clock. Use the same powers for every member when changing from
the common width to its prescribed transverse power.
Source: `05-elimination.tex:233–252,403–435,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Factors.moderate.smaller_scale {m : ℕ} {ν : Space m} {a : ℕ → Space m}
    {s w : ℕ → ℝ} (paid : moderate ν a w) (units : ∀ᶠ i in atTop, 0 < s i ∧ s i ≤ w i) :
    moderate ν a s := by
  obtain ⟨B, bound⟩ := paid
  refine ⟨B, ?_⟩
  filter_upwards [bound, units] with i hi hu
  have le := pow_le_pow_left₀ hu.1.le hu.2 B
  exact ⟨le.trans hi.1, le.trans hi.2⟩

namespace LiftRequest

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {fixed : PrefixData J}
  (R : LiftRequest X I L)

theorem transverse_le_width (calculus : Packages.FormulaPacketClosure source) :
    ∀ᶠ i in atTop, 0 < R.referenceTransverse i ∧
      R.referenceTransverse i ≤ R.referenceWidth i ∧ R.referenceTransverse i ≤ 1 := by
  obtain ⟨pos, tend⟩ := R.selected_width_limits calculus
  filter_upwards [pos, tend.eventually (ge_mem_nhds one_pos), (R.reference_scale calculus).1]
    with i hi hw hs
  have le := pow_le_pow_of_le_one hi.le hw R.power_pos
  rw [pow_one] at le
  exact ⟨hs.1, le, hs.2⟩

theorem moderate_of_controlled (calculus : Packages.FormulaPacketClosure source)
    (regular : L.Regular)
    (controlled : L.Controlled fixed R.centerClockWidth (max order 2 + 1) none) :
    R.Moderate (fixed.powers fixed.shape.length).smallerScale order := by
  obtain ⟨_, prefixes, _, _, bounds⟩ := controlled
  have clock : C.hitScale R.centerClockWidth = R.referenceWidth := funext R.centerClockWidth_at
  have unit := R.transverse_le_width calculus
  rw [clock] at bounds
  refine ⟨regular, bounds.smaller_scale unit, ?_⟩
  have pos : ∀ᶠ i in atTop, 0 ≤ C.hitScale R.centerClockWidth i := by
    rw [clock]
    exact unit.mono fun _ h => h.1.le.trans h.2.1
  intro γ charged
  have bound := prefixes.moderate_at_hit pos γ charged
  rw [show R.centerClockWidth ∘ J.indexAt D C.earlier = R.referenceWidth from clock] at bound
  exact bound.smaller_scale (unit.mono fun _ h => ⟨h.1, h.2.1⟩)

#print axioms Factors.moderate.smaller_scale
#print axioms transverse_le_width
#print axioms moderate_of_controlled

end LiftRequest
end Hilbert16.CleanRoom
