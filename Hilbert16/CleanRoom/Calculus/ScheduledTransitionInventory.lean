import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.ScheduledNestedCuts
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixBudget
import Hilbert16.CleanRoom.Calculus.ScheduledRestrictedNode
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionMask
import Hilbert16.Retest.PrefixSupport
/-! # The projected old factors of the two adjacent sheets

At every depth up to the parent take the union of the inventories
for the two sheets. It contains the projected factors of all children
simultaneously since their exponents agree up to the parent.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:245–306,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
  (clean sign : Bool) (j : Fin m)

def nodeProjection (r : ℕ) (γ : FlagExponent m) : Finset (FlagExponent m) :=
  insert 0 ((seriesValue_restricted symbols A sign j.castSucc clean).choose r γ ∪
    (seriesValue_restricted symbols A sign j.succ clean).choose r γ)

def nodeSelection (α : Space j.castSucc.val) : NodeSelection j where
  keep ν := ∀ r : ℕ, 0 < r → r ≤ j.val →
    cut r ν ∈ nodeProjection symbols A clean sign j r (cut r (ofPrefix j.castSucc α))
  base r _ _ := by rw [cut_zero]; exact Finset.mem_insert_self _ _
  cut_eq ν := by
    constructor <;> intro h r pos le <;> simpa only [cut_of_later le] using h r pos le

variable (α : Space j.castSucc.val)

local notation "U" => nodeSelection symbols A clean sign j α

theorem nodeSelection_parent (ρ : Reading (sourceAtlas symbols A) sign j.castSucc) :
    seriesValue symbols A clean sign j.castSucc α (ρ.restrictExponents (U).keep) =
      seriesValue symbols A clean sign j.castSucc α ρ := by
  have inv := (seriesValue_restricted symbols A sign j.castSucc clean).choose_spec α
  exact inv (U).keep (U).base (fun ν admitted r pos _ =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (admitted r pos))) ρ

theorem nodeSelection_child (a : ℝ) (ρ : Reading (sourceAtlas symbols A) sign j.succ) :
    seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 (ρ.restrictExponents (U).keep) =
      seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ρ := by
  have inv := (seriesValue_restricted symbols A sign j.succ clean).choose_spec (PacketLabel.child j α a).2
  refine inv (U).keep (U).base (fun ν admitted r pos le => ?_) ρ
  have mem := admitted r pos
  change cut r ν ∈ (seriesValue_restricted symbols A sign j.succ clean).choose r
    (cut r (ofPrefix j.succ (PacketLabel.child j α a).2)) at mem
  rw [child_exponent, cut_add, cut_unit_ge le, add_zero] at mem
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ mem)

#print axioms nodeSelection_parent
#print axioms nodeSelection_child

end Hilbert16.CleanRoom.Series
