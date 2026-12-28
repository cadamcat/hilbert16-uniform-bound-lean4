import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.ScheduledRestrictedNode
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionInventory
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionMask
/-! # Finite old transition demands with controlled projections

Only the demands on retained exponents are passed to the actual node.
On the restricted readings, the omitted demands hold identically and
the entire differentiated expression agrees with its original value.
Source: `04-calculus.tex:95–109,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)}
  (clean : Bool) {sign : Bool} {j : Fin m}
  {gain c : ℝ} (gain0 : 0 < gain) (c0 : 0 < c) (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g)

include gain0 c0 low in
theorem restricted_transition_demands (α : Space j.castSucc.val) {cutoff : ℝ} {G : Finset ℝ}
    (complete : ∀ a < cutoff, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ G) :
    ∃ t : Finset (OldItem m q),
      (∀ o ∈ t, (nodeSelection symbols A clean sign j α).keep o.exponent) ∧
      ∀ B : ℝ, B < cutoff → ∀ N : ℕ, ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Within t) ∧
      ∀ z : NodePoint symbols A sign j, z.Exact → (∀ d ∈ D, z.Meets clean gain c d) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          Small (fun y => seriesValue symbols A clean sign j.castSucc α z.here (z.inner y) -
            ∑ a ∈ G, Complex.exp (-(a : ℂ) * z.rate (z.inner y)) *
              seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 z.next (z.outer y)) z.point w B z.scale := by
  classical
  let U := nodeSelection symbols A clean sign j α
  obtain ⟨t, stage⟩ := transition_demands_below clean gain0 c0 low α complete
  refine ⟨t.filter fun o => U.keep o.exponent, fun o ho => (Finset.mem_filter.mp ho).2,
    fun B deeper N => ?_⟩
  obtain ⟨D, within, pays⟩ := stage B deeper N
  refine ⟨D.filter fun d => ∀ o ∈ d.item, U.keep o.exponent, ?_, ?_⟩
  · intro d hd o ho
    obtain ⟨mem, kept⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨within d mem o ho, kept o ho⟩
  · intro z hz hD w hw
    have result := pays (U.restrict z) (U.exact_restrict z hz) (fun d hd =>
      U.meets z d fun keep => hD d (Finset.mem_filter.mpr ⟨hd, keep⟩)) w hw
    simp only [U, NodeSelection.restrict, nodeSelection_parent, nodeSelection_child] at result
    exact result

#print axioms restricted_transition_demands

end Hilbert16.CleanRoom.Series
