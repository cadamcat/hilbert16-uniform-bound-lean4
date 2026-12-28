import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.Pending.FirstLeafPlan
import Hilbert16.Separation.Pending.FirstLeafRooms
import Hilbert16.Separation.Pending.FirstLeafSeedRequest
import Hilbert16.Separation.Pending.FirstLeafTargetWindowExists
import Hilbert16.Separation.Pending.FirstLeafTerminalRoom
import Hilbert16.Separation.Pending.TargetsAlong
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
/-!
# The first-leaf target plan from the common core

Finite requests are planned with an ordinary room inside a compact part of the coefficient
domains. Every receding target sequence of such a request is passed through by a controlled
family of selected histories that is slow on a common strip (the packet clause
`PacketSlowTargetFamilies`); the common core gives one controlled terminal family; a further
subsequence makes the ordinary targets converge, and the slow strips give the ordinary window.
The normalized central values are the exact finite-chain normalizations.
Source: 03-separation.tex:228–235,1128–1147,1288–1299,1335–1427; 04-calculus.tex:704–790.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The first-leaf target plan exists given the successor clause and the aimed slow families.
Source: 03-separation.tex:228–235,1128–1147,1288–1299,1335–1427; 04-calculus.tex:704–790. -/
theorem firstLeafTargetPlan_of_clauses (D : PacketData C) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν)
    (germs : (C.tree.array true).coeff ν = (C.tree.array false).coeff ν)
    (successors : PacketSuccessorFamilies D) (slow : PacketSlowTargetFamilies D) :
    Nonempty (FirstLeafTargetPlan C D ν) := by
  classical
  obtain ⟨r, hr, hroom, hitemRoom⟩ := exists_first_leaf_rooms C ν first
  set K : Set (ComplexSpace n) := Metric.closedBall (fun j => (b j : ℂ)) r with hKdef
  have hKcompact : IsCompact K := isCompact_closedBall _ _
  have hKnhds : K ∈ 𝓝 (fun j => (b j : ℂ)) := Metric.closedBall_mem_nhds _ hr
  obtain ⟨R₀, hR₀joins, hR₀K⟩ := exists_first_leaf_seed_request K hKnhds
  obtain ⟨plan, hplan⟩ := exists_first_leaf_plan D R₀
  have hjoins : (D.plan R₀).working.retainedJoins = ∅ :=
    (D.pathSupply.initial_joins R₀).trans hR₀joins
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩ := (D.plan R₀).refines
  have hroomK : (D.plan R₀).working.ordinary.larger ⊆ K := hlarger.trans hR₀K
  have hbudget : (exponentCoordinates m ν) (packetLastBand C) <
      max 0 (childBudget ((exponentCoordinates m ν) (packetLastBand C))) + 1 := by
    set a := (exponentCoordinates m ν) (packetLastBand C) with hdef
    unfold childBudget
    rcases le_or_gt 0 a with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : (0 : ℝ) ≤ a + 1)]
      linarith
    · rw [max_eq_right h.le, zero_add, max_eq_right (by linarith : (0 : ℝ) ≤ 1)]
      linarith
  have hKcoef : K ⊆ (C.coefficient true (exponentCoordinates m ν)).domain := by
    have h := hroom.1 true ((exponentCoordinates m ν) (packetLastBand C)) (Or.inl rfl) hbudget.le
    rwa [Function.update_eq_self] at h
  refine ⟨plan, fun R => ?_, ?_⟩
  · exact (hplan R).trans
      (subset_closure.trans
        ((D.plan R₀).working.ordinary.closure_inside.trans (hroomK.trans hKcoef)))
  · intro R T indices hind
    obtain ⟨φ, hφ, hindices⟩ := Filter.strictMono_subseq_of_tendsto_atTop hind
    obtain ⟨T₁, hT₁point, hT₁lift⟩ :=
      exists_targets_along T (hplan R) (indices ∘ φ) hindices
    obtain ⟨σ, lead, S, hσ, hlead, hlead_top, anchored, hinput, hlifts, hslow, -, hcert⟩ :=
      slow 0 Fin.elim0 R₀ T₁ (fun _ e => e.elim0)
    exact exists_first_leaf_target_window D ν first successors R₀ hjoins K hKcompact hroomK
      hroom hitemRoom T indices φ hφ hindices T₁ hT₁point hT₁lift σ hσ lead hlead hlead_top S hcert
      anchored hinput hlifts hslow

end Hilbert16.Separation
