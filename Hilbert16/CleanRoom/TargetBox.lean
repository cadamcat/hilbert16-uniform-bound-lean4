import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ModifiedTargets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CommonProduct
import Hilbert16.EliminationCharts.PacketRestrictionComposition
/-! # A single ordinary box along every admissible free target sequence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Target

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.AnalyticOperations
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore T F n b} {R : PacketRequest m n k b}

/-- If an assertion holds eventually on every target of one
fixed request, it holds on a fixed ordinary ball on every free
tail. Otherwise choose a bad ordinary input for each exception.
Those changed inputs admit a genuine target subsequence.
Source: `04-calculus.tex:34–77,561–586,607–652`. -/
theorem uniform_box (P : Space (n+k) → Prop)
    (test : ∀ A : PacketTargets C R, ∀ᶠ j in atTop, P (A.point j)) :
    ∃ r : ℝ, 0 < r ∧ ∀ {S : PacketRequest m n k b} (A : PacketTargets C S),
      ∀ᶠ j in atTop, ∀ t ∈ ball b r, P (Fin.append t (packetFreeInput (A.point j))) := by
  classical
  have continuous : Continuous (fun t : Space n => fun i => (t i : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have room := (continuous.tendsto b).eventually
    (R.ordinary.smaller_open.mem_nhds R.ordinary.contains_germ)
  obtain ⟨r,pos,inside⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (C.ordinaryDomain_open.mem_nhds C.ordinary_contains) room)
  refine ⟨r,pos,?_⟩
  intro S A
  by_contra absent
  obtain ⟨σ,strict,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp absent)
  have counter (j : ℕ) : ∃ t ∈ ball b r, ¬ P (Fin.append t (packetFreeInput (A.point (σ j)))) :=
    by
      obtain ⟨t,no⟩ := not_forall.mp (bad j)
      exact ⟨t,not_imp.mp no⟩
  choose t ht missed using counter
  let x := fun j => Fin.append (t j) (packetFreeInput (A.point (σ j)))
  have dom (j) : x j ∈ C.realDomain := by
    apply (C.real_domain_product _).mpr
    simp only [x,Fin.append_left,Fin.append_right]
    exact ⟨(inside (ht j)).1,((C.real_domain_product _).mp (A.point_admissible (σ j))).2⟩
  have free (j i) : x j (Fin.natAdd n i) = (A.flag.reindex σ strict).scale j (F.freeNode i) := by
    rw [show x j (Fin.natAdd n i) = A.point (σ j) (Fin.natAdd n i) from Fin.append_right _ _ _]
    exact A.point_natAdd_eq_scale (σ j) i
  have valid (j) : (fun i => (x j (Fin.castAdd k i) : ℂ)) ∈ R.ordinary.smaller := by
    simp only [x,Fin.append_left]
    exact (inside (ht j)).2
  obtain ⟨τ,_,B,eq⟩ := exists_targets_of_fixed_free C R
    (A.flag.reindex σ strict) (A.flag_saturated.reindex σ strict) x dom free valid
  obtain ⟨j,h⟩ := (test B).exists
  rw [eq] at h
  exact missed (τ j) h

/-- Apply the uniform test to a calculated operand restricted to
a smaller free domain. Only the admitted tail is used. -/
theorem restricted_box (cut : PacketRestriction C Q) (P : Space (n+k) → Prop)
    (test : ∀ A : PacketTargets Q R, ∀ᶠ j in atTop, P (A.point j)) :
    ∃ r : ℝ, 0 < r ∧ ∀ {S : PacketRequest m n k b} (A : PacketTargets C S),
      ∀ᶠ j in atTop, ∀ t ∈ ball b r,
        let x := Fin.append t (packetFreeInput (A.point j))
        x ∈ Q.realDomain ∧ P x := by
  obtain ⟨O,refines,all⟩ := cut.cofinal R
  apply uniform_box (C := C) (R := O) (fun x => x ∈ Q.realDomain ∧ P x)
  intro A
  obtain ⟨N,tail⟩ := eventually_atTop.mp (all A)
  have later (a) := tail (a+N) (Nat.le_add_left _ _)
  let B := packetTargets_restrict_tail cut A refines.2.2.2.2.2.2.2.2.2.2.2.1 N later
  obtain ⟨j,hj⟩ := eventually_atTop.mp (test B)
  refine eventually_atTop.mpr ⟨j+N,fun q hq => ⟨tail _ (by omega),?_⟩⟩
  have good := hj (q-N) (by omega)
  change P (A.point (q-N+N)) at good
  rwa [Nat.sub_add_cancel (by omega : N ≤ q)] at good

#print axioms uniform_box
#print axioms restricted_box

end Hilbert16.CleanRoom.Target
