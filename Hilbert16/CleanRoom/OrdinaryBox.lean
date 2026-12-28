import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Store
/-! # An ordinary box from sequential estimates at the selected free inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b}

/-- At the original independent free inputs a test on every
saturated regime implies the test on a fixed ordinary ball
eventually. The compact selection of bounded backgrounds is
made on a sequence of putative exceptions.
Source: `04-calculus.tex:197–205,561–586,607–652`,
`05-elimination.tex:383–386,462–493`. -/
theorem ordinary_box (A : PacketRegimeWitness C) (P : Space (n+k) → Prop)
    (test : ∀ B : PacketRegimeWitness C, ∀ᶠ q in atTop, P (B.point q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ t ∈ ball b r,
      P (Fin.append t (packetFreeInput (A.point q))) := by
  classical
  by_contra absent
  have bad (a : ℕ) : ∃ q ≥ a, ∃ t ∈ ball b (1 / ((a : ℝ) + 1)),
      ¬ P (Fin.append t (packetFreeInput (A.point q))) := by
    by_contra none
    apply absent
    refine ⟨1 / ((a : ℝ) + 1),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop a] with q hq t ht
    exact of_not_not fun h => none ⟨q,hq,t,ht,h⟩
  choose q hq t ht misses using bad
  have diverges : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
  obtain ⟨v,hv,strict⟩ := strictMono_subseq_of_tendsto_atTop diverges
  have limit : Tendsto t atTop (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun a => (mem_ball.mp (ht a)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let old := reindex A (q ∘ v) strict
  let x (j : ℕ) := Fin.append (t (v j)) (packetFreeInput (old.point j))
  have inside : ∀ᶠ j in atTop, x j ∈ C.realDomain := by
    filter_upwards [(limit.comp hv.tendsto_atTop).eventually
      (C.ordinaryDomain_open.mem_nhds C.ordinary_contains)] with j hj
    apply (C.real_domain_product _).mpr
    simp only [x,Fin.append_left,Fin.append_right]
    exact ⟨hj,((C.real_domain_product _).mp (old.admissible j)).2⟩
  have ord : Tendsto (fun j i => x j (Fin.castAdd k i)) atTop (𝓝 b) := by
    simpa only [x,Fin.append_left,Function.comp_def] using limit.comp hv.tendsto_atTop
  obtain ⟨s,_,B,eq⟩ := regimeAt_of_free_tail old C x inside ord
    (fun j i => Fin.append_right _ _ _)
  obtain ⟨a,ok⟩ := (test B).exists
  rw [eq] at ok
  exact misses (v (s a)) ok

#print axioms ordinary_box

end Hilbert16.CleanRoom
