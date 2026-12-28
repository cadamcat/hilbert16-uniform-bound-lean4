import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Descending budgets for the actual adjacent-band determinations -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/- Source: 04-calculus.tex:317–329.
Choose the matching rooms from exists_fringe_adjacent_rooms, retaining BOTH
scale identities. Repeat the finite descending argument of
fringe_rate_gap_bound on these rooms, using rate_difference_step and the
actual B.background_fringe bound. Transport back through the retained scale
identities. Do not replace the small budget by rateGapMajorant; its coarse
constant-bound exponential amplification loses the needed smallness.
-/
/-- The actual adjacent-band scales obey the descending budget built with
the original exponentially small background error.
Source: 04-calculus.tex:317–329. -/
theorem fringe_determination_scale_gap_budget_le {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test i).path z.re) (l : Fin m) :
    ‖((A.test i).geometry.determination sign j).scale l z -
        ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z‖ ≤
      rateGapBudget F
        (B.constant * Real.exp (-B.fringePrecision *
          (((A.test i).geometry.determination sign j).scale j z).re))
        (fun q => ‖((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale q z‖)
        l := by
  obtain ⟨room, outer, hx, hscale, hscaleN, _, _, hbg⟩ :=
    exists_fringe_adjacent_rooms B i sign j hj hz hready
  set M : ℝ := B.constant * Real.exp (-B.fringePrecision *
    (((A.test i).geometry.determination sign j).scale j z).re)
  have hgap_all : ∀ q : Fin m,
      ‖room.scaleValue q ((A.test i).input z) -
          outer.scaleValue q ((A.test i).input z)‖ ≤
        rateGapBudget F M
          (fun q => ‖outer.scaleValue q ((A.test i).input z)‖) q := by
    intro q
    apply (measure fun t : Fin m => m - t.val).wf.induction q
    intro q ih
    by_cases hfree : q ∈ Set.range F.freeNode
    · obtain ⟨t, rfl⟩ := hfree
      rw [room.free_rate_difference outer t _ hx, norm_zero,
        rateGapBudget_free F M _ ⟨t, rfl⟩]
    · rw [rateGapBudget_dependent F M _ hfree]
      have hlater : (∑ l' ∈ Finset.univ.filter (q < ·),
          ‖(F.coefficient q l' : ℂ)‖ *
            ‖room.scaleValue l' ((A.test i).input z) -
              outer.scaleValue l' ((A.test i).input z)‖) ≤
          ∑ l' ∈ Finset.univ.filter (q < ·),
            ‖(F.coefficient q l' : ℂ)‖ *
              rateGapBudget F M
                (fun q' => ‖outer.scaleValue q' ((A.test i).input z)‖) l' := by
        apply Finset.sum_le_sum
        intro l' hl'
        have hrel : (measure fun t : Fin m => m - t.val).rel l' q :=
          Nat.sub_lt_sub_left q.isLt (Finset.mem_filter.mp hl').2
        exact mul_le_mul_of_nonneg_left (ih l' hrel) (norm_nonneg _)
      refine le_trans (rate_difference_step room outer q hfree hx) ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine mul_exp_mono ?_ (add_le_add hlater (hbg q))
      exact add_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
  simpa [hscale, hscaleN] using hgap_all l

end Hilbert16.ExponentialMonomial
