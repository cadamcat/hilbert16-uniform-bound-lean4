import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.UniformSideRateCos
import Hilbert16.Separation.UniformFamilies
/-! # The uniform cosine floor for moving a good contour

For an angular family whose comparisons are in rates and gaps, the
uniform side estimate gives a threshold using those same comparisons.
The argument selects a sequence from any failure of common readiness.
Source: `02-flags.tex:581–619,672–690`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The uniform side cosine bound on an arbitrary family with rate and gap
comparisons. The threshold is chosen before each member and abscissa. -/
theorem controlledFamily_side_cos_floor (A : ControlledPacketTests F b R ι)
    (rates : CommonFar A A.threshold) {side δ : ℝ} (sideBound : ∀ i, (A.test i).geometry.sideWeight ≤ side)
    (δ0 : 0 < δ) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart < u →
      H.Ready (A.test i).path u → ∀ sign j,
      (A.test i).path.rate j u * Real.cos (signedPhase (A.test i).geometry sign j j u (((A.test i).geometry.room sign j).side u)) ≤ δ := by
  classical
  by_contra failure
  let level (r : ℕ) : RateThreshold m := ⟨A.threshold.comparisons.map fun e => (e.1, (r : ℝ))⟩
  have common (r : ℕ) : CommonFar A (level r) := by
    intro e he
    obtain ⟨prior, present, rfl⟩ := List.mem_map.mp he
    exact rates prior present
  have bad (r : ℕ) : ∃ i u, (A.test i).geometry.commonStart < u ∧ (level r).Ready (A.test i).path u ∧
      ∃ sign j, δ < (A.test i).path.rate j u *
        Real.cos (signedPhase (A.test i).geometry sign j j u (((A.test i).geometry.room sign j).side u)) := by
    by_contra none
    apply failure
    refine ⟨level r, common r, fun i u start ready sign j => ?_⟩
    exact le_of_not_gt fun h => none ⟨i, u, start, ready, sign, j, h⟩
  choose i u starts ready sign j defeats using bad
  let B := A.reindex i
  have close : ∀ᶠ x in readyFilter B, ∀ s j', ((B.test x.1).geometry.room s j').start < x.2 →
      (B.test x.1).path.rate j' x.2 *
        Real.cos (signedPhase (B.test x.1).geometry s j' j' x.2 (((B.test x.1).geometry.room s j').side x.2)) ≤ δ :=
    uniform_side_rate_cos B (fun r => (B.test r).geometry) (fun _ => rfl) B.geometry_error B.geometry_bound
      (fun r => sideBound (i r)) B.polylog_bound (fun r t h => B.geometry_error_bound r t (by
        rw [← (B.test r).geometry_backstep]; exact h.le)) δ0
  obtain ⟨H, gate, _, passed⟩ := (mem_readyFilter_iff B).mp close
  have bounded : BddAbove (Prod.snd '' {e | e ∈ H.comparisons}) :=
    (H.comparisons.finite_toSet.image Prod.snd).bddAbove
  obtain ⟨a, hA⟩ := bounded
  obtain ⟨r, hr⟩ := exists_nat_ge a
  have tested : H.Ready (B.test r).path (u r) := by
    intro e he
    obtain ⟨prior, present, same⟩ := gate e he
    have bound := hA (show e.2 ∈ Prod.snd '' {d | d ∈ H.comparisons} from ⟨e, he, rfl⟩)
    have ht := ready r (prior.1, (r : ℝ)) (List.mem_map.mpr ⟨prior, present, rfl⟩)
    rw [same]
    exact (bound.trans hr).trans ht
  have own : OwnClockReady B r (u r) := by
    intro e he same
    have impossible := (rates e he).clockFree
    rw [same] at impossible
    exact False.elim (by simpa [RateExpression.ClockFree] using impossible)
  exact (not_lt_of_ge (passed r (u r) (starts r) own tested (sign r) (j r)
    (by rw [(B.test r).geometry.common_start]; exact starts r))) (defeats r)

#print axioms controlledFamily_side_cos_floor

end Hilbert16.CleanRoom
