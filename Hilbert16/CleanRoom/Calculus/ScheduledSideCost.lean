import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideScale
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
/-! # The later terms of the divisor at a good collar

On the collar the analytic scales differ from the actual
determinations by at most one. Estimate the owning scale and
all later scales at the same point of the same band.
Source: `02-flags.tex:581–630`, `03-separation.tex:379–433,799–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}
  {a M δ : ℝ} {S : Fin m → ℂ → ℂ} {s : Bool} {z : ℂ}

theorem collarSide (hz : z ∈ (T.geometry.room s p).collar) :
    wedgeSign z = s ∧ z ∈ innerProxyDomain T.geometry p := by
  let G := T.geometry
  have started := G.commonStart_lt_of_mem_room hz.1
  obtain ⟨left, right⟩ := abs_lt.mp hz.2
  have up : 0 < signedHeight s z := by
    linarith [((G.room s p).collar_small _ hz.1.1).1, ((G.room s p).collar_small _ hz.1.1).2]
  refine ⟨wedgeSign_of_pos up, started, ?_⟩
  intro t
  have ht : (G.room t p).start < z.re := by rwa [G.common_start]
  have ok := ((G.room t p).ordered _ ht).2.1
  have width := (G.room t p).side_positive _ ht
  by_cases same : t = s
  · subst t
    linarith
  have flip : signedHeight t z = -signedHeight s z := by
    cases t <;> cases s <;> simp_all only [signedHeight, lateralSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul, neg_neg, not_true_eq_false]
  linarith [((G.room t p).collar_small _ ht).1, (G.room t p).collar_positive _ ht]

theorem SideGeometry.cost (sc : SideGeometry T p a S) (late : a < z.re)
    (hz : z ∈ (T.geometry.room s p).collar) (accurate : T.geometry.error.value z.re ≤ δ)
    (one : 1 ≤ δ * T.path.joinCost p z.re) :
    let V := T.path.joinCost p z.re
    (S p z).re ≤ T.geometry.constant * T.geometry.epsilon p * V + 1 ∧
      (∑ r ∈ Finset.univ.filter (p < ·), (S r z).re) ≤
        ((Finset.univ.filter (p < ·)).card : ℝ) * (2 * (δ * V)) := by
  intro V
  obtain ⟨sign, hit⟩ := collarSide (T := T) hz
  have mem : z ∈ closure (sideCut T p a) := subset_closure ⟨hit, late⟩
  let D := T.geometry.determination s p
  have near (r : Fin m) (hr : p ≤ r) : (S r z).re ≤ (D.scale r z).re + 1 := by
    have le := sc.near r hr z mem p le_rfl (by rw [sign]; exact hz.1) (fun h => (lt_irrefl _ h).elim)
    rw [sign] at le
    have up := (Complex.re_le_norm _).trans le
    rw [Complex.sub_re] at up
    exact sub_le_iff_le_add'.mp up
  refine ⟨(near p le_rfl).trans (add_le_add (T.geometry.good_cost s p z hz) le_rfl), ?_⟩
  have pos : 0 ≤ V := div_nonneg (Real.exp_pos _).le (T.geometry.rates_positive s p z.re hz.1.1).le
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun r hr => ?_
  have before := (Finset.mem_filter.mp hr).2
  have small : (D.scale r z).re ≤ δ * V := (le_abs_self _).trans
    ((T.geometry.later_join_cost s p r z before hz).trans (mul_le_mul_of_nonneg_right accurate pos))
  linarith [near r before.le]

#print axioms collarSide
#print axioms SideGeometry.cost

end Hilbert16.CleanRoom.Route
