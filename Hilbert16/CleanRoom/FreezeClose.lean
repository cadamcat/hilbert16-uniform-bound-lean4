import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # From comparisons at frozen points to comparisons of frozen maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Composing with an affine map whose linear part has norm at most one
does not increase the iterated derivatives. -/
theorem norm_iteratedFDeriv_comp_affine_le {N : ℕ} {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {h : Space N → Z} (c : Space N) (L : Space N →L[ℝ] Space N)
    {x : Space N} {n : ℕ} (hh : ContDiffAt ℝ n h (c + L x)) (hL : ‖L‖ ≤ 1) :
    ‖iteratedFDeriv ℝ n (fun z => h (c + L z)) x‖ ≤ ‖iteratedFDeriv ℝ n h (c + L x)‖ := by
  have hh' : ContDiffAt ℝ n (fun y => h (c + y)) (L x) :=
    hh.comp (L x) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨t, ht, topen, hxt⟩ := _root_.mem_nhds_iff.1 (hh'.eventually (natCast_ne_infty n))
  have on : ContDiffOn ℝ n (fun y => h (c + y)) t := fun y hy =>
    (show ContDiffAt ℝ n (fun y => h (c + y)) y from ht hy).contDiffWithinAt
  have pre : IsOpen (L ⁻¹' t) := topen.preimage L.continuous
  have eq := L.iteratedFDerivWithin_comp_right on topen.uniqueDiffOn pre.uniqueDiffOn hxt
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n pre (show x ∈ L ⁻¹' t from hxt),
    iteratedFDerivWithin_of_isOpen n topen hxt] at eq
  have e2 : (fun z => h (c + L z)) = (fun y => h (c + y)) ∘ L := rfl
  rw [e2, eq, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _ : Fin n, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc ‖iteratedFDeriv ℝ n h (c + L x)‖ * ∏ _ : Fin n, ‖L‖
      ≤ ‖iteratedFDeriv ℝ n h (c + L x)‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ n h (c + L x)‖ := mul_one _

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

/-- Componentwise comparisons at the points of the slices give a
comparison of the maps composed with contracting affine maps onto the
slices, on whole power balls. -/
theorem closeOn_of_nearIn {p : ℕ} {f g : ℕ → Space N → Space p} {c : ℕ → Space N}
    {L : ℕ → Space N →L[ℝ] Space N} {admitted : ℕ → Set (Space N)} {order A : ℕ}
    (near : ∀ l, NearIn a ρ power slice order A (fun i x => f i x l) (fun i x => g i x l))
    (contract : ∀ i, ‖L i‖ ≤ 1)
    (maps : ∀ i x, c i + L i x ∈ slice i ∧ dist (c i + L i x) (a i) ≤ dist x (a i))
    (adm : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c₀ * ρ i ^ power),
      x ∈ admitted i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    CloseOn a ρ power order A admitted (fun i x => f i (c i + L i x))
      (fun i x => g i (c i + L i x)) := by
  obtain ⟨c₁, K, hc₁, hK, ev₁⟩ := NearIn.uniform near nonneg
  obtain ⟨c₀, hc₀, ev₀⟩ := adm
  refine ⟨min c₁ c₀, K, lt_min hc₁ hc₀, hK, ?_⟩
  filter_upwards [ev₁, ev₀, nonneg] with i e₁ e₀ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  refine ⟨e₀ x (ball_sub_of_le scale (min_le_right _ _) hx), fun j hj => ?_⟩
  have y_in : c i + L i x ∈ region a ρ power slice c₁ i := by
    refine ⟨?_, (maps i x).1⟩
    rw [mem_ball]
    exact lt_of_le_of_lt (maps i x).2 (mem_ball.mp (ball_sub_of_le scale (min_le_left _ _) hx))
  have e := e₁ _ y_in
  have sf : ContDiffAt ℝ order (f i) (c i + L i x) := contDiffAt_pi.2 fun l => (e l).1
  have sg : ContDiffAt ℝ order (g i) (c i + L i x) := contDiffAt_pi.2 fun l => (e l).2.1
  have sd : ContDiffAt ℝ j (fun y => f i y - g i y) (c i + L i x) :=
    (sf.sub sg).of_le (by exact_mod_cast hj)
  calc ‖iteratedFDeriv ℝ j (fun z => f i (c i + L i z) - g i (c i + L i z)) x‖
      ≤ ‖iteratedFDeriv ℝ j (fun y => f i y - g i y) (c i + L i x)‖ :=
        norm_iteratedFDeriv_comp_affine_le (h := fun y => f i y - g i y) (c i) (L i) sd
          (contract i)
    _ ≤ K * ρ i ^ A :=
        norm_iteratedFDeriv_pi_le sd (mul_nonneg hK.le (pow_nonneg hρ A)) fun l => (e l).2.2 j hj

namespace Segment

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} (C : Segment X I E)

/-- The points whose original free inputs are those of the anchor. -/
def frozen (W : Endpoint source) (a : ℕ) : Set (Space (W.n + W.k)) := {x | C.freeze W a x = x}

theorem freeze_freeze (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    C.freeze W a (C.freeze W a x) = C.freeze W a x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free j).val
  · simp [freeze, fixed]
  · simp [freeze, fixed]

theorem dist_freeze_le (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    dist (C.freeze W a x) (W.anchors.point a) ≤ dist x (W.anchors.point a) := by
  classical
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free j).val
  · have e : C.freeze W a x i = W.anchors.point a i := by simp [freeze, fixed]
    rw [e, dist_self]
    exact dist_nonneg
  · have e : C.freeze W a x i = x i := by simp [freeze, fixed]
    rw [e]
    exact dist_le_pi_dist x _ i

theorem norm_freezeLinear_le (W : Endpoint source) : ‖C.freezeLinear W‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free j).val
  · have e : C.freezeLinear W x i = 0 := by simp [freezeLinear, fixed]
    rw [e, norm_zero]
    exact norm_nonneg x
  · have e : C.freezeLinear W x i = x i := by simp [freezeLinear, fixed]
    rw [e]
    exact norm_le_pi_norm x i

/-- Componentwise comparisons at the frozen points give the comparison of
the frozen maps used by `compareAt` and `compareTrial`.
Source: `05-elimination.tex:96–98,241–245,495–506`. -/
theorem closeOn_freeze {p : ℕ} {W : Endpoint source} {ρ : ℕ → ℝ} {power order accuracy : ℕ}
    {f g : ℕ → Space (W.n + W.k) → Space p} {admitted : ℕ → Set (Space (W.n + W.k))}
    (near : ∀ l, NearIn W.anchors.point ρ power (C.frozen W) order accuracy
      (fun i x => f i x l) (fun i x => g i x l))
    (adm : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop,
      ∀ x ∈ ball (W.anchors.point i) (c₀ * ρ i ^ power), x ∈ admitted i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    CloseOn W.anchors.point ρ power order accuracy admitted
      (fun i x => f i (C.freeze W i x)) (fun i x => g i (C.freeze W i x)) := by
  have ef : (fun i x => f i (C.freeze W i x)) =
      fun i x => f i (C.freeze W i 0 + C.freezeLinear W x) := by
    funext i x
    rw [C.freeze_affine]
  have eg : (fun i x => g i (C.freeze W i x)) =
      fun i x => g i (C.freeze W i 0 + C.freezeLinear W x) := by
    funext i x
    rw [C.freeze_affine]
  rw [ef, eg]
  refine closeOn_of_nearIn near (fun _ => C.norm_freezeLinear_le W) (fun i x => ?_) adm nonneg
  rw [← C.freeze_affine]
  exact ⟨C.freeze_freeze W i x, C.dist_freeze_le W i x⟩

end Segment

#print axioms norm_iteratedFDeriv_comp_affine_le
#print axioms closeOn_of_nearIn
#print axioms Segment.freeze_freeze
#print axioms Segment.dist_freeze_le
#print axioms Segment.norm_freezeLinear_le
#print axioms Segment.closeOn_freeze

end Hilbert16.CleanRoom
