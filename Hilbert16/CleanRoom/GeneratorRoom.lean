import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagLogBound
import Hilbert16.CleanRoom.HitBackground
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScaleLogJets
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
/-! # Common power boxes for the monomial generators

Use the first nonzero scale of each moderate exponent to start the
triangular jet estimates. The cut ball is convex in the independent
coordinates. Its positive power of the width pays for the first
derivative even after the logarithmic loss.
Source: `05-elimination.tex:118–131,156–173,413–435,508–526,660–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E) {ρ : ℕ → ℝ} {D : PrefixData I}

theorem generator_moderate (generators : C.GeneratorsAt E ρ D) {γ : Space I.m}
    (used : γ ∈ D.generators) :
    Factors.moderate γ (fun a => I.field.core.realScaleFunction (C.hitAt I C.earlier a))
      (C.hitScale ρ) := by
  obtain ⟨suffix, same, bound⟩ := C.generatorsAt_of_final ρ D generators C.earlier
  have eq : (fun a i => I.field.scale (I.inputAt E suffix (E.anchors.point a)) (Fin.cast same i)) =
      fun a => I.field.core.realScaleFunction (C.hitAt I C.earlier a) := by
    funext a i
    rw [RealPacketField.scale_eq_real _ _ (suffix.inside _ (E.anchors.admissible a))]
    rfl
  rw [← eq]
  exact bound γ used

theorem chargedRoom
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < C.hitScale ρ i)
    {p : ℕ} (power : 1 ≤ p) (room : C.HitRoom I C.earlier ρ p)
    {γ : Space I.m} (moderate : Factors.moderate γ
      (fun a => I.field.core.realScaleFunction (C.hitAt I C.earlier a)) (C.hitScale ρ))
    (order : ℕ) :
    let logFactor := fun x => -(∑ i, γ i * I.field.scale x i)
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ᶠ a in atTop,
      let q := C.atStart (E.anchors.point a)
      let w := C.hitScale ρ a
      ∀ x ∈ C.boxAt I q (c * w ^ p),
        x ∈ I.field.core.realDomain ∧ |logFactor x - logFactor q| ≤ Real.log 2 ∧
        ∀ j, 1 ≤ j → j ≤ max order 2 →
          ‖iteratedFDeriv ℝ j logFactor x‖ ≤ K * (1 + |Real.log w|) ^ N := by
  classical
  obtain ⟨c, hc, dom⟩ := room
  let z := C.hitAt I C.earlier
  let w := C.hitScale ρ
  let S := region z w p (C.hitSlice I C.earlier) c
  have hw : ∀ᶠ i in atTop, 0 < w i := pos
  have tend : Tendsto w atTop (𝓝 0) := lim
  have balls : ∀ᶠ i in atTop, Convex ℝ (S i) ∧ z i ∈ S i ∧ S i ⊆ ball (z i) (c * w i ^ p) := by
    filter_upwards [hw] with i hi
    have convex : Convex ℝ (C.hitSlice I C.earlier i) := by
      rw [C.hitSlice_eq C.earlier rfl]
      exact frozenSlice_convex _ _ _
    refine ⟨(convex_ball _ _).inter convex, ⟨mem_ball_self (mul_pos hc (pow_pos hi _)), ?_⟩,
      inter_subset_left⟩
    rw [C.hitSlice_eq C.earlier rfl]
    exact frozenSlice_anchor _ _ _
  let u := fun j y => I.field.core.realScaleFunction y j
  let g := fun x => ∑ j, (-γ j) * u j x
  let f := fun x => -(∑ j, γ j * I.field.scale x j)
  have gSmooth : ContDiffOn ℝ ⊤ g I.field.core.realDomain :=
    ContDiffOn.sum fun j _ => contDiffOn_const.mul (LogJetBound.scale_smooth _ _)
  have eq : ∀ᶠ i in atTop, ∀ x ∈ S i, f =ᶠ[𝓝 x] g := by
    filter_upwards [dom] with i hi x hx
    filter_upwards [I.field.core.realDomain_open.mem_nhds (hi hx)] with y hy
    simp only [f, g, u, RealPacketField.scale_eq_real _ _ hy, neg_mul, Finset.sum_neg_distrib]
  have allJets : LogJetBound S w (max order 2) g := by
    refine LogJetBound.linear (fun j => -γ j) u ?_ ?_
    · filter_upwards [dom] with i hi x hx j
      exact ((LogJetBound.scale_smooth _ _).contDiffAt
        (I.field.core.realDomain_open.mem_nhds (hi hx))).of_le (by simp)
    · intro l nz
      let F := Finset.univ.filter (fun j => γ j ≠ 0)
      have hl : l ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mp nz⟩
      have ne : F.Nonempty := ⟨l, hl⟩
      let j := F.min' ne
      have hj : γ j ≠ 0 := (Finset.mem_filter.mp (F.min'_mem ne)).2
      have first : ∀ a, a < j → γ a = 0 := by
        intro a ha
        by_contra active
        exact ha.not_ge (F.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩))
      obtain ⟨B, hB, val⟩ := Factors.moderate.scales E.anchors.flag C.sameFlag C.hit_flag
        moderate hw j hj first
      exact LogJetBound.scales I.field.core j dom hw tend power (by omega : 1 ≤ max order 2)
        balls hB val (C.background_hit_jets jets tend power dom _) l (F.min'_le _ hl)
  have fJets := allJets.congr eq
  have diff : ∀ᶠ i in atTop, ∀ x ∈ S i, DifferentiableAt ℝ f x := by
    filter_upwards [dom, eq] with i hi he x hx
    exact ((gSmooth.contDiffAt (I.field.core.realDomain_open.mem_nhds (hi hx))).differentiableAt
      (by simp)).congr_of_eventuallyEq (he x hx)
  have variation := fJets.variation hw tend power (by omega) balls diff
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  obtain ⟨K, hK, N, bound⟩ := fJets
  refine ⟨c, K + 1, hc, by positivity, N, ?_⟩
  filter_upwards [dom, variation, bound] with i hi hv hj
  dsimp only
  intro x hx
  refine ⟨hi hx, hv x hx, fun l lo high => ?_⟩
  exact (hj x hx l lo high).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right one_pos.le) (by positivity))

theorem generatorRoom_of_hits
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < C.hitScale ρ i)
    (power : 1 ≤ (D.powers 0).availableSource) (generators : C.GeneratorsAt E ρ D)
    (room : C.HitRoom I C.earlier ρ (D.powers 0).availableSource) (order : ℕ) :
    C.generatorRoom ρ order D := by
  intro γ used
  exact C.chargedRoom jets lim pos power room (C.generator_moderate generators used) order

#print axioms chargedRoom
#print axioms generator_moderate
#print axioms generatorRoom_of_hits

end Hilbert16.CleanRoom.Segment
