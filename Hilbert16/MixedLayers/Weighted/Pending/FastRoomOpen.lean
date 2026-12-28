import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem rat_den_sum_dvd_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ) :
    (s.sum f).den ∣ s.prod (fun i => (f i).den) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ ih)

private theorem mixedLeftCost_den_dvd (S : MixedSpec) (μ : MixedFastIndex S) :
    (mixedLeftCost S false μ).den ∣ ∏ j, (S.left.intercept j).den := by
  classical
  unfold mixedLeftCost
  apply (rat_den_sum_dvd_prod Finset.univ _).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  simpa using Rat.mul_den_dvd (S.left.intercept j) (μ (Fin.castAdd S.right.count j) : ℚ)

private theorem mixedRightCost_den_dvd (S : MixedSpec) (μ : MixedFastIndex S) :
    (mixedRightCost S false μ).den ∣ ∏ j, (S.right.intercept j).den := by
  classical
  unfold mixedRightCost
  apply (rat_den_sum_dvd_prod Finset.univ _).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  simpa using Rat.mul_den_dvd (S.right.intercept j) (μ (Fin.natAdd S.left.count j) : ℚ)

private theorem mixedChartImbalance_den_dvd (S : MixedSpec) (μ : MixedFastIndex S) :
    (mixedChartImbalance S μ).den ∣
      (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den := by
  change (mixedRightCost S false μ - mixedLeftCost S false μ).den ∣ _
  apply (Rat.sub_den_dvd _ _).trans
  simpa only [Nat.mul_comm] using
    Nat.mul_dvd_mul (mixedRightCost_den_dvd S μ) (mixedLeftCost_den_dvd S μ)

private theorem rat_eq_int_mul_inv_of_den_dvd (q : ℚ) {Q : ℕ}
    (hQ : 0 < Q) (hdiv : q.den ∣ Q) :
    ∃ z : ℤ, q = (z : ℚ) * (1 / (Q : ℚ)) := by
  rcases hdiv with ⟨k, hk⟩
  have hkne : k ≠ 0 := by
    intro hk0
    have hQzero : Q = 0 := by simpa [hk0] using hk
    omega
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hkne
  have hQq : (Q : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
  refine ⟨q.num * k, ?_⟩
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    _ = ((q.num * k : ℤ) : ℚ) / (Q : ℚ) := by
      rw [hQq]
      push_cast
      field_simp [hden, hkq]
    _ = ((q.num * k : ℤ) : ℚ) * (1 / (Q : ℚ)) := by ring

private theorem mixedChartImbalance_fastOmega_multiple (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, mixedChartImbalance S μ = (z : ℚ) * fastOmega S := by
  let Q := (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den
  have hQ : 0 < Q := by
    dsimp [Q]
    exact Nat.mul_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)
      (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have hω : fastOmega S = 1 / (Q : ℚ) := by
    simp [fastOmega, Q, Nat.cast_prod, Nat.cast_mul]
  obtain ⟨z, hz⟩ := rat_eq_int_mul_inv_of_den_dvd (mixedChartImbalance S μ) hQ
    (mixedChartImbalance_den_dvd S μ)
  exact ⟨z, by rw [hz, hω]⟩

private theorem isClosed_mixedPoleFor (S : MixedSpec) (l : ℤ) (hl : l ≠ 0) :
    IsClosed {w : ℂ | ∃ μ : MixedFastIndex S,
      (mixedChartImbalance S μ : ℂ) + (l : ℂ) * w = 0} := by
  let α : ℂ := -(fastOmega S : ℂ) / (l : ℂ)
  let T : Set ℤ := {q | ∃ μ : MixedFastIndex S,
    (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (α * (q : ℂ)) = 0}
  have hT : IsClosed T := isClosed_discrete T
  have hmap : IsClosedMap (fun q : ℤ => α * (q : ℂ)) := by
    change IsClosedMap ((fun z : ℂ => α • z) ∘ (Int.cast : ℤ → ℂ))
    exact (isClosedMap_smul₀ α).comp Complex.isClosedEmbedding_intCast.isClosedMap
  have hset : {w : ℂ | ∃ μ : MixedFastIndex S,
      (mixedChartImbalance S μ : ℂ) + (l : ℂ) * w = 0} =
      (fun q : ℤ => α * (q : ℂ)) '' T := by
    ext w
    constructor
    · rintro ⟨μ, hw⟩
      obtain ⟨q, hq⟩ := mixedChartImbalance_fastOmega_multiple S μ
      have hqC : (mixedChartImbalance S μ : ℂ) = (q : ℂ) * (fastOmega S : ℂ) := by
        exact_mod_cast hq
      have hw₁ := hw
      rw [hqC] at hw₁
      have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl
      have hw' : w = α * (q : ℂ) := by
        dsimp [α]
        field_simp [hlC]
        linear_combination hw₁
      have hwT : (mixedChartImbalance S μ : ℂ) +
          (l : ℂ) * (α * (q : ℂ)) = 0 := by
        rw [← hw']
        exact hw
      exact ⟨q, ⟨μ, hwT⟩, hw'.symm⟩
    · rintro ⟨q, ⟨μ, hμ⟩, rfl⟩
      exact ⟨μ, hμ⟩
  rw [hset]
  exact hmap T hT

private theorem isClosed_mixedPoleBadSet (S : MixedSpec) (M : ℕ) :
    IsClosed {w : ℂ | ∃ μ : MixedFastIndex S, ∃ l : ℤ,
      l ≠ 0 ∧ l.natAbs ≤ M ∧ (mixedChartImbalance S μ : ℂ) + (l : ℂ) * w = 0} := by
  classical
  let L : Set ℤ := {l | l ≠ 0 ∧ l.natAbs ≤ M}
  let B : ℤ → Set ℂ := fun l => {w | ∃ μ : MixedFastIndex S,
    (mixedChartImbalance S μ : ℂ) + (l : ℂ) * w = 0}
  have hL : L.Finite := by
    apply (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset
    intro l hl
    have hbound := hl.2
    by_cases hnonneg : 0 ≤ l
    · have hcast : (l.natAbs : ℤ) = l := Int.natAbs_of_nonneg hnonneg
      have hboundZ : (l.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hbound
      constructor
      · have hM : 0 ≤ (M : ℤ) := Int.natCast_nonneg _
        omega
      · simpa [hcast] using hboundZ
    · have hnonpos : l ≤ 0 := le_of_not_ge hnonneg
      have hcast : ((-l).natAbs : ℤ) = -l := Int.natAbs_of_nonneg (by omega)
      have hboundZ : ((-l).natAbs : ℤ) ≤ (M : ℤ) := by
        have hboundZ : (l.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hbound
        simpa [Int.natAbs_neg] using hboundZ
      constructor
      · have hM : 0 ≤ (M : ℤ) := Int.natCast_nonneg _
        omega
      · omega
  have hset : {w : ℂ | ∃ μ : MixedFastIndex S, ∃ l : ℤ,
      l ≠ 0 ∧ l.natAbs ≤ M ∧ (mixedChartImbalance S μ : ℂ) + (l : ℂ) * w = 0} =
      ⋃ (l : ℤ) (_ : l ∈ L), B l := by
    ext w
    constructor
    · rintro ⟨μ, l, hl0, hlM, heq⟩
      apply Set.mem_iUnion.mpr
      refine ⟨l, Set.mem_iUnion.mpr ?_⟩
      exact ⟨by simp [L, hl0, hlM], ⟨μ, heq⟩⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨l, h⟩
      rcases Set.mem_iUnion.mp h with ⟨hl, hB⟩
      rcases (by simpa [L] using hl) with ⟨hl0, hlM⟩
      rcases hB with ⟨μ, heq⟩
      exact ⟨μ, l, hl0, hlM, heq⟩
  rw [hset]
  exact hL.isClosed_biUnion fun l hl => by
    have hlpair : l ≠ 0 ∧ l.natAbs ≤ M := by simpa [L] using hl
    have hl' : l ≠ 0 := hlpair.1
    exact isClosed_mixedPoleFor S l hl'

private theorem isOpen_mixedChartPoleFreeAtZero (S : MixedSpec) (M : ℕ) :
    IsOpen {w : ℂ | mixedChartPoleFree S M w 0} := by
  have hbad := isClosed_mixedPoleBadSet S M
  have heq : {w : ℂ | mixedChartPoleFree S M w 0} =
      {w : ℂ | ∃ μ : MixedFastIndex S, ∃ l : ℤ,
        l ≠ 0 ∧ l.natAbs ≤ M ∧ (mixedChartImbalance S μ : ℂ) + (l : ℂ) * w = 0}ᶜ := by
    ext w
    simp [mixedChartPoleFree]
  rw [heq]
  exact hbad.isOpen_compl

private theorem isOpen_mixedChartPoleFreePair (S : MixedSpec) (M : ℕ) :
    IsOpen {p : ℂ × ℂ | mixedChartPoleFree S M p.1 p.2} := by
  have h := isOpen_mixedChartPoleFreeAtZero S M
  have hpre : IsOpen ((fun p : ℂ × ℂ => p.1 - p.2) ⁻¹'
      {w : ℂ | mixedChartPoleFree S M w 0}) := h.preimage (by fun_prop)
  have heq : {p : ℂ × ℂ | mixedChartPoleFree S M p.1 p.2} =
      (fun p : ℂ × ℂ => p.1 - p.2) ⁻¹' {w : ℂ | mixedChartPoleFree S M w 0} := by
    ext p
    simp [mixedChartPoleFree]
  rw [heq]
  exact hpre

private theorem isOpen_mixedFastChartDomain (S : MixedSpec) (N M : ℕ) (ρ : ℝ) :
    IsOpen (mixedFastChartDomain S N M ρ) := by
  have h1 : IsOpen {x : MixedChartParameter S | 64 * ((N : ℝ) + 1) < ‖x.1‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {x : MixedChartParameter S | -‖x.1‖ / 2 < x.1.re} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : IsOpen {x : MixedChartParameter S | ‖x.2.1‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h4 : IsOpen {x : MixedChartParameter S |
      ‖x.2.2 - complexify S.parameterCenter‖ < ρ} :=
    isOpen_lt (by fun_prop) continuous_const
  have h5 : IsOpen {x : MixedChartParameter S | mixedChartPoleFree S M x.1 x.2.1} := by
    change IsOpen ((fun x : MixedChartParameter S => (x.1, x.2.1)) ⁻¹'
      {p : ℂ × ℂ | mixedChartPoleFree S M p.1 p.2})
    exact (isOpen_mixedChartPoleFreePair S M).preimage (by fun_prop)
  have h6 : IsOpen {x : MixedChartParameter S | mixedChartPoleFree S M x.1 0} := by
    change IsOpen ((fun x : MixedChartParameter S => (x.1, 0)) ⁻¹'
      {p : ℂ × ℂ | mixedChartPoleFree S M p.1 p.2})
    exact (isOpen_mixedChartPoleFreePair S M).preimage (by fun_prop)
  unfold mixedFastChartDomain
  simp only [Set.setOf_and]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private theorem isOpen_mixedChartPoleFreeDisk (S : MixedSpec) (M : ℕ) :
    IsOpen {p : ℂ × ℝ | ∀ z : ℂ, ‖z‖ ≤ p.2 → mixedChartPoleFree S M p.1 z} := by
  classical
  let K : Set ℂ := Metric.closedBall 0 1
  let G : Set (ℂ × (ℂ × ℝ)) :=
    {q | mixedChartPoleFree S M q.2.1 ((q.2.2 : ℂ) * q.1)}
  have hK : IsCompact K := by
    dsimp [K]
    exact isCompact_closedBall _ _
  have hG : IsOpen G := by
    change IsOpen ((fun q : ℂ × (ℂ × ℝ) =>
      (q.2.1, (q.2.2 : ℂ) * q.1)) ⁻¹'
        {p : ℂ × ℂ | mixedChartPoleFree S M p.1 p.2})
    exact (isOpen_mixedChartPoleFreePair S M).preimage (by fun_prop)
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  by_cases hneg : p.2 < 0
  · refine ⟨{q : ℂ × ℝ | q.2 < 0}, ?_, ?_, hneg⟩
    · intro q hq z hz
      change q.2 < 0 at hq
      linarith [norm_nonneg z]
    · exact isOpen_lt (by fun_prop) continuous_const
  · have hnonneg : 0 ≤ p.2 := le_of_not_gt hneg
    have hfor : ∀ v ∈ K, G ∈ 𝓝 v ×ˢ 𝓝 p := by
      intro v hv
      have hvnorm : ‖v‖ ≤ 1 := by simpa [K, Metric.mem_closedBall] using hv
      have hRnorm : ‖(p.2 : ℂ)‖ = p.2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      have hnorm : ‖(p.2 : ℂ) * v‖ = p.2 * ‖v‖ := by
        rw [norm_mul, hRnorm]
      have hbound : ‖(p.2 : ℂ) * v‖ ≤ p.2 := by
        rw [hnorm]
        simpa using mul_le_mul_of_nonneg_left hvnorm hnonneg
      have hpv := hp ((p.2 : ℂ) * v) hbound
      have hpG : (v, p) ∈ G := hpv
      simpa only [nhds_prod_eq] using hG.mem_nhds hpG
    have hprod : G ∈ 𝓝ˢ K ×ˢ 𝓝 p := hK.mem_nhdsSet_prod_of_forall hfor
    rcases Filter.mem_prod_iff.mp hprod with ⟨V, hV, W, hW, hVW⟩
    rcases mem_nhdsSet.mp hV with ⟨V₀, hV₀V, _, hKV₀⟩
    have hKV : K ⊆ V := hKV₀.trans hV₀V
    rcases mem_nhds_iff.mp hW with ⟨W₀, hW₀W, hW₀open, hpW₀⟩
    refine ⟨W₀, ?_, hW₀open, hpW₀⟩
    intro q hq z hz
    by_cases hqneg : q.2 < 0
    · linarith [norm_nonneg z]
    · have hqnonneg : 0 ≤ q.2 := le_of_not_gt hqneg
      by_cases hqzero : q.2 = 0
      · have hzzero : z = 0 := by
          apply norm_eq_zero.mp
          rw [hqzero] at hz
          exact le_antisymm hz (norm_nonneg _)
        have hvK : (0 : ℂ) ∈ K := by simp [K, Metric.mem_closedBall]
        have hpair : ((0 : ℂ), q) ∈ V ×ˢ W := ⟨hKV hvK, hW₀W hq⟩
        have hmem := hVW hpair
        change mixedChartPoleFree S M q.1 ((q.2 : ℂ) * 0) at hmem
        simpa [hqzero, hzzero] using hmem
      · have hqpos : 0 < q.2 := lt_of_le_of_ne hqnonneg (Ne.symm hqzero)
        let v : ℂ := z / (q.2 : ℂ)
        have hvK : v ∈ K := by
          have hvnorm : ‖v‖ ≤ 1 := calc
            ‖v‖ = ‖z‖ / q.2 := by simp [v, norm_div, abs_of_pos hqpos]
            _ ≤ q.2 / q.2 := div_le_div_of_nonneg_right hz hqpos.le
            _ = 1 := div_self hqpos.ne'
          simpa [K, Metric.mem_closedBall, dist_eq_norm] using hvnorm
        have hzEq : (q.2 : ℂ) * v = z := by
          dsimp [v]
          field_simp [Complex.ofReal_ne_zero.mpr hqpos.ne']
        have hpair : (v, q) ∈ V ×ˢ W := ⟨hKV hvK, hW₀W hq⟩
        have hmem := hVW hpair
        change mixedChartPoleFree S M q.1 ((q.2 : ℂ) * v) at hmem
        rw [hzEq] at hmem
        exact hmem

private theorem isOpen_fastChartOrdinaryDomain {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) : IsOpen Y.ordinaryDomain := by
  have hb : IsOpen (⋂ j : Fin a, (Y.bounded j).domain) :=
    isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open
  simpa only [MixedChartData.ordinaryDomain, inter_assoc] using
    E.domain_open.inter ((Y.clock 0).domain_open.inter ((Y.clock 1).domain_open.inter hb))

private theorem continuousOn_fastCoefficientPoint {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) :
    ContinuousOn (fastCoefficientPoint Y) Y.ordinaryDomain := by
  have hb : ContinuousOn (fun w : ComplexSpace n => fun j : Fin a => (Y.bounded j).value w)
      Y.ordinaryDomain := by
    apply continuousOn_pi.mpr
    intro j
    apply ((Y.bounded j).analytic.continuousOn).mono
    intro w hw
    exact (Set.mem_iInter.mp hw.2) j
  have hl : Continuous (fun z : ComplexSpace a => (mixedComplexLayout C z).2) := by
    unfold mixedComplexLayout
    fun_prop
  change ContinuousOn (fun w : ComplexSpace n =>
    (mixedComplexLayout C (fun j => (Y.bounded j).value w)).2) Y.ordinaryDomain
  exact hl.continuousOn.comp hb (by intro w hw; exact Set.mem_univ _)

private theorem continuousOn_fastRatioUnit {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E) :
    ContinuousOn (g.ratioUnit E) Y.ordinaryDomain := by
  have hdom : Y.ordinaryDomain ⊆ E.domain := by
    intro w hw
    have hw' := hw
    simp [MixedChartData.ordinaryDomain] at hw'
    exact hw'.1.1.1
  have hb₁ : ContinuousOn (fun w => E.background w (g.leadingNode d)) Y.ordinaryDomain :=
    (E.background_analytic (g.leadingNode d)).continuousOn.mono hdom
  have hb₂ : ContinuousOn (fun w => E.background w (g.leadingNode (otherMixedClock d)))
      Y.ordinaryDomain :=
    (E.background_analytic (g.leadingNode (otherMixedClock d))).continuousOn.mono hdom
  have hb₃ : ContinuousOn (fun w => E.background w g.ratioNode) Y.ordinaryDomain :=
    (E.background_analytic g.ratioNode).continuousOn.mono hdom
  have hsum : ContinuousOn
      (fun w => E.background w (g.leadingNode d) -
        E.background w (g.leadingNode (otherMixedClock d)) - E.background w g.ratioNode)
      Y.ordinaryDomain := (hb₁.sub hb₂).sub hb₃
  have hexp : ContinuousOn (fun w => Complex.exp
      (E.background w (g.leadingNode d) -
        E.background w (g.leadingNode (otherMixedClock d)) - E.background w g.ratioNode))
      Y.ordinaryDomain :=
    Complex.continuous_exp.continuousOn.comp hsum (by intro w hw; exact Set.mem_univ _)
  change ContinuousOn (fun w =>
    ((g.leadingCoeff d / g.leadingCoeff (otherMixedClock d) : ℝ) : ℂ) *
      Complex.exp (E.background w (g.leadingNode d) -
        E.background w (g.leadingNode (otherMixedClock d)) - E.background w g.ratioNode))
    Y.ordinaryDomain
  exact continuousOn_const.mul hexp

set_option maxHeartbeats 1000000 in
/-- The rooms of the fast-damping presentations are open. Source: `08-mixed.tex:791–815,1138–1183`. -/
theorem fastPresRoom_isOpen {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (Φ : MixedFastChartLibrary S)
    (ε r ra rs rp ν : ℝ) (s : Bool) (p : ℤ) : IsOpen (fastPresRoom g Y Φ ε r ra rs rp ν s p) := by
  classical
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Q := fastPoleRatio g E
  let U : Set X := (Prod.snd : X → ComplexSpace n) ⁻¹' Y.ordinaryDomain
  have hU : IsOpen U := by
    change IsOpen ((Prod.snd : X → ComplexSpace n) ⁻¹' Y.ordinaryDomain)
    exact (isOpen_fastChartOrdinaryDomain Y).preimage continuous_snd
  have hpt : ContinuousOn (fun y : X => fastCoefficientPoint Y y.2) U := by
    change ContinuousOn (fun y : X => fastCoefficientPoint Y y.2)
      ((Prod.snd : X → ComplexSpace n) ⁻¹' Y.ordinaryDomain)
    exact (continuousOn_fastCoefficientPoint Y).comp continuous_snd.continuousOn
      (by intro y hy; exact hy)
  have hAmpMap : Continuous (fun pt : MixedCoefficientPoint S => fastAmplitudes pt) := by
    unfold fastAmplitudes
    fun_prop
  have hAmp : ContinuousOn (fun y : X => ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖) U :=
    (continuous_norm.comp hAmpMap).continuousOn.comp hpt (by intro y hy; exact Set.mem_univ _)
  have hStateMap : Continuous (fun pt : MixedCoefficientPoint S => ‖pt.2.2.1‖) := by fun_prop
  have hState : ContinuousOn (fun y : X => ‖(fastCoefficientPoint Y y.2).2.2.1‖) U :=
    hStateMap.continuousOn.comp hpt (by intro y hy; exact Set.mem_univ _)
  have hParamMap : Continuous (fun pt : MixedCoefficientPoint S =>
      ‖pt.2.2.2 - complexify S.parameterCenter‖) := by fun_prop
  have hParam : ContinuousOn (fun y : X =>
      ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖) U :=
    hParamMap.continuousOn.comp hpt (by intro y hy; exact Set.mem_univ _)
  have hUnitOrd : ContinuousOn (fun y : X => g.ratioUnit E y.2) U := by
    change ContinuousOn (fun y : X => (g.ratioUnit E) y.2)
      ((Prod.snd : X → ComplexSpace n) ⁻¹' Y.ordinaryDomain)
    exact (continuousOn_fastRatioUnit g Y).comp continuous_snd.continuousOn
      (by intro y hy; exact hy)
  have hUnitNorm : ContinuousOn (fun y : X => ‖g.ratioUnit E y.2‖) U :=
    continuous_norm.continuousOn.comp hUnitOrd (by intro y hy; exact Set.mem_univ _)
  have hCorrNum : Continuous (fun y : X => 1 + ∑ t, Q.numerator t y.2 * y.1 t) := by
    change Continuous (fun y : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) =>
      1 + ∑ t, Q.numerator t y.2 * y.1 t)
    dsimp [Q, fastPoleRatio]
    fun_prop
  have hUnitProd : ContinuousOn
      (fun y : X => g.ratioUnit E y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t)) U :=
    hUnitOrd.mul hCorrNum.continuousOn
  let ampSet : Set X := {y | ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ < ra}
  let stateSet : Set X := {y | ‖(fastCoefficientPoint Y y.2).2.2.1‖ < rs}
  let paramSet : Set X :=
    {y | ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ < rp}
  let slotSet : Set X := {y | ∀ t, ‖y.1 t‖ < r}
  let unitProdSet : Set X :=
    {y | g.ratioUnit E y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) ≠ 0}
  let unitNormSet : Set X := {y | 2048 * ε < ‖g.ratioUnit E y.2‖}
  have hAmpOpen : IsOpen (U ∩ ampSet) := by
    change IsOpen (U ∩ (fun y : X => ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖) ⁻¹'
      Set.Iio ra)
    exact hAmp.isOpen_inter_preimage hU isOpen_Iio
  have hStateOpen : IsOpen (U ∩ stateSet) := by
    change IsOpen (U ∩ (fun y : X => ‖(fastCoefficientPoint Y y.2).2.2.1‖) ⁻¹' Set.Iio rs)
    exact hState.isOpen_inter_preimage hU isOpen_Iio
  have hParamOpen : IsOpen (U ∩ paramSet) := by
    change IsOpen (U ∩ (fun y : X =>
      ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖) ⁻¹' Set.Iio rp)
    exact hParam.isOpen_inter_preimage hU isOpen_Iio
  have hSlotOpen : IsOpen slotSet := by
    have hpi : IsOpen (Set.pi Set.univ
        (fun _ : Fin (Fintype.card (FastSlotIndex g)) => Metric.ball (0 : ℂ) r)) :=
      isOpen_set_pi Set.finite_univ (fun _ _ => Metric.isOpen_ball)
    have hpre : IsOpen ((fun y : X => y.1) ⁻¹' Set.pi Set.univ
        (fun _ : Fin (Fintype.card (FastSlotIndex g)) => Metric.ball (0 : ℂ) r)) :=
      hpi.preimage continuous_fst
    have heq : slotSet = (fun y : X => y.1) ⁻¹' Set.pi Set.univ
        (fun _ : Fin (Fintype.card (FastSlotIndex g)) => Metric.ball (0 : ℂ) r) := by
      ext y
      simp [slotSet, Set.mem_pi, Metric.mem_ball, dist_eq_norm]
    rw [heq]
    exact hpre
  have hUnitProdOpen : IsOpen (U ∩ unitProdSet) := by
    change IsOpen (U ∩ (fun y : X =>
      g.ratioUnit E y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t)) ⁻¹' ({0}ᶜ))
    exact hUnitProd.isOpen_inter_preimage hU isOpen_compl_singleton
  have hUnitNormOpen : IsOpen (U ∩ unitNormSet) := by
    change IsOpen (U ∩ (fun y : X => ‖g.ratioUnit E y.2‖) ⁻¹' Set.Ioi (2048 * ε))
    exact hUnitNorm.isOpen_inter_preimage hU isOpen_Ioi
  let baseSet : Set X :=
    (U ∩ ampSet) ∩ (U ∩ stateSet) ∩ (U ∩ paramSet) ∩ slotSet ∩
      (U ∩ unitProdSet) ∩ (U ∩ unitNormSet)
  have hBase : IsOpen baseSet := by
    simpa [baseSet, inter_assoc] using
      hAmpOpen.inter (hStateOpen.inter (hParamOpen.inter
        (hSlotOpen.inter (hUnitProdOpen.inter hUnitNormOpen))))
  let basePred : X → Prop := fun y => y.2 ∈ Y.ordinaryDomain ∧
      ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ < ra ∧
      ‖(fastCoefficientPoint Y y.2).2.2.1‖ < rs ∧
      ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ < rp ∧
      (∀ t, ‖y.1 t‖ < r) ∧
      g.ratioUnit E y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) ≠ 0 ∧
      2048 * ε < ‖g.ratioUnit E y.2‖
  have hBase_eq : baseSet = {y | basePred y} := by
    ext y
    simp only [baseSet, ampSet, stateSet, paramSet, slotSet, unitProdSet, unitNormSet, U,
      basePred,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨hO₁, hA⟩, ⟨hO₂, hS⟩⟩, ⟨hO₃, hP⟩⟩, hSlots⟩,
          ⟨hO₄, hProd⟩⟩, ⟨hO₅, hUnit⟩⟩
      exact ⟨hO₁, hA, hS, hP, hSlots, hProd, hUnit⟩
    · rintro ⟨hO, hA, hS, hP, hSlots, hProd, hUnit⟩
      exact ⟨⟨⟨⟨⟨⟨hO, hA⟩, ⟨hO, hS⟩⟩, ⟨hO, hP⟩⟩, hSlots⟩,
        ⟨hO, hProd⟩⟩, ⟨hO, hUnit⟩⟩
  have hRegSlot : IsOpen {y : X | y.1 Q.inverseSlot ≠ 0} := by
    change IsOpen ((fun y : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) =>
      y.1 Q.inverseSlot) ⁻¹' ({0}ᶜ))
    exact isOpen_compl_singleton.preimage (by fun_prop)
  have hCorrDen : Continuous (fun y : X => 1 + ∑ t, Q.denominator t y.2 * y.1 t) := by
    change Continuous (fun y : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) =>
      1 + ∑ t, Q.denominator t y.2 * y.1 t)
    dsimp [Q, fastPoleRatio]
    fun_prop
  have hRegDen : IsOpen {y : X | 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0} :=
    isOpen_compl_singleton.preimage hCorrDen
  let regSet : Set X := {y | Q.Regular y}
  have hReg : IsOpen regSet := by
    change IsOpen ({y : X | y.1 Q.inverseSlot ≠ 0} ∩
      {y : X | 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0})
    exact hRegSlot.inter hRegDen
  let V : Set X := U ∩ {y : X | Q.Regular y}
  have hV : IsOpen V := hU.inter hReg
  have hNum : ContinuousOn
      (fun y : X => Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t)) U := by
    change ContinuousOn
      (fun y : X => g.ratioUnit E y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t)) U
    exact hUnitProd
  have hDen : Continuous (fun y : X => y.1 Q.inverseSlot *
      (1 + ∑ t, Q.denominator t y.2 * y.1 t)) := by
    change Continuous (fun y : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) =>
      y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t))
    dsimp [Q, fastPoleRatio]
    fun_prop
  have hValue : ContinuousOn (fun y : X => Q.value y) V := by
    change ContinuousOn (fun y : X =>
      Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
        (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t))) V
    exact (hNum.mono Set.inter_subset_left).div
      (hDen.continuousOn.mono Set.inter_subset_left) (by
        intro y hy
        have hyreg : Q.Regular y := hy.2
        exact mul_ne_zero hyreg.1 hyreg.2)
  have hParamCoord : ContinuousOn
      (fun y : X => (fastCoefficientPoint Y y.2).2.2.2) V := by
    have hc : Continuous (fun pt : MixedCoefficientPoint S => pt.2.2.2) := by fun_prop
    exact hc.continuousOn.comp (hpt.mono Set.inter_subset_left)
      (by intro y hy; exact Set.mem_univ _)
  have hChartMap : ContinuousOn
      (fun y : X => (Q.value y, ((0 : ℂ), (fastCoefficientPoint Y y.2).2.2.2))) V := by
    exact hValue.prodMk (continuousOn_const.prodMk hParamCoord)
  let chartSet : Set X := {y | (Q.value y, ((0 : ℂ), (fastCoefficientPoint Y y.2).2.2.2)) ∈
    mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) rp}
  have hChartOpen : IsOpen (V ∩ chartSet) := by
    change IsOpen (V ∩ (fun y : X =>
      (Q.value y, ((0 : ℂ), (fastCoefficientPoint Y y.2).2.2.2))) ⁻¹'
        mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) rp)
    exact hChartMap.isOpen_inter_preimage hV
      (isOpen_mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) rp)
  have hRadius : Continuous (fun y : X =>
      2 * ‖fastSlotAt g y.1 .shift (by simp [FastSlot.Valid])‖) := by
    change Continuous (fun y : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) =>
      2 * ‖y.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖)
    fun_prop
  have hDiskMap : ContinuousOn (fun y : X => (Q.value y, 2 *
      ‖fastSlotAt g y.1 .shift (by simp [FastSlot.Valid])‖)) V :=
    hValue.prodMk hRadius.continuousOn
  let diskSet : Set X := {y | ∀ z : ℂ,
    ‖z‖ ≤ 2 * ‖fastSlotAt g y.1 .shift (by simp [FastSlot.Valid])‖ →
    mixedChartPoleFree S (fastFiberOrder ν) (Q.value y) z}
  have hDiskOpen : IsOpen (V ∩ diskSet) := by
    change IsOpen (V ∩ (fun y : X =>
      (Q.value y, 2 * ‖fastSlotAt g y.1 .shift (by simp [FastSlot.Valid])‖)) ⁻¹'
        {q : ℂ × ℝ | ∀ z : ℂ, ‖z‖ ≤ q.2 →
          mixedChartPoleFree S (fastFiberOrder ν) q.1 z})
    exact hDiskMap.isOpen_inter_preimage hV
      (isOpen_mixedChartPoleFreeDisk S (fastFiberOrder ν))
  let stageSet : Set X := (V ∩ chartSet) ∩ (V ∩ diskSet)
  have hStage : IsOpen stageSet := hChartOpen.inter hDiskOpen
  have hStage_eq : stageSet = {y : X | y.2 ∈ Y.ordinaryDomain ∧ Q.Regular y ∧
      (Q.value y, ((0 : ℂ), (fastCoefficientPoint Y y.2).2.2.2)) ∈
        mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) rp ∧
      (∀ z : ℂ,
        ‖z‖ ≤ 2 * ‖fastSlotAt g y.1 .shift (by simp [FastSlot.Valid])‖ →
        mixedChartPoleFree S (fastFiberOrder ν) (Q.value y) z)} := by
    ext y
    simp only [stageSet, V, chartSet, diskSet, U, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_preimage]
    tauto
  have hShiftValid : FastSlot.Valid g .shift := by
    simp [FastSlot.Valid]
  have hShiftProofEq : (True.intro : FastSlot.Valid g .shift) = hShiftValid :=
    Subsingleton.elim _ _
  have hFastShiftEq (u : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
      fastSlotAt g u .shift (True.intro : FastSlot.Valid g .shift) =
        fastSlotAt g u .shift hShiftValid := by
    exact congrArg (fun hu => fastSlotAt g u .shift hu) hShiftProofEq
  let roomFalsePred : X → Prop := fun y => y.2 ∈ Y.ordinaryDomain ∧
        ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ < ra ∧
        ‖(fastCoefficientPoint Y y.2).2.2.1‖ < rs ∧
        ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ < rp ∧
        (∀ t, ‖y.1 t‖ < r) ∧
        g.ratioUnit E y.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 ∧
        (fastPoleRatio g E).Regular y ∧
        ((fastPoleRatio g E).value y, ((0 : ℂ), (fastCoefficientPoint Y y.2).2.2.2)) ∈
          mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) rp ∧
        (∀ z : ℂ, ‖z‖ ≤ 2 * ‖fastSlotAt g y.1 .shift hShiftValid‖ →
          mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g E).value y) z) ∧
        2048 * ε < ‖g.ratioUnit E y.2‖
  have hRoomFalse : fastPresRoom g Y Φ ε r ra rs rp ν false p =
      {y : X | roomFalsePred y} := by
    ext y
    simp only [fastPresRoom, Set.mem_ofPred_eq, true_implies, hFastShiftEq, roomFalsePred]
    simp only [and_assoc]
    change roomFalsePred y ↔ y ∈ {z : X | roomFalsePred z}
    exact Iff.of_eq (Set.mem_ofPred_eq (x := y) (p := roomFalsePred)).symm
  cases s with
  | true =>
      rw [show fastPresRoom g Y Φ ε r ra rs rp ν true p = baseSet by
        ext y
        simp only [fastPresRoom, Set.mem_ofPred_eq]
        have htf : (true = false) = False := by decide
        rw [htf]
        simp only [false_implies, true_and]
        rw [hBase_eq]
        change basePred y ↔ y ∈ {z : X | basePred z}
        exact Iff.of_eq (Set.mem_ofPred_eq (x := y) (p := basePred)).symm]
      exact hBase
  | false =>
      rw [show fastPresRoom g Y Φ ε r ra rs rp ν false p = baseSet ∩ stageSet by
        rw [hRoomFalse]
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        rw [hBase_eq, hStage_eq]
        simp only [Set.mem_ofPred_eq]
        tauto]
      exact hBase.inter hStage

end Hilbert16.MixedLayers
