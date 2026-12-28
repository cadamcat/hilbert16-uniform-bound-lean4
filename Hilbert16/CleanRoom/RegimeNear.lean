import Hilbert16.Blueprint.FlagCalculus.BackgroundReevaluation
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets
/-! # Regimes through free inputs displaced by bounded amounts

The free inputs are the free scales themselves, and the dependent
logarithms are affine in all scales. A bounded change of the free
inputs therefore only changes the backgrounds of the triangular
relations by bounded amounts. The bounded-background stability of the
selected flag then gives a regime again along a subsequence.
Source: `02-flags.tex:192–259`, `05-elimination.tex:96–98,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open private Hilbert16.PositivePackets.exists_heightSeparated_subsequence
  Hilbert16.PositivePackets.bounded_background_saturation_cut
  from Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets

variable {T S : Type} {m k n l : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {C : PacketCore T F n b} {D : PacketCore S F l c}

/-- Place a displacement of the free inputs on the free nodes. -/
def freeShift (F : FlagSignature m k) (δ : Fin k → ℝ) : Space m :=
  fun j => ∑ i, if F.freeNode i = j then δ i else 0

theorem freeShift_free (δ : Fin k → ℝ) (i : Fin k) : freeShift F δ (F.freeNode i) = δ i := by
  simp only [freeShift, F.freeNode.injective.eq_iff]
  rw [Finset.sum_ite_eq' Finset.univ i δ]
  simp

theorem freeShift_dependent (δ : Fin k → ℝ) {j : Fin m} (hj : j ∉ range F.freeNode) :
    freeShift F δ j = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  exact fun h => hj ⟨i, h⟩

theorem abs_freeShift_le {δ : Fin k → ℝ} {E : ℝ} (hE : 0 ≤ E) (h : ∀ i, |δ i| ≤ E) (j : Fin m) :
    |freeShift F δ j| ≤ E := by
  by_cases hj : j ∈ range F.freeNode
  · obtain ⟨i, rfl⟩ := hj
    rw [freeShift_free]
    exact h i
  · rw [freeShift_dependent δ hj, abs_zero]
    exact hE

private theorem background_bound' (C : PacketCore T F n b) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ C.realDomain, ∀ i, |C.realBackgroundFunction x i| ≤ M := by
  obtain ⟨M, hM, bound⟩ := C.real_background_bounded
  refine ⟨M, hM, fun x hx i => ?_⟩
  have est := bound x hx i
  rw [C.realBackground_identity] at est
  simpa only [Complex.norm_real, Real.norm_eq_abs] using est

/-- A bounded quantity divided by a divergent one tends to zero. -/
theorem tendsto_bounded_div_atTop {f g : ℕ → ℝ} {E : ℝ} (hf : ∀ a, |f a| ≤ E)
    (hg : Tendsto g atTop atTop) : Tendsto (fun a => f a / g a) atTop (𝓝 0) := by
  have lim : Tendsto (fun a => E / g a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with a ha
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right (hf a) ha.le

/-- Bounded shifts of two divergent sequences keep a vanishing ratio. -/
theorem tendsto_ratio_shift {wi wj ei ej : ℕ → ℝ} {E : ℝ} (hi : Tendsto wi atTop atTop)
    (hj : Tendsto wj atTop atTop) (hei : ∀ a, |ei a| ≤ E) (hej : ∀ a, |ej a| ≤ E)
    (h : Tendsto (fun a => wj a / wi a) atTop (𝓝 0)) :
    Tendsto (fun a => (wj a + ej a) / (wi a + ei a)) atTop (𝓝 0) := by
  have ri := tendsto_bounded_div_atTop hei hi
  have rj := tendsto_bounded_div_atTop hej hj
  have lim : Tendsto (fun a => wj a / wi a * ((1 + ej a / wj a) / (1 + ei a / wi a)))
      atTop (𝓝 (0 * ((1 + 0) / (1 + 0)))) :=
    h.mul ((tendsto_const_nhds.add rj).div (tendsto_const_nhds.add ri) (by norm_num))
  rw [show (0 : ℝ) * ((1 + 0) / (1 + 0)) = 0 by norm_num] at lim
  refine lim.congr' ?_
  filter_upwards [hi.eventually (eventually_gt_atTop E), hj.eventually (eventually_gt_atTop E)]
    with a ha hb
  have E0 : 0 ≤ E := (abs_nonneg _).trans (hei a)
  have wi0 : 0 < wi a := lt_of_le_of_lt E0 ha
  have wj0 : 0 < wj a := lt_of_le_of_lt E0 hb
  have si : 0 < wi a + ei a := by
    have := neg_abs_le (ei a)
    linarith [hei a]
  have si' : wi a + ei a ≠ 0 := si.ne'
  rw [one_add_div wi0.ne', one_add_div wj0.ne']
  field_simp <;> ring

/-- A bounded shift of a divergent sequence keeps a vanishing logarithmic ratio. -/
theorem tendsto_log_ratio_shift {wi wj ej : ℕ → ℝ} {E : ℝ} (hi : Tendsto wi atTop atTop)
    (hj : Tendsto wj atTop atTop) (hej : ∀ a, |ej a| ≤ E)
    (h : Tendsto (fun a => Real.log (wj a) / Real.log (wi a)) atTop (𝓝 0)) :
    Tendsto (fun a => Real.log (wj a + ej a) / Real.log (wi a)) atTop (𝓝 0) := by
  have rj := tendsto_bounded_div_atTop hej hj
  have one : Tendsto (fun a => Real.log (1 + ej a / wj a)) atTop (𝓝 0) := by
    have t : Tendsto (fun a => 1 + ej a / wj a) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add rj
    rw [add_zero] at t
    have c := (Real.continuousAt_log one_ne_zero).tendsto.comp t
    rw [Real.log_one] at c
    exact c
  have second : Tendsto (fun a => Real.log (1 + ej a / wj a) / Real.log (wi a)) atTop (𝓝 0) :=
    one.div_atTop (Real.tendsto_log_atTop.comp hi)
  have sum := h.add second
  rw [add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop E)] with a hb
  have E0 : 0 ≤ E := (abs_nonneg _).trans (hej a)
  have wj0 : 0 < wj a := lt_of_le_of_lt E0 hb
  have s : 0 < 1 + ej a / wj a := by
    rw [one_add_div wj0.ne']
    exact div_pos (by linarith [neg_abs_le (ej a), hej a]) wj0
  have e : wj a + ej a = wj a * (1 + ej a / wj a) := by
    field_simp <;> ring
  rw [e, Real.log_mul wj0.ne' s.ne', add_div]

/-- Two consecutive heights absorb a bounded shift of the upper scale. -/
theorem le_exp_of_large {x E : ℝ} (hx : E ≤ x) (hE : 0 ≤ E) : x + E ≤ Real.exp x := by
  have q := Real.quadratic_le_exp_of_nonneg (hE.trans hx)
  nlinarith [sq_nonneg (x - 1)]

/-- Free inputs displaced by bounded amounts from those of a regime
witness, with converging ordinary inputs in the room of another core on
the same flag, contain a regime of that core along a subsequence.
Source: `02-flags.tex:192–259`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:96–98,495–506`. -/
theorem regimeAt_of_free_near (A : PacketRegimeWitness C) (D : PacketCore S F l c)
    (x : ℕ → Space (l + k)) (inside : ∀ a, x a ∈ D.realDomain)
    (ord : Tendsto (fun a i => x a (Fin.castAdd k i)) atTop (𝓝 c)) {E : ℝ}
    (near : ∀ a i, |x a (Fin.natAdd l i) - A.point a (Fin.natAdd n i)| ≤ E) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D (x ∘ s) := by
  classical
  let E₀ := max E 0
  have hE₀ : 0 ≤ E₀ := le_max_right _ _
  let δ : ℕ → Fin k → ℝ := fun a i => x a (Fin.natAdd l i) - A.point a (Fin.natAdd n i)
  have hδ : ∀ a i, |δ a i| ≤ E₀ := fun a i => (near a i).trans (le_max_left _ _)
  let e : ℕ → Space m := fun a => freeShift F (δ a)
  have he : ∀ a j, |e a j| ≤ E₀ := fun a j => abs_freeShift_le hE₀ (hδ a) j
  let u : ℕ → Space m := fun a => D.realScaleFunction (x a)
  let v : ℕ → Space m := fun a => D.realBackgroundFunction (x a)
  let w : ℕ → Space m := fun a => u a - e a
  let v' : ℕ → Space m := fun a i => v a i + ∑ j, F.coefficient i j * e a j
  obtain ⟨M₁, pos₁, oldBound⟩ := background_bound' C
  obtain ⟨M₂, pos₂, newBound⟩ := background_bound' D
  let cc : ℝ := ∑ i, ∑ j, |F.coefficient i j|
  have cc0 : 0 ≤ cc := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M := max M₁ (M₂ + cc * E₀)
  have pos : 0 ≤ M := pos₁.le.trans (le_max_left _ _)
  have boundv : ∀ a i, |v a i| ≤ M := fun a i =>
    ((newBound (x a) (inside a) i).trans (le_add_of_nonneg_right (mul_nonneg cc0 hE₀))).trans
      (le_max_right _ _)
  have boundv' : ∀ a i, |v' a i| ≤ M := by
    intro a i
    have row : |∑ j, F.coefficient i j * e a j| ≤ cc * E₀ := by
      calc |∑ j, F.coefficient i j * e a j| ≤ ∑ j, |F.coefficient i j * e a j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |F.coefficient i j| * E₀ := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he a j) (abs_nonneg _)
        _ = (∑ j, |F.coefficient i j|) * E₀ := (Finset.sum_mul _ _ _).symm
        _ ≤ cc * E₀ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i => ∑ j, |F.coefficient i j|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)) hE₀
    calc |v' a i| ≤ |v a i| + |∑ j, F.coefficient i j * e a j| := abs_add_le _ _
      _ ≤ M₂ + cc * E₀ := add_le_add (newBound (x a) (inside a) i) row
      _ ≤ M := le_max_right _ _
  -- the free scales of the anchors
  have anchorFree : ∀ a i, A.flag.scale a (F.freeNode i) = A.point a (Fin.natAdd n i) := by
    intro a i
    rw [A.flag_scale, ← C.realScale_identity _ (A.admissible a), Target.independent C _ (A.admissible a)]
  have uFree : ∀ a i, u a (F.freeNode i) = x a (Fin.natAdd l i) := fun a i =>
    Target.independent D (x a) (inside a) i
  have wFree : ∀ a i, w a (F.freeNode i) = A.flag.scale a (F.freeNode i) := by
    intro a i
    change u a (F.freeNode i) - freeShift F (δ a) (F.freeNode i) = _
    rw [freeShift_free, uFree, anchorFree]
    simp only [δ]
    ring
  have wDep : ∀ a j, j ∉ range F.freeNode → w a j = u a j := by
    intro a j hj
    change u a j - freeShift F (δ a) j = u a j
    rw [freeShift_dependent _ hj, sub_zero]
  have uPos : ∀ a j, 0 < u a j := fun a j => by
    change 0 < D.realScaleFunction (x a) j
    rw [D.realScale_identity _ (inside a)]
    exact Real.exp_pos _
  have wPos : ∀ a j, 0 < w a j := by
    intro a j
    by_cases hj : j ∈ range F.freeNode
    · obtain ⟨i, rfl⟩ := hj
      rw [wFree]
      exact A.flag.positive a _
    · rw [wDep a j hj]
      exact uPos a j
  have wLog : ∀ a j, j ∉ range F.freeNode →
      Real.log (w a j) = ∑ i, F.coefficient j i * w a i + v' a j := by
    intro a j hj
    rw [wDep a j hj]
    have law := Target.dependent D (x a) (inside a) j hj
    change Real.log (u a j) = ∑ i, F.coefficient j i * u a i + v a j at law
    rw [law]
    simp only [v', w, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have eqW : ∀ a, w a = A.flag.backgroundVariation.scale a (v' a) := fun a =>
    A.flag.backgroundVariation.unique_scales a (v' a) (w a) (wPos a) (wFree a) (wLog a)
  -- compactness of the two background sequences
  let pair : ℕ → Space m × Space m := fun a => (v a, v' a)
  have compact : ∀ a, pair a ∈ Metric.closedBall (0 : Space m) M ×ˢ Metric.closedBall 0 M := by
    intro a
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg pos]
      exact fun i => by rw [Real.norm_eq_abs]; exact boundv a i
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg pos]
      exact fun i => by rw [Real.norm_eq_abs]; exact boundv' a i
  obtain ⟨limit, _, s, grow, converges⟩ :=
    ((isCompact_closedBall (0 : Space m) M).prod (isCompact_closedBall 0 M)).tendsto_subseq compact
  have convV : Tendsto (v ∘ s) atTop (𝓝 limit.1) := (continuous_fst.tendsto _).comp converges
  have convV' : Tendsto (v' ∘ s) atTop (𝓝 limit.2) := (continuous_snd.tendsto _).comp converges
  -- stability of the reevaluated scales
  have samples : Tendsto (fun a : ℕ => (a, v' a)) atTop (backgroundVariationFilter m M) :=
    tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall boundv'))
  obtain ⟨stable⟩ := Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof
    A.flag A.flag_saturated A.flag.backgroundVariation
  have divW (i : Fin m) : Tendsto (fun a => w a i) atTop atTop := by
    simpa only [Function.comp_def, ← eqW] using (stable.divergent M pos i).comp samples
  have sepW (i j : Fin m) (lt : i < j) : Tendsto (fun a => w a j / w a i) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← eqW] using (stable.separated M pos i j lt).comp samples
  have uSplit : ∀ a j, u a j = w a j + e a j := fun a j => by simp only [w, Pi.sub_apply]; ring
  have divU (i : Fin m) : Tendsto (fun a => u a i) atTop atTop := by
    refine tendsto_atTop_mono (fun a => ?_) (tendsto_atTop_add_const_right atTop (-E₀) (divW i))
    rw [uSplit]
    linarith [neg_le_of_abs_le (he a i)]
  have sepU (i j : Fin m) (lt : i < j) : Tendsto (fun a => u a j / u a i) atTop (𝓝 0) := by
    have t := tendsto_ratio_shift (divW i) (divW j) (fun a => he a i) (fun a => he a j)
      (sepW i j lt)
    refine t.congr fun a => ?_
    rw [uSplit a i, uSplit a j]
  let raw : FlagSequence F := {
    scale := u ∘ s
    positive := fun a i => uPos (s a) i
    diverges := fun i => (divU i).comp grow.tendsto_atTop
    hierarchy := fun i j lt => (sepU i j lt).comp grow.tendsto_atTop
    background := v ∘ s
    backgroundLimit := limit.1
    background_converges := convV
    exact_dependency := fun a => Target.dependent D _ (inside (s a)) }
  let rawW : FlagSequence F := {
    scale := w ∘ s
    positive := fun a i => wPos (s a) i
    diverges := fun i => (divW i).comp grow.tendsto_atTop
    hierarchy := fun i j lt => (sepW i j lt).comp grow.tendsto_atTop
    background := v' ∘ s
    backgroundLimit := limit.2
    background_converges := convV'
    exact_dependency := fun a => wLog (s a) }
  obtain ⟨t, mono, heights⟩ := Hilbert16.PositivePackets.exists_heightSeparated_subsequence raw
  let sub := s ∘ t
  have strict : StrictMono sub := grow.comp mono
  let old := reindex A sub strict
  let new := raw.reindex t mono
  let newW := rawW.reindex t mono
  have anchorBound (a : ℕ) (i : Fin m) : |old.flag.background a i| ≤ M := by
    rw [old.flag_background, C.realBackground_identity, Complex.ofReal_re]
    exact (oldBound _ (old.admissible a) i).trans (le_max_left _ _)
  have reevaluate (a : ℕ) :
      newW.scale a = old.flag.backgroundVariation.scale a (newW.background a) :=
    old.flag.backgroundVariation.unique_scales a _ _ (fun i => wPos (sub a) i)
      (fun i => wFree (sub a) i) (fun i hi => wLog (sub a) i hi)
  obtain ⟨stable'⟩ := Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof
    old.flag old.flag_saturated old.flag.backgroundVariation
  have cut := Hilbert16.PositivePackets.bounded_background_saturation_cut old.flag
    old.flag_saturated old.flag.backgroundVariation stable' newW M pos anchorBound
    (fun a i => boundv' (sub a) i) reevaluate
  have divNewW (i : Fin m) : Tendsto (fun a => newW.scale a i) atTop atTop :=
    (divW i).comp strict.tendsto_atTop
  have divNew (i : Fin m) : Tendsto (fun a => new.scale a i) atTop atTop :=
    (divU i).comp strict.tendsto_atTop
  have sat : Saturated new := by
    refine ⟨heights, fun i j hi hj hclass => ?_⟩
    have depEq : ∀ a, new.scale a i = newW.scale a i := fun a => (wDep (sub a) i hi).symm
    have freeEq : ∀ a, new.scale a j = newW.scale a j + e (sub a) j := fun a => uSplit (sub a) j
    have classW : SameHeight newW i j := by
      obtain ⟨⟨N, hN⟩, ⟨N', hN'⟩⟩ := hclass
      refine ⟨⟨N + 1, ?_⟩, ⟨N' + 1, ?_⟩⟩
      · filter_upwards [hN, (divNewW j).eventually (eventually_ge_atTop E₀)] with a ha hb
        rw [← depEq, Function.iterate_succ_apply]
        refine ha.trans (Real.exp_monotone.iterate N ?_)
        rw [freeEq]
        exact (by linarith [le_abs_self (e (sub a) j), he (sub a) j] :
          newW.scale a j + e (sub a) j ≤ newW.scale a j + E₀).trans (le_exp_of_large hb hE₀)
      · filter_upwards [hN', (divNew j).eventually (eventually_ge_atTop E₀)] with a ha hb
        rw [← depEq, Function.iterate_succ_apply']
        have step : newW.scale a j ≤ new.scale a j + E₀ := by
          rw [freeEq]
          linarith [neg_abs_le (e (sub a) j), he (sub a) j]
        exact step.trans ((le_exp_of_large hb hE₀).trans (Real.exp_monotone ha))
    obtain ⟨lt, tend⟩ := cut i j hi hj classW
    refine ⟨lt, ?_⟩
    have t := tendsto_log_ratio_shift (divNewW i) (divNewW j) (fun a => he (sub a) j) tend
    refine t.congr fun a => ?_
    rw [depEq a, freeEq a]
  refine ⟨sub, strict, ⟨x ∘ sub, fun a => inside _, ord.comp strict.tendsto_atTop, new, sat,
    ?_, ?_⟩, rfl⟩
  · exact fun a i => D.realScale_identity _ (inside (sub a)) i
  · intro a i
    rw [D.realBackground_identity, Complex.ofReal_re]
    rfl

/-- A property holding eventually along every regime witness holds on a
fixed ordinary ball about the base, at every point of the room whose
free inputs lie within a fixed distance of those of the anchors.
Source: `04-calculus.tex:561–586`, `05-elimination.tex:96–98,495–506`. -/
theorem ordinary_free_box (A : PacketRegimeWitness C) (P : Space (n + k) → Prop)
    (test : ∀ B : PacketRegimeWitness C, ∀ᶠ q in atTop, P (B.point q)) (E : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ y ∈ C.realDomain,
      (∀ j, dist (y (Fin.castAdd k j)) (b j) < r) →
      (∀ i, |y (Fin.natAdd n i) - A.point q (Fin.natAdd n i)| ≤ E) → P y := by
  classical
  by_contra absent
  have bad : ∀ a : ℕ, ∃ᶠ q in atTop, ∃ y ∈ C.realDomain,
      (∀ j, dist (y (Fin.castAdd k j)) (b j) < 1 / ((a : ℝ) + 1)) ∧
      (∀ i, |y (Fin.natAdd n i) - A.point q (Fin.natAdd n i)| ≤ E) ∧ ¬ P y := by
    intro a
    by_contra none
    apply absent
    refine ⟨1 / ((a : ℝ) + 1), by positivity, ?_⟩
    rw [Filter.not_frequently] at none
    filter_upwards [none] with q hq y hy near₁ near₂
    by_contra hP
    exact hq ⟨y, hy, near₁, near₂, hP⟩
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_forall_of_frequently bad
  choose y hy near₁ near₂ hP using hbad
  let A' := reindex A φ hφ
  have ord : Tendsto (fun a i => y a (Fin.castAdd k i)) atTop (𝓝 b) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun a => (near₁ a j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s, hs, B, hB⟩ := regimeAt_of_free_near A' C y hy ord (E := E) near₂
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (test B)
  have := hQ Q le_rfl
  rw [hB] at this
  exact hP (s Q) this

#print axioms freeShift_free
#print axioms tendsto_ratio_shift
#print axioms tendsto_log_ratio_shift
#print axioms regimeAt_of_free_near
#print axioms ordinary_free_box

end Hilbert16.CleanRoom
