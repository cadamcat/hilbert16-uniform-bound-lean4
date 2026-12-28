import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.DependentFreeGapJets
import Hilbert16.ChartRoomContinuation.DependentGapGrowth
import Hilbert16.ChartRoomContinuation.FreeGapGrowth
import Hilbert16.ChartRoomContinuation.FreeGapJets
import Hilbert16.ChartRoomContinuation.InterpolatedDependentGapJets
import Hilbert16.ChartRoomContinuation.InterpolatedLogJets
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
/-! # Assembling real bounds on a mixed chart path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
open scoped Topology

/-- After a dependent node with a free successor, the nodes through its
leading child are all free. Source: `02-flags.tex:470–492`. -/
def DependentFreeRuns {m k : ℕ} (F : FlagSignature m k) : Prop :=
  ∀ {d e j : Fin m}, e.val = d.val + 1 → e ∈ range F.freeNode → LeadingChild F d j →
    ∀ l, e ≤ l → l ≤ j → l ∈ range F.freeNode

theorem dependentFreeRuns_of_saturated {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : Saturated A) : DependentFreeRuns F := by
  intro d e j adjacent free child l later before
  have hd : d < e := Fin.lt_def.mpr (by omega)
  exact free_of_between_leading hA child.1 adjacent free child (hd.trans_le later) before

/-- Adjacent real gaps supply the bounds for every gap. The real inputs
are the original logarithms, and all choices are eventual on their fixed
path. Source: `02-flags.tex:493–508`. -/
theorem interpolatedPath_real_gaps_of_adjacent
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P) (N : ℕ)
    (adjacent : ∀ i j : Fin m, j.val = i.val + 1 →
      ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop,
        JetsAt N K p (fun v => P.referenceLog i v - P.referenceLog j v) u ∧
        (P.referenceLog i u - P.referenceLog j u) / 2 ≤ P.rate i u - P.rate j u) :
    ∃ B q, 0 ≤ B ∧ ∀ᶠ u in atTop, ∀ i j, i < j →
      JetsAt N B q (fun v => P.referenceLog i v - P.referenceLog j v) u ∧
      (P.referenceLog i u - P.referenceLog j u) / 2 ≤ P.rate i u - P.rate j u := by
  classical
  let gap (i j : Fin m) (u : ℝ) := P.referenceLog i u - P.referenceLog j u
  have smooth (i j : Fin m) : Smooth (gap i j) := by
    intro r
    exact (((P.referenceLog_smooth i).of_le (by exact_mod_cast le_top)).sub
      ((P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)))
  have splitGap (i l j : Fin m) : gap i j = fun u => gap i l u + gap l j u := by
    funext u
    dsimp [gap]
    ring
  have bound : ∀ s : ℕ, ∀ i j : Fin m, i < j → j.val - i.val = s →
      ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop, JetsAt N K p (gap i j) u ∧
        gap i j u / 2 ≤ P.rate i u - P.rate j u := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i j ij dist
      by_cases immediate : j.val = i.val + 1
      · exact adjacent i j immediate
      · have hb := j.isLt
        let l : Fin m := ⟨i.val + 1, by omega⟩
        have il : i < l := Fin.lt_def.mpr (by simp [l])
        have lj : l < j := Fin.lt_def.mpr (by dsimp [l]; omega)
        have smaller : j.val - l.val < s := by dsimp [l]; omega
        obtain ⟨K, p, Knonneg, near⟩ := adjacent i l rfl
        obtain ⟨L, q, Lnonneg, far⟩ := ih _ smaller l j lj rfl
        refine ⟨K + L, max p q, add_nonneg Knonneg Lnonneg, ?_⟩
        filter_upwards [near, far, (G.gap_diverges i l il).eventually_ge_atTop 1,
          (G.gap_diverges l j lj).eventually_ge_atTop 1] with u hu hv h₁ h₂
        change JetsAt N K p (gap i l) u ∧ gap i l u / 2 ≤ P.rate i u - P.rate l u at hu
        rw [splitGap i l j]
        exact ⟨hu.1.add hv.1 h₁ h₂ (smooth i l) (smooth l j), by
          change (gap i l u + gap l j u) / 2 ≤ P.rate i u - P.rate j u
          linarith [hu.2, hv.2]⟩
  have finite : ∀ a : Fin m × Fin m, ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop, a.1 < a.2 →
      JetsAt N K p (gap a.1 a.2) u ∧ gap a.1 a.2 u / 2 ≤ P.rate a.1 u - P.rate a.2 u := by
    intro a
    by_cases h : a.1 < a.2
    · obtain ⟨K, p, hK, hb⟩ := bound _ a.1 a.2 h rfl
      exact ⟨K, p, hK, hb.mono fun _ hu _ => hu⟩
    · exact ⟨0, 0, le_rfl, Eventually.of_forall fun _ h' => (h h').elim⟩
  choose K p hK hb using finite
  refine ⟨∑ a, K a, ∑ a, p a, Finset.sum_nonneg fun a _ => hK a, ?_⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i < j
  · filter_upwards [hb (i, j), (G.gap_diverges i j h).eventually_ge_atTop 1] with u hu hlarge h'
    have hC := Finset.single_le_sum (fun a _ => hK a) (Finset.mem_univ (i, j))
    have hP := Finset.single_le_sum (fun a _ => Nat.zero_le (p a)) (Finset.mem_univ (i, j))
    exact ⟨(hu h').1.mono hC hP hlarge, (hu h').2⟩
  · exact Eventually.of_forall fun _ h' => (h h').elim

/-- The real adjacent gap at a dependent-to-free step with a dependent
node still between the free successor and the leading child. The saturated
case of the path construction has an uninterrupted free run instead.
Source: `02-flags.tex:366–385,470–501`. -/
def InterleavedRealAdjacent {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (N : ℕ) : Prop :=
  ∀ {d e j : Fin m}, e.val = d.val + 1 → e ∈ range F.freeNode → LeadingChild F d j →
    (¬ ∀ l, e ≤ l → l ≤ j → l ∈ range F.freeNode) →
    ∃ B q, 0 ≤ B ∧ ∀ᶠ u in atTop,
      JetsAt N B q (fun v => P.referenceLog d v - P.referenceLog e v) u ∧
      (P.referenceLog d u - P.referenceLog e u) / 2 ≤ P.rate d u - P.rate e u

/-- The selected chart member has lower real growth and arbitrary-order
real jets of all gaps given the interleaved adjacent cases.
Source: `02-flags.tex:366–385,409–508`. -/
theorem interpolatedPath_real_bounds_of_interleaved
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R} (I : InterpolatedMember E t)
    (rules : FollowsFreeRules t.path) (N : ℕ) (interleaved : InterleavedRealAdjacent t.path N) :
    (∀ᶠ u in atTop, ∀ i, t.path.referenceLog i u / 2 ≤ t.path.rate i u) ∧
    ∃ B q, 0 ≤ B ∧ ∀ᶠ u in atTop, ∀ i j, i < j →
      JetsAt N B q (fun v => t.path.referenceLog i v - t.path.referenceLog j v) u ∧
      (t.path.referenceLog i u - t.path.referenceLog j u) / 2 ≤ t.path.rate i u - t.path.rate j u := by
  let P := t.path
  let G := t.geometry
  constructor
  · refine eventually_all.mpr fun i => ?_
    by_cases free : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := free
      filter_upwards [interpolatedPath_free_growth G rules l,
        (G.reference_diverges (F.freeNode l)).eventually_ge_atTop 0] with u hu hpos
      linarith
    · exact interpolatedPath_dependent_half_growth E I free
  · refine interpolatedPath_real_gaps_of_adjacent G N fun i j adjacent => ?_
    have ij : i < j := Fin.lt_def.mpr (by omega)
    have positive : ∀ᶠ u in atTop, 0 ≤ P.referenceLog i u - P.referenceLog j u :=
      (G.gap_diverges i j ij).eventually_ge_atTop 0
    by_cases hi : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := hi
      by_cases hj : j ∈ range F.freeNode
      · obtain ⟨next, rfl⟩ := hj
        obtain ⟨K, p, hK, jets⟩ := interpolatedPath_free_free_gap_jets E I rules N adjacent
        refine ⟨K, p, hK, ?_⟩
        filter_upwards [jets, positive, interpolatedPath_free_free_gap_growth G rules adjacent]
          with u hu hp rate
        exact ⟨hu, by linarith⟩
      · obtain ⟨K, p, hK, jets⟩ := interpolatedPath_free_dependent_gap_jets E I rules N adjacent hj
        exact ⟨K, p, hK, jets.and
          (interpolatedPath_free_dependent_gap_half_growth E I rules adjacent hj)⟩
    · by_cases hj : j ∈ range F.freeNode
      · obtain ⟨lead, child⟩ := exists_leadingChild hi
        have earlier : j ≤ lead := Fin.le_def.mpr (by have := Fin.lt_def.mp child.2.1; omega)
        by_cases run : ∀ l, j ≤ l → l ≤ lead → l ∈ range F.freeNode
        · obtain ⟨K, p, hK, jets⟩ :=
            interpolatedPath_dependent_free_gap_jets E I rules N child ij earlier run
          exact ⟨K, p, hK, jets.and
            (interpolatedPath_dependent_free_gap_half_growth E t I rules child earlier run)⟩
        · exact interleaved adjacent hj child run
      · obtain ⟨K, p, hK, later⟩ := interpolatedPath_log_jets E I rules N
        obtain ⟨L, q, hL, jets⟩ := interpolatedPath_dependent_gap_jets E I rules hi hj ij
          (fun l _ => ⟨K, p, hK, later.mono fun _ hu => hu l⟩)
        exact ⟨L, q, hL, jets.and (interpolatedPath_dependent_gap_half_growth E t I rules hi hj ij)⟩

#print axioms dependentFreeRuns_of_saturated
#print axioms interpolatedPath_real_bounds_of_interleaved

end Hilbert16.FramePolynomial.ChartRoomAssembly
