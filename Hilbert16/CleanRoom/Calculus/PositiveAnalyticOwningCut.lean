import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedRemainder
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFiberTerms
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLastBand
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberCutData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowingThreshold
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.FormalArray
/-! # The members' owning data at the canonical cut

The members' owning data (`PositiveAnalytic.OwningMemberInputs`) read their weighted children at a rate fixed by the gap of
the positive children of the cut they are stated at. Stated at the members' own cuts, that rate would be chosen with the
family. So they are stated at the canonical cut one below the members' budget (`PositiveAnalytic.owningCutBudget`),
which the members' cuts contain, and whose terms are the members' terms below that budget plus one: the remainder over
the canonical cut is the remainder over the member's cut plus weighted children of exponents at least one above the
budget (`PositiveAnalytic.transitionRemainderJet_sdiff`), which lose at most a rate one. The rate of the weighted
children (`PositiveAnalytic.owningCutRate`) is then fixed by the trees, the operation, the budget and the longest word
(`PositiveAnalytic.owningMemberInputs_of_bounds`); below the last band it is paid by the growth of the members and at the
last band by the terminal children (`PositiveAnalytic.owningMemberInputs_at_band`).
Source: `03-separation.tex:46–54,132–147`; `04-calculus.tex:245–313,494–499`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The remainder over a set of children is the remainder over a larger set plus the weighted children of the
difference. -/
theorem transitionRemainderJet_sdiff {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation K T) (t : TransitionRequest m) {S S' : Finset ℝ} (hS : S ⊆ S')
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionRemainderJet E t S w z = transitionRemainderJet E t S' w z +
      ∑ c ∈ S' \ S, ((wordSplits w).map fun qp => transitionWeightJet E t.sign t.band c qp.1 z *
        (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum := by
  unfold transitionRemainderJet
  rw [← Finset.sum_sdiff hS]
  ring

variable {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

theorem owningLossRate_le_one (H : RegularOperation A B) (y₀ : ComplexSpace s) (ρ M : ℝ) (r : ℕ)
    (cg gap : ℝ) : owningLossRate H y₀ ρ M r cg gap ≤ 1 := by
  unfold owningLossRate
  split_ifs
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · exact le_rfl

/-- The budget of the canonical cut at which the members' owning data are stated: one below the members' budget. -/
def owningCutBudget (A : PacketTuple C s) (sign : Bool) (j : Fin m) (M : ℝ) : ℝ :=
  memberBudget A ⟨sign, j, 0, M⟩ - 1

theorem owningCutBudget_ge (A : PacketTuple C s) (sign : Bool) (j : Fin m) (M : ℝ) :
    max 0 M + 1 ≤ owningCutBudget A sign j M := by
  have h1 : 0 ≤ (maxWordLength A sign j.castSucc 0 : ℝ) * parentGrowthMargin A ⟨sign, j, 0, M⟩ :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_parentGrowthMargin _))
  show max 0 M + 1 ≤ max 0 M + (maxWordLength A sign j.castSucc 0 : ℝ) * parentGrowthMargin A ⟨sign, j, 0, M⟩ + 2 - 1
  linarith

/-- **The rate of the members' children at an owning transition**: the least of half the gap of the members' positive
canonical children at the members' budget and the owning loss rate at the gap of the canonical cut one below, at the
increment rate of the zero prefix. -/
def owningCutRate (H : RegularOperation A B) (sign : Bool) (j : Fin m) (M : ℝ) (N : ℕ) : ℝ :=
  min (childrenGap (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, 0, M⟩)) / 2)
    (owningLossRate H (ordinaryLimitTuple B (fun j => (b j : ℂ))) (admissionBall H) M N
      (childrenGap (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 (owningCutBudget A sign j M)))
      (memberZeroGap A sign j 0 M))

theorem owningCutRate_pos (H : RegularOperation A B) (sign : Bool) (j : Fin m) (M : ℝ) (N : ℕ) :
    0 < owningCutRate H sign j M N :=
  lt_min (half_pos (childrenGap_spec _).1) (owningLossRate_pos _ _ _ _ _ _ _)

theorem owningCutRate_le_gap (H : RegularOperation A B) (sign : Bool) (j : Fin m) (M : ℝ) (N : ℕ) :
    owningCutRate H sign j M N ≤
      childrenGap (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, 0, M⟩)) / 2 :=
  min_le_left _ _

theorem owningCutRate_le_loss (H : RegularOperation A B) (sign : Bool) (j : Fin m) (M : ℝ) (N : ℕ) :
    owningCutRate H sign j M N ≤
      owningLossRate H (ordinaryLimitTuple B (fun j => (b j : ℂ))) (admissionBall H) M N
        (childrenGap (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 (owningCutBudget A sign j M)))
        (memberZeroGap A sign j 0 M) :=
  min_le_right _ _

theorem owningCutRate_le_one (H : RegularOperation A B) (sign : Bool) (j : Fin m) (M : ℝ) (N : ℕ) :
    owningCutRate H sign j M N ≤ 1 :=
  (owningCutRate_le_loss H sign j M N).trans (owningLossRate_le_one _ _ _ _ _ _ _)

variable {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

variable {R' : PacketRequest m n k b} (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)

/-- **The members' owning data from their bounds at any cuts.** On the weakening of a family on which every member has
differentiated bounds at the zero-prefix transition `⟨sign, j, 0, memberBudget⟩` of a band, at any cut, with every word
up to the weakened request's longest: the members' owning data at the budget `M` hold at the canonical cut at
`owningCutBudget`, given the members' cleaned transitions at their cuts, the domain of an absent zero child and the
members' weighted children of their cuts losing at most the rate `owningCutRate` of their exponents. -/
theorem owningMemberInputs_of_bounds (H : RegularOperation A B) {sign : Bool} {j : Fin m} {M : ℝ}
    (ht : (⟨sign, j, 0, memberBudget A ⟨sign, j, 0, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zero : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, 0, M⟩⟩
        ((Bd i).transition _ ht).truncation.terms Kc Hc)
    (weighted : ∀ i, ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms,
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - owningCutRate H sign j M (R'.derivatives.sup List.length)) *
                (((fam.test q).geometry.determination sign j).scale j z).re)) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M := by
  classical
  set N := R'.derivatives.sup List.length
  set MB := memberBudget A ⟨sign, j, 0, M⟩
  set Mo := owningCutBudget A sign j M
  set ρ := owningCutRate H sign j M N
  have hMoMB : Mo + 1 = MB := by
    show memberBudget A ⟨sign, j, 0, M⟩ - 1 + 1 = memberBudget A ⟨sign, j, 0, M⟩
    ring
  have hMo : max 0 M + 1 ≤ Mo := owningCutBudget_ge A sign j M
  have hMo0 : 0 ≤ Mo := by
    have := le_max_left 0 M
    linarith
  have hMB0 : 0 ≤ MB := by linarith
  have hρ1 : ρ ≤ 1 := owningCutRate_le_one H sign j M N
  let can : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mo := fun i =>
    sourcePrefixTruncation (A.core i).tree sign j 0 Mo
  have can_sub : ∀ i, ∀ c ∈ (can i).terms, c ∈ ((Bd i).transition _ ht).truncation.terms := by
    intro i c hc
    have hc' := ((can i).exact_terms c).mp hc
    have h2 : c < max 0 Mo + 1 := hc'.2
    rw [max_eq_right hMo0] at h2
    refine uniformTransition_mem_terms ((Bd i).transition _ ht) hc'.1 ?_
    show c ≤ MB
    linarith
  have extra : ∀ i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms, c ∉ (can i).terms → Mo + 1 ≤ c := by
    intro i c hc hn
    have hch := ((((Bd i).transition _ ht).truncation.exact_terms c).mp hc).1
    by_contra hlt
    push_neg at hlt
    refine hn (((can i).exact_terms c).mpr ⟨hch, ?_⟩)
    show c < max 0 Mo + 1
    rw [max_eq_right hMo0]
    exact hlt
  have hXpos : ∀ (H₀ : RateThreshold m) q, ∀ z ∈ (fam.test q).admittedRegion H₀ sign j .fringe,
      0 ≤ (((fam.test q).geometry.determination sign j).scale j z).re := fun H₀ q z hz =>
    (scale_re_pos_of_room (fam.test q).geometry (le_refl j)
      ((fam.test q).admittedRegion_subset_domain H₀ sign j .fringe hz)).le
  -- the weighted children of the members' cuts, for all members
  obtain ⟨Mw, Hw, hMw, hHw, hW⟩ := exists_finite_common_bound (Finset.univ : Finset (Fin s))
    fam.threshold.comparisons
    (fun i c Hw => ∀ q, ∀ c' ∈ ((Bd i).transition _ ht).truncation.terms,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
      ∀ w ∈ O.derivatives,
        ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c' qp.1 z *
          ((E i q).raw sign (PacketLabel.child j 0 c')).jet qp.2 z).sum‖ ≤
            c * Real.exp (-(c' - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re))
    (fun i c c' Hw hcc' hP q c'' hc'' z hz hr w hw =>
      (hP q c'' hc'' z hz hr w hw).trans (mul_le_mul_of_nonneg_right hcc' (Real.exp_pos _).le))
    (fun i c Hw Hw' sub hP q c'' hc'' z hz hr w hw => hP q c'' hc'' z hz (fun e he => hr e (sub e he)) w hw)
    (fun i _ => weighted i)
  -- the cleaned transitions and the increment at the gap of the canonical cut at the members' budget
  choose Kc Hc hKc hHc hcl using cleaned
  obtain ⟨-, hcgle⟩ := childrenGap_spec (fun i => sourcePrefixTruncation (A.core i).tree sign j 0 MB)
  obtain ⟨Hi, Cinc, hCinc, hHi, hinc⟩ := zero_prefix_increment_words_gap fam E Bd sign j (one_le_memberBudget _)
    ht words zero (fun i => ⟨Kc i, Hc i, hKc i, hHc i, hcl i⟩)
    (fun i v hv => hcgle i v (Finset.mem_filter.mpr
      ⟨uniformTransition_terms_subset_source ((Bd i).transition _ ht) (Finset.mem_filter.mp hv).1,
        (Finset.mem_filter.mp hv).2⟩))
    ⟨Mw, Hw, hMw, hHw, fun q i c hc z hz hr w hw =>
      (hW i (Finset.mem_univ i) q c (Finset.mem_filter.mp hc).1 z hz hr w (words w hw)).trans
        (exp_rate_mono hMw (owningCutRate_le_gap H sign j M N) (hXpos _ q z hz))⟩
  -- one threshold
  let Hth : RateThreshold m :=
    ⟨((List.finRange s).flatMap fun i => (Bd i).threshold.comparisons ++ (Hc i).comparisons) ++
      (Hi.comparisons ++ Hw.comparisons)⟩
  have rBd : ∀ i (P : FreePath F) u, Hth.Ready P u → (Bd i).threshold.Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ he⟩))
  have rHc : ∀ i (P : FreePath F) u, Hth.Ready P u → (Hc i).Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_right _ he⟩))
  have rHi : ∀ (P : FreePath F) u, Hth.Ready P u → Hi.Ready P u := fun P u hr e he =>
    hr e (List.mem_append_right _ (List.mem_append_left _ he))
  have rHw : ∀ (P : FreePath F) u, Hth.Ready P u → Hw.Ready P u := fun P u hr e he =>
    hr e (List.mem_append_right _ (List.mem_append_right _ he))
  have reg : ∀ H₀ : RateThreshold m, (∀ (P : FreePath F) u, Hth.Ready P u → H₀.Ready P u) → ∀ q,
      ((fam.weaken h htay).test q).admittedRegion Hth sign j .fringe ⊆
        (fam.test q).admittedRegion H₀ sign j .fringe :=
    fun H₀ hr q => admittedRegion_weaken h (T := fam.test q) (fun u hu => hr _ u hu) sign j .fringe
  have paid : ∀ q i, ∀ z ∈ ((fam.weaken h htay).test q).admittedRegion Hth sign j .fringe,
      z ∈ (E i q).domain sign ⟨j.castSucc, 0⟩ ∧
        ∀ a ∈ ((Bd i).transition _ ht).truncation.terms, z ∈ (E i q).domain sign (PacketLabel.child j 0 a) :=
    fun q i z hz => transition_paid_domains (⟨sign, j, 0, MB⟩ : TransitionRequest m) _
      (((Bd i).transition _ ht).evaluation q) (reg _ (rBd i) q hz)
  have zeroDom : ∀ q i, ∀ z ∈ ((fam.weaken h htay).test q).admittedRegion Hth sign j .fringe,
      z ∈ (E i q).domain sign (PacketLabel.child j 0 0) := by
    intro q i z hz
    by_cases h0 : (0 : ℝ) ∈ (A.core i).tree.children sign j 0
    · exact (paid q i z hz).2 0 (uniformTransition_mem_terms ((Bd i).transition _ ht) h0 hMB0)
    · exact zero i q z (reg _ (rBd i) q hz) h0
  -- the constants
  set Kρ : ℝ := ∑ i, (Kc i + ((((Bd i).transition _ ht).truncation.terms.card : ℝ) + 1) * Mw)
  have hterm0 : ∀ i, 0 ≤ Kc i + ((((Bd i).transition _ ht).truncation.terms.card : ℝ) + 1) * Mw := fun i =>
    add_nonneg (hKc i) (mul_nonneg (by positivity) hMw)
  have hKle : ∀ i, Kc i + ((((Bd i).transition _ ht).truncation.terms.card : ℝ) + 1) * Mw ≤ Kρ := fun i =>
    Finset.single_le_sum (f := fun i => Kc i + ((((Bd i).transition _ ht).truncation.terms.card : ℝ) + 1) * Mw)
      (fun i _ => hterm0 i) (Finset.mem_univ i)
  have hKρ0 : 0 ≤ Kρ := Finset.sum_nonneg fun i _ => hterm0 i
  refine ⟨Hth, Mo, can, Cinc, memberZeroGap A sign j 0 M, Kρ, ?_, hMo, memberZeroGap_pos A sign j 0 M, hKρ0,
    fun q i z hz => (paid q i z hz).1, fun q i z hz => zeroDom q i z hz,
    fun q i c hc z hz => (paid q i z hz).2 c (can_sub i c hc), ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h1
      rcases List.mem_append.mp h3 with h4 | h5
      · exact (Bd i).threshold_expressions e h4
      · exact hHc i e h5
    · rcases List.mem_append.mp h2 with h6 | h7
      · exact hHi e h6
      · exact hHw e h7
  · -- the increment of the zero prefixes at the empty word
    intro q z hz
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCinc (Real.exp_pos _).le)).mpr fun i => ?_
    have hb := hinc q i z (reg _ rHi q hz) [] (Nat.zero_le _)
    rw [← child_zero_zero j] at hb
    exact hb
  · -- the remainder over the canonical cut
    intro q i z hz w hw
    have hzB := reg _ (rBd i) q hz
    have hzC := reg _ (rHc i) q hz
    have hrW : Hw.Ready (fam.test q).path z.re := rHw _ _ hz.2.2
    have hX := hXpos _ q z hzB
    set X := (((fam.test q).geometry.determination sign j).scale j z).re with hXdef
    have hSS : insert 0 ((can i).terms.filter (0 < ·)) ⊆
        insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·)) :=
      Finset.insert_subset_insert 0 (Finset.filter_subset_filter _ fun c hc => can_sub i c hc)
    have heq := transitionRemainderJet_insert_zero (E i q) (⟨sign, j, 0, MB⟩ : TransitionRequest m)
      ((Bd i).transition _ ht).truncation hMB0 w (fun hn => zero i q z hzB hn)
    have hb := hcl i q z hzC w (words w hw)
    have hEMB : Real.exp (-MB * X) ≤ Real.exp (-Mo * X) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (show Mo ≤ MB by linarith) hX])
    have hrem : ‖transitionRemainderJet (E i q) ⟨sign, j, 0, Mo⟩
        (insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·))) w z‖ ≤ Kc i * Real.exp (-Mo * X) := by
      have hsame : transitionRemainderJet (E i q) ⟨sign, j, 0, Mo⟩
          (insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·))) w z =
          transitionRemainderJet (E i q) ⟨sign, j, 0, MB⟩
            (insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·))) w z := rfl
      rw [hsame, heq]
      exact hb.trans (mul_le_mul_of_nonneg_left hEMB (hKc i))
    have hext : ∀ c ∈ insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·)) \
        insert 0 ((can i).terms.filter (0 < ·)),
        ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
          ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤ Mw * Real.exp (-Mo * X) := by
      intro c hc
      obtain ⟨hc1, hc2⟩ := Finset.mem_sdiff.mp hc
      have hc0 : c ≠ 0 := fun h0 => hc2 (by rw [h0]; exact Finset.mem_insert_self 0 _)
      have hcT : c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·) :=
        (Finset.mem_insert.mp hc1).resolve_left hc0
      have hcpos := (Finset.mem_filter.mp hcT).2
      have hcnot : c ∉ (can i).terms := fun hcan =>
        hc2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcan, hcpos⟩))
      have hge := extra i c (Finset.mem_filter.mp hcT).1 hcnot
      refine (hW i (Finset.mem_univ i) q c (Finset.mem_filter.mp hcT).1 z hzB hrW w (words w hw)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMw
      nlinarith [mul_le_mul_of_nonneg_right (show Mo ≤ c - ρ by linarith) hX]
    have hsum : ‖∑ c ∈ insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·)) \
        insert 0 ((can i).terms.filter (0 < ·)),
        ((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
          ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
        ((insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·)) \
          insert 0 ((can i).terms.filter (0 < ·))).card : ℝ) * (Mw * Real.exp (-Mo * X)) := by
      refine (norm_sum_le _ _).trans ?_
      have hs := Finset.sum_le_sum hext
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      exact hs
    have hcard : ((insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·)) \
        insert 0 ((can i).terms.filter (0 < ·))).card : ℝ) ≤
        (((Bd i).transition _ ht).truncation.terms.card : ℝ) + 1 := by
      have h1 : (insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·)) \
          insert 0 ((can i).terms.filter (0 < ·))).card ≤
          (insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·))).card :=
        Finset.card_le_card fun x hx => (Finset.mem_sdiff.mp hx).1
      have h2 := Finset.card_insert_le (0 : ℝ) (((Bd i).transition _ ht).truncation.terms.filter (0 < ·))
      have h3 := Finset.card_filter_le (((Bd i).transition _ ht).truncation.terms) (0 < ·)
      exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_right h3 1))
    have hE0 : 0 ≤ Mw * Real.exp (-Mo * X) := mul_nonneg hMw (Real.exp_pos _).le
    show ‖transitionRemainderJet ((E i q).weaken h) ⟨sign, j, 0, Mo⟩ (insert 0 ((can i).terms.filter (0 < ·))) w z‖ ≤
      Kρ * Real.exp (-Mo * X)
    rw [transitionRemainderJet_weaken, transitionRemainderJet_sdiff (E i q) _ hSS w z]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ Kc i * Real.exp (-Mo * X) +
            ((insert 0 (((Bd i).transition _ ht).truncation.terms.filter (0 < ·)) \
              insert 0 ((can i).terms.filter (0 < ·))).card : ℝ) * (Mw * Real.exp (-Mo * X)) :=
          add_le_add hrem hsum
      _ ≤ Kc i * Real.exp (-Mo * X) +
            ((((Bd i).transition _ ht).truncation.terms.card : ℝ) + 1) * (Mw * Real.exp (-Mo * X)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hE0)
      _ = (Kc i + ((((Bd i).transition _ ht).truncation.terms.card : ℝ) + 1) * Mw) * Real.exp (-Mo * X) := by ring
      _ ≤ Kρ * Real.exp (-Mo * X) := mul_le_mul_of_nonneg_right (hKle i) (Real.exp_pos _).le
  · -- the weighted positive children of the canonical cut
    refine ⟨Mw, Hw, hMw, hHw, fun q i c hc z hz hr w hw => ?_⟩
    have hzB := reg _ (rBd i) q hz
    exact (hW i (Finset.mem_univ i) q c (can_sub i c (Finset.mem_filter.mp hc).1) z hzB hr w (words w hw)).trans
      (exp_rate_mono hMw (owningCutRate_le_loss H sign j M N) (hXpos _ q z hzB))

/-- **The members' owning data below the last band, from their growth, at any cuts.** As
`owningMemberInputs_of_growth`, at the rate `owningCutRate` fixed by the trees: the canonical children at the members'
budget which are demanded contain the members' cuts. -/
theorem owningMemberInputs_of_growth_bounds (H : RegularOperation A B) {sign : Bool} {j : Fin m}
    (hj : j.val + 1 < m) {M : ℝ}
    (ht : (⟨sign, j, 0, memberBudget A ⟨sign, j, 0, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zero : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, 0, M⟩⟩
        ((Bd i).transition _ ht).truncation.terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (demand : ∀ i q, ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, 0, M⟩)).terms,
      ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
        (fam.test q).MainDemandAt L sign (PacketLabel.child j 0 c) z)
    (side : ∀ q, 4 * Kg ≤ owningCutRate H sign j M (R'.derivatives.sup List.length) *
      (fam.test q).geometry.sideWeight) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M :=
  owningMemberInputs_of_bounds fam E Bd h htay H ht words zero cleaned fun i =>
    weighted_children_of_growth fam (Bd i) (G i) hKg sign j hj 0 ((Bd i).transition _ ht).truncation.terms
      (owningCutRate_pos H sign j M _) wordsL hHd
      (fun q c hc z hz => demand i q c (uniformTransition_terms_subset_source ((Bd i).transition _ ht) hc) z hz) side

/-- **The members' owning data at the last band, at any cuts.** For positive members, where the zero child is demanded
on the owning fringe and the room of the request fits the coefficients of the canonical children at the members'
budget. -/
theorem owningMemberInputs_last_bounds (H : RegularOperation A B) {sign : Bool} {j : Fin m}
    (hj : j.val + 1 = m) {M : ℝ}
    (ht : (⟨sign, j, 0, memberBudget A ⟨sign, j, 0, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (positive : ∀ i, (A.core i).tree.array.IsPositive)
    (zeroDemand : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      (fam.test q).MainDemandAt O sign (PacketLabel.child j 0 0) z)
    (fits : ∀ i, ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, 0, M⟩)).terms,
      ∀ hc : (PacketLabel.child j 0 c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j 0 c).terminalExponent hc)).domain) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M :=
  owningMemberInputs_of_bounds fam E Bd h htay H ht words (owningZero_of_demand fam E Bd sign j zeroDemand)
    (cleaned_last fam E Bd sign j hj ht positive fun i c hc _ =>
      fits i c (uniformTransition_terms_subset_source ((Bd i).transition _ ht) hc))
    fun i => weighted_terminal_children_at (Bd i) sign j hj ht (owningCutRate_pos H sign j M _)
      (fun c hc => fits i c (uniformTransition_terms_subset_source ((Bd i).transition _ ht) hc))

/-- **The members' owning data at every band, at any cuts.** As `owningMemberInputs_of_growth_bounds` below the last
band and as `owningMemberInputs_last_bounds` at the last band. -/
theorem owningMemberInputs_at_band (H : RegularOperation A B) {sign : Bool} {j : Fin m} {M : ℝ}
    (ht : (⟨sign, j, 0, memberBudget A ⟨sign, j, 0, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroDemand : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      (fam.test q).MainDemandAt O sign (PacketLabel.child j 0 0) z)
    (cleaned : j.val + 1 < m → ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, 0, M⟩⟩
        ((Bd i).transition _ ht).truncation.terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (demand : j.val + 1 < m → ∀ i q,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, 0, M⟩)).terms,
      ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
        (fam.test q).MainDemandAt L sign (PacketLabel.child j 0 c) z)
    (side : j.val + 1 < m → ∀ q, 4 * Kg ≤ owningCutRate H sign j M (R'.derivatives.sup List.length) *
      (fam.test q).geometry.sideWeight)
    (positive : j.val + 1 = m → ∀ i, (A.core i).tree.array.IsPositive)
    (fits : j.val + 1 = m → ∀ i,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, 0, M⟩)).terms,
      ∀ hc : (PacketLabel.child j 0 c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j 0 c).terminalExponent hc)).domain) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M := by
  rcases Nat.lt_or_ge (j.val + 1) m with hj | hj
  · exact owningMemberInputs_of_growth_bounds fam E Bd h htay H hj ht words
      (owningZero_of_demand fam E Bd sign j zeroDemand) (cleaned hj) G hKg wordsL hHd (demand hj) (side hj)
  · have hj' : j.val + 1 = m := by
      have := j.isLt
      omega
    exact owningMemberInputs_last_bounds fam E Bd h htay H hj' ht words (positive hj') zeroDemand (fits hj')

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.transitionRemainderJet_sdiff
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningLossRate_le_one
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningCutBudget_ge
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningCutRate_pos
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningCutRate_le_one
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_of_bounds
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_of_growth_bounds
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_last_bounds
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_at_band
