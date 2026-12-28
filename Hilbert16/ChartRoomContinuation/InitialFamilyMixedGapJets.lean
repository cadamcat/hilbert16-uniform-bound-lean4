import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialFamilyDependentFreeGapComparison
import Hilbert16.ChartRoomContinuation.InitialGapJets
import Hilbert16.ChartRoomContinuation.InitialGapJetsFromAdjacent
import Hilbert16.ChartRoomContinuation.InitialMixedGapComparison
import Hilbert16.ChartRoomContinuation.InitialRetainedFreeRealControls
import Hilbert16.FlagPaths.RealCalc
/-! # Common finite jets of the ordered real logarithm gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Uniform real controls of the logarithms give uniform controls of their
ordered gaps on the original forward range. The four adjacent cases are
determined by the free and dependent nodes of the signature.
Source: `02-flags.tex:366–387,409–492`, `04-calculus.tex:46–57`. -/
theorem initialFamily_mixed_gap_jets_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    {B M : ℝ} (rateCap : 0 ≤ B) (backgroundCap : 0 ≤ M) (p N : ℕ) (positiveOrder : 1 ≤ N)
    (order : ∀ i, N ≤ (A.test i).geometry.jetOrder) :
    ∃ (C floor U : ℝ) (q : ℕ), 0 ≤ C ∧
      ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → P.start < u →
        (A.test i).workingAnchor - R.backstep < u → P.freeLog = (A.test i).path.freeLog →
        FollowsFreeRules P →
        (∀ j, floor ≤ P.referenceLog j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
          JetsAt N B p (P.referenceLog j) u) →
        (∀ j l, j < l → floor ≤ P.referenceLog j u - P.referenceLog l u ∧
          (P.referenceLog j u - P.referenceLog l u) / 2 ≤ P.rate j u - P.rate l u) →
        (∀ j r, r ≤ N → |iteratedDeriv r (fun v => P.referenceBackground v j) u| ≤ M) →
        ∀ j l, j < l → JetsAt N C q (fun v => P.referenceLog j v - P.referenceLog l v) u := by
  obtain ⟨depFloor, U, fraction, positive, depFree⟩ :=
    initialFamily_dependentFree_gap_comparison_exists A saturated M backgroundCap
  obtain ⟨freeFloor, freeDep⟩ := initialFreeDependent_gap_comparison_exists F M backgroundCap
  let ready (i : ι) (P : FreePath F) (u : ℝ) :=
    U ≤ u ∧ P.start < u ∧ (A.test i).workingAnchor - R.backstep < u ∧
      P.freeLog = (A.test i).path.freeLog ∧ FollowsFreeRules P ∧
      ∀ j r, r ≤ N → |iteratedDeriv r (fun v => P.referenceBackground v j) u| ≤ M
  let estimates (floor : ℝ) (P : FreePath F) (u : ℝ) :=
    (∀ j, floor ≤ P.referenceLog j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
      JetsAt N B p (P.referenceLog j) u) ∧
    ∀ j l, j < l → floor ≤ P.referenceLog j u - P.referenceLog l u ∧
      (P.referenceLog j u - P.referenceLog l u) / 2 ≤ P.rate j u - P.rate l u
  have smooth (P : FreePath F) (j : Fin m) : Smooth (P.referenceLog j) := fun r =>
    (P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)
  have rateOrder (P : FreePath F) (u floor : ℝ) (one : 1 ≤ floor)
      (est : estimates floor P u) (j l : Fin m) (comp : j ≤ l) : P.rate l u ≤ P.rate j u := by
    rcases comp.eq_or_lt with same | lt
    · simp [same]
    · have h := est.2 j l lt
      linarith only [one.trans h.1, h.2]
  have adjacent (j : Fin m) : ∃ (C floor : ℝ) (q : ℕ), 0 ≤ C ∧ 1 ≤ floor ∧
      ∀ (h : j.val + 1 < m) (i : ι) (P : FreePath F) (u : ℝ), ready i P u → estimates floor P u →
        JetsAt N C q (fun v => P.referenceLog j v - P.referenceLog (⟨j.val + 1, h⟩ : Fin m) v) u := by
    by_cases next : j.val + 1 < m
    · let e : Fin m := ⟨j.val + 1, next⟩
      have strict : j < e := Fin.lt_def.mpr (by dsimp [e]; omega)
      by_cases left : j ∈ Set.range F.freeNode
      · obtain ⟨a, aEq⟩ := left
        by_cases right : e ∈ Set.range F.freeNode
        · obtain ⟨c, cEq⟩ := right
          refine ⟨A.commonBound, 1, A.polylogBound, A.commonBound_positive.le, le_rfl, ?_⟩
          intro h i P u adm est
          obtain ⟨_, past, cut, same, _, _⟩ := adm
          have compare : F.freeNode a < F.freeNode c := by rw [aEq, cEq]; exact strict
          have free := (initialFamily_retained_free_real_controls A i P u past cut same N (order i)).2 a c compare
          rw [aEq, cEq] at free
          exact (free (est.2 j e strict).1).2
        · let L := max 2 freeFloor
          have bound : freeFloor ≤ L := le_max_right _ _
          have one : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
          refine ⟨(2 * B) / (1 / 2) * 2 ^ p, L, p, by positivity, one, ?_⟩
          intro h i P u adm est
          obtain ⟨_, past, _, _, rules, bg⟩ := adm
          have step : e.val = (F.freeNode a).val + 1 := by rw [aEq]
          have compare := freeDep P rules u past a e step right
            (fun l _ => bound.trans (est.1 l).1) (fun l s _ lt => bound.trans (est.2 l s lt).1)
            (fun l _ => by simpa only [iteratedDeriv_zero] using bg l 0 (Nat.zero_le _))
            (one.trans (est.1 e).1)
          rw [aEq] at compare
          exact initialGap_jets_of_comparable rateCap (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num) (one.trans (est.1 e).1)
            ((by norm_num : (1 : ℝ) / (1 / 2) ≤ 2).trans ((le_max_left _ _).trans (est.2 j e strict).1))
            compare (smooth P j) (smooth P e) (est.1 j).2.2 (est.1 e).2.2
      · by_cases right : e ∈ Set.range F.freeNode
        · let L := max 1 (max depFloor (1 / fraction j))
          have one : 1 ≤ L := le_max_left _ _
          have depLe : depFloor ≤ L := (le_max_left _ _).trans (le_max_right _ _)
          have fracLe : 1 / fraction j ≤ L := (le_max_right _ _).trans (le_max_right _ _)
          refine ⟨(2 * B) / fraction j * 2 ^ p, L, p,
            mul_nonneg (div_nonneg (by positivity) (positive j).1.le) (by positivity), one, ?_⟩
          intro h i P u adm est
          obtain ⟨late, past, cut, same, _, bg⟩ := adm
          have compare := depFree i P u late past cut same j next left right
            (fun l _ => depLe.trans (est.1 l).1) (fun l s _ lt => depLe.trans (est.2 l s lt).1)
            (fun l _ => (est.1 l).2.1) (fun l s _ comp => rateOrder P u L one est l s comp)
            (by simpa only [iteratedDeriv_zero] using bg j 0 (Nat.zero_le _))
            (by simpa only [iteratedDeriv_one] using bg j 1 positiveOrder)
          exact initialGap_jets_of_comparable rateCap (positive j).1 (positive j).2
            (one.trans (est.1 e).1) (fracLe.trans (est.2 j e strict).1) compare
            (smooth P j) (smooth P e) (est.1 j).2.2 (est.1 e).2.2
        · obtain ⟨C, L, q, cap, estimate⟩ :=
            initialDependent_pair_jets_exists V strict left right rateCap backgroundCap p N positiveOrder
          have one : 1 ≤ max 1 L := le_max_left _ _
          have late : L ≤ max 1 L := le_max_right _ _
          refine ⟨C, max 1 L, q, cap, one, ?_⟩
          intro h i P u adm est
          obtain ⟨_, past, _, _, _, bg⟩ := adm
          exact estimate P u past
            (fun l _ => late.trans (est.1 l).1) (fun l s _ lt => late.trans (est.2 l s lt).1)
            (fun l _ => (est.1 l).2.1) (fun l s _ comp => rateOrder P u (max 1 L) one est l s comp)
            (fun l _ => (est.1 l).2.2) bg
    · exact ⟨0, 1, 0, le_rfl, le_rfl, fun h => (next h).elim⟩
  choose C floor q cap one control using adjacent
  obtain ⟨L, uniform⟩ := eventually_atTop.mp
    (eventually_all.mpr fun j : Fin m => eventually_ge_atTop (floor j))
  let C₀ := ∑ j, C j
  let q₀ := ∑ j, q j
  have cap₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ => cap j
  refine ⟨C₀, max 1 L, U, q₀, cap₀, ?_⟩
  intro i P u late past cut same rules logs gaps bg
  have adm : ready i P u := ⟨late, past, cut, same, rules, bg⟩
  have gapOne (j l : Fin m) (lt : j < l) : 1 ≤ P.referenceLog j u - P.referenceLog l u :=
    (le_max_left _ _).trans (gaps j l lt).1
  apply initialGap_jets_from_adjacent P u cap₀ q₀ N gapOne
  intro j h
  have bound : floor j ≤ max 1 L := uniform (max 1 L) (le_max_right _ _) j
  have est : estimates (floor j) P u :=
    ⟨fun l => ⟨bound.trans (logs l).1, (logs l).2⟩,
      fun l s lt => ⟨bound.trans (gaps l s lt).1, (gaps l s lt).2⟩⟩
  exact (control j h i P u adm est).mono
    (Finset.single_le_sum (fun l _ => cap l) (Finset.mem_univ j))
    (Finset.single_le_sum (fun l _ => Nat.zero_le (q l)) (Finset.mem_univ j))
    (gapOne j ⟨j.val + 1, h⟩ (Fin.lt_def.mpr (Nat.lt_succ_self j.val)))

#print axioms initialFamily_mixed_gap_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
