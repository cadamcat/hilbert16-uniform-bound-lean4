import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialDependentLogFloors
import Hilbert16.ChartRoomContinuation.InitialFamilyDependentFreeLogFloor
import Hilbert16.ChartRoomContinuation.InitialFamilyOldGapFloor
import Hilbert16.ChartRoomContinuation.InitialFreeDependentLogFloor
/-! # Common forward logarithm and gap floors for chart paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint

/-- On the prescribed forward range, adjacent gaps and the smallest real
logarithm give a common lower bound for all logarithms and gaps. The bound
uses the original family's angular and cap controls and the selected paths'
bounded backgrounds. Source: `02-flags.tex:366–387,409–424,470–492` and
`04-calculus.tex:46–57,795–817`. -/
theorem initialFamily_mixed_log_floors_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    {θ M : ℝ} (θPositive : 0 < θ) (angles : ∀ i j, θ ≤ (A.test i).geometry.epsilon j)
    (backgroundCap : 0 ≤ M) (target : ℝ) :
    ∃ U : ℝ, ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → P.start < u →
      (A.test i).workingAnchor - R.backstep < u → P.freeLog = (A.test i).path.freeLog →
      FollowsFreeRules P → (∀ j, |P.referenceBackground u j| ≤ M) →
      (∀ j, target ≤ P.referenceLog j u) ∧
        ∀ j l, j < l → target ≤ P.referenceLog j u - P.referenceLog l u := by
  let admissible (i : ι) (P : FreePath F) (u : ℝ) :=
    P.start < u ∧ (A.test i).workingAnchor - R.backstep < u ∧
      P.freeLog = (A.test i).path.freeLog ∧ FollowsFreeRules P ∧
      ∀ j, |P.referenceBackground u j| ≤ M
  have step (d : Fin m) (h : d.val + 1 < m) (L : ℝ) :
      let e : Fin m := ⟨d.val + 1, h⟩
      ∃ (floor U : ℝ), ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → admissible i P u →
        (∀ l, d < l → floor ≤ P.referenceLog l u) →
        (∀ l s, d < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        L ≤ P.referenceLog d u - P.referenceLog e u := by
    let e : Fin m := ⟨d.val + 1, h⟩
    have order : d < e := by rw [Fin.lt_def]; dsimp [e]; omega
    by_cases left : d ∈ Set.range F.freeNode
    · by_cases right : e ∈ Set.range F.freeNode
      · obtain ⟨U, oldGap⟩ := initialFamily_original_gap_floor A θPositive angles L
        refine ⟨0, U, fun i P u late admitted _ _ => ?_⟩
        rcases admitted with ⟨past, oldCut, freeLog, _, _⟩
        let T := A.test i
        have agree (j : Fin m) (free : j ∈ Set.range F.freeNode) :
            P.referenceLog j u = T.path.referenceLog j u := by
          obtain ⟨l, rfl⟩ := free
          rw [P.free_agreement l u past, T.path.free_agreement l u (T.path_backstep.trans_lt oldCut), freeLog]
        change L ≤ P.referenceLog d u - P.referenceLog e u
        rw [agree d left, agree e right]
        exact oldGap i u late oldCut d e order
      · obtain ⟨l, index⟩ := left
        obtain ⟨floor, bound⟩ := initialFreeDependent_log_floor_exists F M L backgroundCap
        refine ⟨floor, 0, fun i P u _ admitted logs gaps => ?_⟩
        rcases admitted with ⟨past, _, _, rules, backgrounds⟩
        have adjacent : e.val = (F.freeNode l).val + 1 := by rw [index]
        have value := bound P rules u past l e adjacent right
          (fun s later => logs s (index ▸ later))
          (fun s t later ordered => gaps s t (index ▸ later) ordered) (fun s _ => backgrounds s)
        rw [index] at value
        exact value
    · by_cases right : e ∈ Set.range F.freeNode
      · obtain ⟨floor, U, bound⟩ := initialFamily_dependentFree_log_floor_exists A saturated M L
        refine ⟨floor, U, fun i P u late admitted logs gaps => ?_⟩
        rcases admitted with ⟨past, oldCut, freeLog, _, backgrounds⟩
        exact bound i P u late past oldCut freeLog d h left right logs gaps (backgrounds d)
      · obtain ⟨floor, bound⟩ := initialDependent_pair_log_floor_exists V order left right M L
        refine ⟨floor, 0, fun i P u _ admitted logs gaps => ?_⟩
        rcases admitted with ⟨past, _, _, _, backgrounds⟩
        exact bound P u past logs gaps (backgrounds d) (backgrounds e)
  let tail (n : ℕ) (P : FreePath F) (u L : ℝ) :=
    (∀ j : Fin m, n ≤ j.val → L ≤ P.referenceLog j u) ∧
      ∀ j l : Fin m, n ≤ j.val → j < l → L ≤ P.referenceLog j u - P.referenceLog l u
  have uniform (r : ℕ) : ∀ L : ℝ, 0 ≤ L →
      ∃ U : ℝ, ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → admissible i P u → tail (m - r) P u L := by
    induction r with
    | zero =>
      intro L _
      refine ⟨0, fun _ _ _ _ _ => ⟨?_, ?_⟩⟩
      · intro j later
        have size := j.isLt
        omega
      · intro j _ later _
        have size := j.isLt
        omega
    | succ r ih =>
      intro L nonnegative
      by_cases endReached : m ≤ r
      · have same : m - (r + 1) = m - r := by omega
        simpa only [Nat.succ_eq_add_one, same] using ih L nonnegative
      have beforeLast : r < m := Nat.lt_of_not_ge endReached
      let d : Fin m := ⟨m - (r + 1), by omega⟩
      by_cases next : d.val + 1 < m
      · let e : Fin m := ⟨d.val + 1, next⟩
        have nextEq : e.val = m - r := by dsimp [e, d]; omega
        have laterTail (s : Fin m) (later : d < s) : m - r ≤ s.val := by
          rw [Fin.lt_def] at later
          dsimp [d] at later
          omega
        obtain ⟨floor, gapU, bound⟩ := step d next L
        obtain ⟨tailU, tailBound⟩ := ih (max floor L) (nonnegative.trans (le_max_right _ _))
        refine ⟨max gapU tailU, ?_⟩
        intro i P u late admitted
        have later := tailBound i P u ((le_max_right _ _).trans late) admitted
        have gap := bound i P u ((le_max_left _ _).trans late) admitted
          (fun s hs => (le_max_left _ _).trans (later.1 s (laterTail s hs)))
          (fun s t hs order => (le_max_left _ _).trans (later.2 s t (laterTail s hs) order))
        refine ⟨?_, ?_⟩
        · intro j start
          have compare : d ≤ j := start
          rcases compare.eq_or_lt with same | strict
          · have log := (le_max_right floor L).trans (later.1 e nextEq.ge)
            change L ≤ P.referenceLog d u - P.referenceLog e u at gap
            rw [← same]
            linarith only [log, gap, nonnegative]
          · exact (le_max_right _ _).trans (later.1 j (laterTail j strict))
        · intro j l start order
          have compare : d ≤ j := start
          rcases compare.eq_or_lt with same | strict
          · subst j
            have compare : e ≤ l := Fin.le_def.mpr (Nat.succ_le_of_lt order)
            rcases compare.eq_or_lt with last | beyond
            · simpa only [← last] using gap
            · have laterGap := (le_max_right floor L).trans (later.2 e l nextEq.ge beyond)
              change L ≤ P.referenceLog d u - P.referenceLog e u at gap
              linarith only [gap, laterGap, nonnegative]
          · exact (le_max_right _ _).trans (later.2 j l (laterTail j strict) order)
      · obtain ⟨U, exponential⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually_ge_atTop L)
        refine ⟨U, ?_⟩
        intro i P u late admitted
        have last : ∀ j : Fin m, m - (r + 1) ≤ j.val → j = P.smallestNode := by
          intro j start
          apply Fin.ext
          have size := j.isLt
          have smallest := P.smallest_last
          change ¬ m - (r + 1) + 1 < m at next
          omega
        refine ⟨?_, ?_⟩
        · intro j start
          rw [last j start, P.smallest_log u admitted.1]
          exact exponential u late
        · intro j l start order
          have atTail : m - (r + 1) ≤ l.val := start.trans order.le
          rw [last j start, last l atTail] at order
          exact (lt_irrefl _ order).elim
  obtain ⟨U, bound⟩ := uniform m (max 0 target) (le_max_left _ _)
  refine ⟨U, ?_⟩
  intro i P u late past oldCut freeLog rules background
  have floors := bound i P u late ⟨past, oldCut, freeLog, rules, background⟩
  rw [Nat.sub_self] at floors
  exact ⟨fun j => (le_max_right _ _).trans (floors.1 j (Nat.zero_le _)),
    fun j l order => (le_max_right _ _).trans (floors.2 j l (Nat.zero_le _) order)⟩

#print axioms initialFamily_mixed_log_floors_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
