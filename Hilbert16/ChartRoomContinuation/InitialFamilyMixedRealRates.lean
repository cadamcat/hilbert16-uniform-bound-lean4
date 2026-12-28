import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialDependentJets
import Hilbert16.ChartRoomContinuation.InitialDependentRateFloors
import Hilbert16.ChartRoomContinuation.InitialFamilyDependentFreeGrowth
import Hilbert16.ChartRoomContinuation.InitialFamilyMixedLogFloors
import Hilbert16.ChartRoomContinuation.InitialFreeDependentGrowth
import Hilbert16.ChartRoomContinuation.InitialFreeRateFloor
import Hilbert16.ChartRoomContinuation.InitialRetainedFreeRealControls
import Hilbert16.FlagPaths.RealCalc
/-! # Common real rates and logarithm jets on the forward range -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Above one common real threshold, unchanged free inputs and bounded chart
backgrounds give ordered positive rates and common finite-order jets of the
real logarithms. The constants are chosen before the replacement paths.
Source: `02-flags.tex:338–387,409–492`, `04-calculus.tex:46–57,795–817`. -/
theorem initialFamily_mixed_real_rates_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    {θ M : ℝ} (θPositive : 0 < θ) (angles : ∀ i j, θ ≤ (A.test i).geometry.epsilon j)
    (backgroundCap : 0 ≤ M) (N : ℕ) (positiveOrder : 1 ≤ N)
    (order : ∀ i, N ≤ (A.test i).geometry.jetOrder) (target : ℝ) :
    ∃ (B U : ℝ) (p : ℕ), 0 < B ∧ ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u →
      P.start < u → (A.test i).workingAnchor - R.backstep < u →
      P.freeLog = (A.test i).path.freeLog → FollowsFreeRules P →
      (∀ j a, a ≤ N → |iteratedDeriv a (fun v => P.referenceBackground v j) u| ≤ M) →
      (∀ j, target ≤ P.referenceLog j u ∧ P.referenceLog j u / 2 ≤ P.rate j u ∧
        JetsAt N B p (P.referenceLog j) u) ∧
      ∀ j l, j < l → target ≤ P.referenceLog j u - P.referenceLog l u ∧
        (P.referenceLog j u - P.referenceLog l u) / 2 ≤ P.rate j u - P.rate l u := by
  obtain ⟨capFloor, capStart, capGrowth⟩ :=
    initialFamily_dependentFree_growth_exists A saturated M backgroundCap
  let admitted (i : ι) (P : FreePath F) (u : ℝ) :=
    capStart ≤ u ∧ P.start < u ∧ (A.test i).workingAnchor - R.backstep < u ∧
      P.freeLog = (A.test i).path.freeLog ∧ FollowsFreeRules P ∧
      ∀ j a, a ≤ N → |iteratedDeriv a (fun v => P.referenceBackground v j) u| ≤ M
  let floors (L : ℝ) (P : FreePath F) (u : ℝ) :=
    (∀ j, L ≤ P.referenceLog j u) ∧ ∀ j l, j < l → L ≤ P.referenceLog j u - P.referenceLog l u
  let node (B : ℝ) (p : ℕ) (P : FreePath F) (u : ℝ) (j : Fin m) :=
    P.referenceLog j u / 2 ≤ P.rate j u ∧ JetsAt N B p (P.referenceLog j) u
  let gap (P : FreePath F) (u : ℝ) (j l : Fin m) :=
    (P.referenceLog j u - P.referenceLog l u) / 2 ≤ P.rate j u - P.rate l u
  let tail (start : ℕ) (B : ℝ) (p : ℕ) (P : FreePath F) (u : ℝ) :=
    (∀ j : Fin m, start ≤ j.val → node B p P u j) ∧
      ∀ j l : Fin m, start ≤ j.val → j < l → gap P u j l
  have lower (P : FreePath F) (u : ℝ) (d : Fin m) (B : ℝ) (p : ℕ)
      (L : ℝ) (one : 1 ≤ L) (floor : floors L P u) (later : tail (d.val + 1) B p P u) :
      (∀ j, d < j → P.referenceLog j u / 2 ≤ P.rate j u) ∧
      ∀ j l, d < j → j ≤ l → P.rate l u ≤ P.rate j u := by
    refine ⟨fun j after => (later.1 j (Nat.succ_le_of_lt after)).1, ?_⟩
    intro j l after compare
    rcases compare.eq_or_lt with same | lt
    · simp [same]
    · have h := later.2 j l (Nat.succ_le_of_lt after) lt
      have positive := one.trans (floor.2 j l lt)
      change (P.referenceLog j u - P.referenceLog l u) / 2 ≤ P.rate j u - P.rate l u at h
      linarith only [h, positive]
  have addNode (d : Fin m) (B : ℝ) (p : ℕ) (nonnegative : 0 ≤ B) :
      ∃ (C L : ℝ) (q : ℕ), 0 ≤ C ∧ 1 ≤ L ∧
        ∀ (i : ι) (P : FreePath F) (u : ℝ), admitted i P u → floors L P u →
          tail (d.val + 1) B p P u → node C q P u d := by
    by_cases free : d ∈ Set.range F.freeNode
    · obtain ⟨j, rfl⟩ := free
      refine ⟨A.commonBound, 1, A.polylogBound, A.commonBound_positive.le, le_rfl, ?_⟩
      intro i P u adm floor _
      rcases adm with ⟨_, past, cut, same, rules, _⟩
      have rate := initialPath_free_rate_ge_log P rules past (fun l => floor.1 (F.freeNode l)) j
      have jets := (initialFamily_retained_free_real_controls A i P u past cut same N (order i)).1 j
      change P.referenceLog (F.freeNode j) u / 2 ≤ P.rate (F.freeNode j) u ∧
        JetsAt N A.commonBound A.polylogBound (P.referenceLog (F.freeNode j)) u
      exact ⟨by linarith only [rate, floor.1 (F.freeNode j)], jets.2.2.2.1⟩
    · obtain ⟨jetC, jetL, jetP, jetPositive, jets⟩ :=
        initialDependent_jets_exists free nonnegative backgroundCap p N positiveOrder
      obtain ⟨rateL, rate⟩ := initialDependent_rate_floor_exists free backgroundCap
      let L := max 1 (max jetL rateL)
      have one : 1 ≤ L := le_max_left _ _
      have jetLe : jetL ≤ L := (le_max_left _ _).trans (le_max_right _ _)
      have rateLe : rateL ≤ L := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨jetC, L, jetP, jetPositive, one, ?_⟩
      intro i P u adm floor later
      rcases adm with ⟨_, past, _, _, _, background⟩
      obtain ⟨low, ordered⟩ := lower P u d B p L one floor later
      have bgValue (j : Fin m) : |P.referenceBackground u j| ≤ M := by
        simpa only [iteratedDeriv_zero] using background j 0 (Nat.zero_le _)
      have bgSlope (j : Fin m) : |deriv (fun v => P.referenceBackground v j) u| ≤ M := by
        simpa only [iteratedDeriv_one] using background j 1 positiveOrder
      exact ⟨rate P u past (fun j _ => rateLe.trans (floor.1 j))
          (fun j l _ lt => rateLe.trans (floor.2 j l lt)) low ordered (bgValue d) (bgSlope d),
        jets P u past (fun j _ => jetLe.trans (floor.1 j))
          (fun j l _ lt => jetLe.trans (floor.2 j l lt)) low ordered
          (fun j after => (later.1 j (Nat.succ_le_of_lt after)).2) (background d)⟩
  have addGap (d : Fin m) (h : d.val + 1 < m) (B : ℝ) (p : ℕ) :
      let e : Fin m := ⟨d.val + 1, h⟩
      ∃ L : ℝ, 1 ≤ L ∧ ∀ (i : ι) (P : FreePath F) (u : ℝ), admitted i P u → floors L P u →
        tail (d.val + 1) B p P u → gap P u d e := by
    let e : Fin m := ⟨d.val + 1, h⟩
    have adjacent : d < e := Fin.lt_def.mpr (by dsimp [e]; omega)
    have bgValue (P : FreePath F) (u : ℝ)
        (bg : ∀ j a, a ≤ N → |iteratedDeriv a (fun v => P.referenceBackground v j) u| ≤ M)
        (j : Fin m) : |P.referenceBackground u j| ≤ M := by
      simpa only [iteratedDeriv_zero] using bg j 0 (Nat.zero_le _)
    have bgSlope (P : FreePath F) (u : ℝ)
        (bg : ∀ j a, a ≤ N → |iteratedDeriv a (fun v => P.referenceBackground v j) u| ≤ M)
        (j : Fin m) : |deriv (fun v => P.referenceBackground v j) u| ≤ M := by
      simpa only [iteratedDeriv_one] using bg j 1 positiveOrder
    by_cases left : d ∈ Set.range F.freeNode
    · obtain ⟨a, aEq⟩ := left
      by_cases right : e ∈ Set.range F.freeNode
      · obtain ⟨c, cEq⟩ := right
        refine ⟨1, le_rfl, ?_⟩
        intro i P u adm floor _
        have next : (F.freeNode c).val = (F.freeNode a).val + 1 := by rw [aEq, cEq]
        have growth := initialPath_adjacent_free_gap_growth P adm.2.2.2.2.1 adm.2.1
          (fun j => floor.1 (F.freeNode j)) a c next
        rw [aEq, cEq] at growth
        have log := floor.2 d e adjacent
        dsimp only [gap]
        linarith only [growth, log]
      · obtain ⟨growthL, growth⟩ := initialFreeDependent_growth_exists F M B backgroundCap p
        refine ⟨max 1 growthL, le_max_left _ _, ?_⟩
        intro i P u adm floor later
        rcases adm with ⟨_, past, _, _, rules, bg⟩
        have next : e.val = (F.freeNode a).val + 1 := by rw [aEq]
        have upper := (later.1 e le_rfl).2 1 (Nat.le_refl _) positiveOrder
        rw [iteratedDeriv_one] at upper
        have value := growth P rules u past a e next right
          (fun j => (le_max_left _ _).trans (floor.1 (F.freeNode j)))
          (fun j _ => (le_max_right _ _).trans (floor.1 j))
          (fun j l _ lt => (le_max_right _ _).trans (floor.2 j l lt))
          (fun j _ => bgValue P u bg j) ((le_abs_self _).trans upper)
        simpa only [aEq] using value
    · by_cases right : e ∈ Set.range F.freeNode
      · let L := max 1 capFloor
        have one : 1 ≤ L := le_max_left _ _
        have capLe : capFloor ≤ L := le_max_right _ _
        refine ⟨L, one, ?_⟩
        intro i P u adm floor later
        rcases adm with ⟨late, past, cut, same, _, bg⟩
        obtain ⟨low, ordered⟩ := lower P u d B p L one floor later
        exact capGrowth i P u late past cut same d h left right
          (fun j _ => capLe.trans (floor.1 j)) (fun j l _ lt => capLe.trans (floor.2 j l lt))
          low ordered (bgValue P u bg d) (bgSlope P u bg d)
      · obtain ⟨growthL, growth⟩ :=
          initialDependent_pair_rate_floor_exists V adjacent left right backgroundCap
        let L := max 1 growthL
        have one : 1 ≤ L := le_max_left _ _
        have growthLe : growthL ≤ L := le_max_right _ _
        refine ⟨L, one, ?_⟩
        intro i P u adm floor later
        rcases adm with ⟨_, past, _, _, _, bg⟩
        obtain ⟨low, ordered⟩ := lower P u d B p L one floor later
        exact growth P u past (fun j _ => growthLe.trans (floor.1 j))
          (fun j l _ lt => growthLe.trans (floor.2 j l lt)) low ordered
          (bgValue P u bg) (bgSlope P u bg)
  have uniform (r : ℕ) :
      ∃ (B L : ℝ) (p : ℕ), 0 < B ∧ 1 ≤ L ∧
        ∀ (i : ι) (P : FreePath F) (u : ℝ), admitted i P u → floors L P u → tail (m - r) B p P u := by
    induction r with
    | zero =>
      refine ⟨1, 1, 0, one_pos, le_rfl, fun _ _ _ _ _ => ⟨?_, ?_⟩⟩
      · intro j beyond
        have size := j.isLt
        omega
      · intro j l beyond _
        have size := j.isLt
        omega
    | succ r ih =>
      by_cases done : m ≤ r
      · have same : m - (r + 1) = m - r := by omega
        simpa only [Nat.succ_eq_add_one, same] using ih
      obtain ⟨B, prevL, p, positive, prevOne, previous⟩ := ih
      let d : Fin m := ⟨m - (r + 1), by omega⟩
      have prevIndex : d.val + 1 = m - r := by dsimp [d]; omega
      obtain ⟨C, nodeL, q, nonnegative, nodeOne, estimate⟩ := addNode d B p positive.le
      have nextGap : ∃ L : ℝ, 1 ≤ L ∧
          ∀ (i : ι) (P : FreePath F) (u : ℝ), admitted i P u → floors L P u →
            tail (d.val + 1) B p P u → ∀ e : Fin m, e.val = d.val + 1 → gap P u d e := by
        by_cases next : d.val + 1 < m
        · obtain ⟨L, one, step⟩ := addGap d next B p
          exact ⟨L, one, fun i P u adm floor later e equal =>
            (Fin.ext equal : e = ⟨d.val + 1, next⟩).symm ▸ step i P u adm floor later⟩
        · exact ⟨1, le_rfl, fun _ _ _ _ _ _ e equal => (next (equal ▸ e.isLt)).elim⟩
      obtain ⟨gapL, gapOne, adjacent⟩ := nextGap
      let L := max prevL (max nodeL gapL)
      have one : 1 ≤ L := prevOne.trans (le_max_left _ _)
      have previousLe : prevL ≤ L := le_max_left _ _
      have nodeLe : nodeL ≤ L := (le_max_left _ _).trans (le_max_right _ _)
      have gapLe : gapL ≤ L := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨max B C, L, max p q, positive.trans_le (le_max_left _ _), one, ?_⟩
      intro i P u adm floor
      have weaker (S : ℝ) (le : S ≤ L) : floors S P u :=
        ⟨fun j => le.trans (floor.1 j), fun j l lt => le.trans (floor.2 j l lt)⟩
      have later : tail (d.val + 1) B p P u := by
        rw [prevIndex]
        exact previous i P u adm (weaker prevL previousLe)
      obtain ⟨low, jet⟩ := estimate i P u adm (weaker nodeL nodeLe) later
      refine ⟨?_, ?_⟩
      · intro j atTail
        have atTail' : d ≤ j := atTail
        rcases atTail'.eq_or_lt with equal | after
        · subst j
          exact ⟨low, jet.mono (le_max_right _ _) (le_max_right _ _) (one.trans (floor.1 d))⟩
        · obtain ⟨rate, jets⟩ := later.1 j (Nat.succ_le_of_lt after)
          exact ⟨rate, jets.mono (le_max_left _ _) (le_max_left _ _) (one.trans (floor.1 j))⟩
      · intro j l atTail ordered
        have atTail' : d ≤ j := atTail
        rcases atTail'.eq_or_lt with equal | after
        · subst j
          have next : d.val + 1 < m := (Nat.succ_le_of_lt ordered).trans_lt l.isLt
          let e : Fin m := ⟨d.val + 1, next⟩
          have first := adjacent i P u adm (weaker gapL gapLe) later e rfl
          have compare : e ≤ l := Fin.le_def.mpr (Nat.succ_le_of_lt ordered)
          rcases compare.eq_or_lt with equal | after
          · simpa only [← equal] using first
          · have rest := later.2 e l le_rfl after
            dsimp only [gap] at first rest ⊢
            linarith only [first, rest]
        · exact later.2 j l (Nat.succ_le_of_lt after) ordered
  obtain ⟨B, L, p, positive, _, uniform⟩ := uniform m
  obtain ⟨U, logFloors⟩ := initialFamily_mixed_log_floors_exists A saturated θPositive angles
    backgroundCap (max L target)
  refine ⟨B, max capStart U, p, positive, ?_⟩
  intro i P u late past cut same rules bg
  have bgValue (j : Fin m) : |P.referenceBackground u j| ≤ M := by
    simpa only [iteratedDeriv_zero] using bg j 0 (Nat.zero_le _)
  have logs := logFloors i P u ((le_max_right _ _).trans late) past cut same rules bgValue
  have bounded := uniform i P u ⟨(le_max_left _ _).trans late, past, cut, same, rules, bg⟩
    ⟨fun j => (le_max_left _ _).trans (logs.1 j), fun j l lt => (le_max_left _ _).trans (logs.2 j l lt)⟩
  rw [Nat.sub_self] at bounded
  exact ⟨fun j => ⟨(le_max_right _ _).trans (logs.1 j), bounded.1 j (Nat.zero_le _)⟩,
    fun j l lt => ⟨(le_max_right _ _).trans (logs.2 j l lt), bounded.2 j l (Nat.zero_le _) lt⟩⟩

#print axioms initialFamily_mixed_real_rates_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
