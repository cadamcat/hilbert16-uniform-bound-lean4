import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedAdjacentFreeGap
import Hilbert16.CleanRoom.Calculus.PreparedDependentOrdering
import Hilbert16.CleanRoom.Calculus.PreparedDependentRelativeGap
import Hilbert16.CleanRoom.Calculus.PreparedFreeBoundaryFloor
import Hilbert16.CleanRoom.Calculus.PreparedNonadjacentGapBounds
import Hilbert16.CleanRoom.Calculus.PreparedRealLowerRate
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
import Hilbert16.CleanRoom.Calculus.PreparedSaturatedBoundary
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Common numerical floors on a prepared real flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

private theorem restrictReferenceFloor {P : FreePath F} {e : Fin m} {t v w : ℝ}
    (bounds : ReferenceTailBounds P e t v) (floor : w ≤ v) : ReferenceTailBounds P e t w := by
  refine ⟨fun l hl => ?_, fun l j hl hj => ?_⟩
  · exact ⟨floor.trans (bounds.1 l hl).1, floor.trans (bounds.1 l hl).2⟩
  · exact ⟨floor.trans (bounds.2 l j hl hj).1, floor.trans (bounds.2 l j hl hj).2⟩

private def PreparedFromLater (A : ControlledPacketTests F b R ι) (e : Fin m) (M : ℝ)
    (estimate : FreePath F → ℝ → Prop) : Prop :=
  ∃ (floor : ℝ) (H : RateThreshold m), CommonFar A H ∧
    ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
      ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        ReferenceTailBounds P e t floor → estimate P t

private theorem path_started_at_forward (A : ControlledPacketTests F b R ι) (a : ι) (e : Fin m)
    {t : ℝ} (late : (A.test a).workingAnchor - R.backstep < t) : (A.test a).path.start < t := by
  let T := A.test a
  exact (T.geometry.path_start.trans T.geometry_backstep.le).trans_lt late

private theorem preparedReferenceRow (A : ControlledPacketTests F b R ι) (e : Fin m)
    {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    PreparedFromLater A e M fun P t => T ≤ P.referenceLog e t ∧ T ≤ P.rate e t := by
  by_cases free : e ∈ range F.freeNode
  · obtain ⟨H, common, serve⟩ := controlledFamily_freeReferenceFloor A free T
    exact ⟨0, H, common, fun a t _ ready β smooth _ _ => serve a t ready β smooth⟩
  · obtain ⟨c, strict, positive, earlier⟩ := F.leading e free
    have child : LeadingChild F e c := ⟨free, strict, positive, earlier⟩
    obtain ⟨floor, serve⟩ := dependentRow_of_referenceTailBounds child hM hT
    refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
    intro a t late _ β smooth bg P suffix
    have started : P.start < t := path_started_at_forward A a e late
    have estimates := serve P t started suffix (bg e).1 (bg e).2
    exact ⟨by linarith only [hT, estimates.1.1, estimates.1.2.1],
      by linarith only [hT, estimates.2.1, estimates.2.2.1]⟩

private theorem preparedAdjacentGap (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (e : Fin m) {M T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    PreparedFromLater A e M fun P t => ∀ j : Fin m, j.val = e.val + 1 →
      T ≤ P.referenceLog e t - P.referenceLog j t ∧ T ≤ P.rate e t - P.rate j t := by
  by_cases existsNext : e.val + 1 < m
  swap
  · refine ⟨0, ⟨[]⟩, CommonFar.nil, ?_⟩
    intro a t late ready β smooth bg P suffix j next
    exact (existsNext (next ▸ j.isLt)).elim
  let j : Fin m := ⟨e.val + 1, existsNext⟩
  have after : e < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
  have reduce {P : FreePath F} {t : ℝ}
      (h : T ≤ P.referenceLog e t - P.referenceLog j t ∧ T ≤ P.rate e t - P.rate j t) :
      ∀ l : Fin m, l.val = e.val + 1 →
        T ≤ P.referenceLog e t - P.referenceLog l t ∧ T ≤ P.rate e t - P.rate l t := by
    intro l eq
    exact (Fin.ext eq : l = j).symm ▸ h
  by_cases freeE : e ∈ range F.freeNode
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨H, common, serve⟩ := controlledFamily_freeGapFloor A after freeE freeJ T
      exact ⟨0, H, common, fun a t _ ready β smooth _ _ => reduce (serve a t ready β smooth)⟩
    · obtain ⟨l, rfl⟩ := freeE
      obtain ⟨floor, serve⟩ := freeBoundary_of_referenceTailBounds (l := l) (i := j) rfl freeJ hM hT
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P suffix
      have rules : FollowsFreeRules P := FreePath.withReferenceBackground_followsFreeRules
        (A.test a).path β smooth (A.free_rules a)
      exact reduce (serve P rules t (path_started_at_forward A a (F.freeNode l) late) suffix bg)
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨c, strict, positive, earlier⟩ := F.leading e freeE
      have child : LeadingChild F e c := ⟨freeE, strict, positive, earlier⟩
      obtain ⟨floor, H, common, serve⟩ := controlledFamily_preparedSaturatedBoundary anchors A rfl child freeJ hM hT
      refine ⟨floor, H, common, ?_⟩
      intro a t late ready β smooth bg P suffix
      have estimates := serve a t late ready β smooth (bg e).1 (bg e).2 suffix
      exact reduce ⟨estimates.1, estimates.2.1⟩
    · obtain ⟨c, later, positive, earlier, _⟩ :=
        FlagSequence.dependentGapLeading anchors.flag after freeE freeJ
      obtain ⟨floor, serve⟩ := dependentGap_of_referenceTailBounds freeE freeJ later positive earlier
        (show 0 < 2 * M by positivity) hT
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P suffix
      have bgGap : |β t e - β t j| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg e).1 (bg j).1)).trans_eq (by ring)
      have bgRate : |deriv (fun u => β u e) t - deriv (fun u => β u j) t| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg e).2 (bg j).2)).trans_eq (by ring)
      have estimates := serve P t (path_started_at_forward A a e late) suffix bgGap bgRate
      exact reduce ⟨by linarith only [hT, estimates.1.1, estimates.1.2.1],
        by linarith only [hT, estimates.2.1, estimates.2.2.1]⟩

/-- A common numerical threshold on the original tests pays every prescribed
lower floor on the prepared real suffix. The new background values and first
jets are bounded at the sampled real column. The flag is the saturated
flag of the actual stage anchor regime. Source: `02-flags.tex:366–387,409–505`;
`04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_preparedReferenceFloor (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) (d : Fin m) {T : ℝ} (hT : 0 < T) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          ReferenceTailBounds (FreePath.withReferenceBackground (A.test a).path β smooth) d t T := by
  suffices all : ∀ depth (i : Fin m), m - i.val = depth → ∀ floor : ℝ, 0 < floor →
      ∃ H : RateThreshold m, CommonFar A H ∧
        ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
          ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
            (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
            ReferenceTailBounds (FreePath.withReferenceBackground (A.test a).path β smooth) i t floor from
    all _ d rfl T hT
  intro depth
  induction depth using Nat.strong_induction_on with
  | h depth ih =>
    intro i hi target hTarget
    by_cases next : i.val + 1 < m
    swap
    · refine ⟨⟨[]⟩, CommonFar.nil, fun a t late ready β smooth bg => ?_⟩
      have impossible (l : Fin m) (after : i < l) : False := by
        have less := Fin.lt_def.mp after
        have := l.isLt
        omega
      exact ⟨fun l after => (impossible l after).elim, fun l j after _ => (impossible l after).elim⟩
    let e : Fin m := ⟨i.val + 1, next⟩
    obtain ⟨headFloor, H₁, common₁, head⟩ := preparedReferenceRow A e hM hTarget
    obtain ⟨gapFloor, H₂, common₂, edge⟩ := preparedAdjacentGap anchors A e hM hTarget
    let floor := max target (max headFloor gapFloor)
    have depth_lt : m - e.val < depth := by dsimp only [e]; omega
    obtain ⟨H₀, common₀, previous⟩ := ih (m - e.val) depth_lt e rfl floor
      (hTarget.trans_le (le_max_left _ _))
    refine ⟨⟨H₀.comparisons ++ (H₁.comparisons ++ H₂.comparisons)⟩, common₀.append (common₁.append common₂), ?_⟩
    intro a t late ready β smooth bg
    obtain ⟨h₀, rest⟩ := (RateThreshold.ready_append H₀ ⟨H₁.comparisons ++ H₂.comparisons⟩).mp ready
    obtain ⟨h₁, h₂⟩ := (RateThreshold.ready_append H₁ H₂).mp rest
    have suffix := previous a t late h₀ β smooth bg
    exact ReferenceTailBounds.prepend rfl hTarget.le (restrictReferenceFloor suffix (le_max_left _ _))
      (head a t late h₁ β smooth bg (restrictReferenceFloor suffix ((le_max_left _ _).trans (le_max_right _ _))))
      (edge a t late h₂ β smooth bg (restrictReferenceFloor suffix ((le_max_right _ _).trans (le_max_right _ _))))

/-- The full real column has common lower bounds for every logarithm, every
speed, and every ordered pair of their differences. Source:
`02-flags.tex:366–387,495–505`; `04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_preparedAllFloors (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) {T : ℝ} (hT : 0 < T) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          (∀ i, T ≤ P.referenceLog i t ∧ T ≤ P.rate i t) ∧
          ∀ i j, i < j →
            T ≤ P.referenceLog i t - P.referenceLog j t ∧ T ≤ P.rate i t - P.rate j t := by
  by_cases nonempty : 0 < m
  swap
  · have impossible (i : Fin m) : False := by have := i.isLt; omega
    exact ⟨⟨[]⟩, CommonFar.nil, fun _ _ _ _ _ _ _ =>
      ⟨fun i => (impossible i).elim, fun i _ _ => (impossible i).elim⟩⟩
  let i₀ : Fin m := ⟨0, nonempty⟩
  obtain ⟨headFloor, H₁, common₁, head⟩ := preparedReferenceRow A i₀ hM hT
  obtain ⟨gapFloor, H₂, common₂, edge⟩ := preparedAdjacentGap anchors A i₀ hM hT
  let floor := max T (max headFloor gapFloor)
  obtain ⟨H₀, common₀, previous⟩ := controlledFamily_preparedReferenceFloor anchors A hM i₀
    (hT.trans_le (le_max_left T (max headFloor gapFloor)))
  refine ⟨⟨H₀.comparisons ++ (H₁.comparisons ++ H₂.comparisons)⟩,
    common₀.append (common₁.append common₂), ?_⟩
  intro a t late ready β smooth bg P
  obtain ⟨h₀, rest⟩ := (RateThreshold.ready_append H₀ ⟨H₁.comparisons ++ H₂.comparisons⟩).mp ready
  obtain ⟨h₁, h₂⟩ := (RateThreshold.ready_append H₁ H₂).mp rest
  have large := previous a t late h₀ β smooth bg
  have tail : ReferenceTailBounds P i₀ t T := restrictReferenceFloor large (le_max_left _ _)
  have first := head a t late h₁ β smooth bg
    (restrictReferenceFloor large ((le_max_left _ _).trans (le_max_right _ _)))
  have adjacent := edge a t late h₂ β smooth bg
    (restrictReferenceFloor large ((le_max_right _ _).trans (le_max_right _ _)))
  have least (i : Fin m) : i₀ ≤ i := Fin.le_def.mpr (Nat.zero_le _)
  refine ⟨fun i => ?_, fun i j ordered => ?_⟩
  · rcases (least i).lt_or_eq with later | eq
    · exact tail.1 i later
    · exact eq ▸ first
  · rcases (least i).lt_or_eq with later | eq
    · exact tail.2 i j later ordered
    subst i
    have jPos : 0 < j.val := Fin.lt_def.mp ordered
    let j₁ : Fin m := ⟨1, by have := j.isLt; omega⟩
    have j₁Le : j₁ ≤ j := Fin.le_def.mpr jPos
    rcases j₁Le.lt_or_eq with further | equal
    · have h₁ := adjacent j₁ rfl
      have after : i₀ < j₁ := Fin.lt_def.mpr (show (0 : ℕ) < 1 from Nat.zero_lt_succ 0)
      have h₂ := tail.2 j₁ j after further
      exact ⟨by linarith only [hT, h₁.1, h₂.1], by linarith only [hT, h₁.2, h₂.2]⟩
    · exact equal ▸ adjacent j₁ rfl

/-- Bounded replacement of the actual real background preserves
divergence of the logarithms, speeds, and their ordered differences.
Source: `02-flags.tex:366–387,495–505`. -/
theorem controlledFamily_preparedRealDivergence (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (a : ι) {M : ℝ} (hM : 0 < M)
    (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β)
    (bounded : ∀ᶠ t : ℝ in atTop, ∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) :
    let P := FreePath.withReferenceBackground (A.test a).path β smooth
    (∀ i, Tendsto (P.referenceLog i) atTop atTop ∧ Tendsto (P.rate i) atTop atTop) ∧
    ∀ i j, i < j → Tendsto (fun u => P.referenceLog i u - P.referenceLog j u) atTop atTop ∧
      Tendsto (fun u => P.rate i u - P.rate j u) atTop atTop := by
  intro P
  have ready (x : ℝ) :
      ∀ᶠ t : ℝ in atTop, (∀ i, x ≤ P.referenceLog i t ∧ x ≤ P.rate i t) ∧
        ∀ i j, i < j → x ≤ P.referenceLog i t - P.referenceLog j t ∧ x ≤ P.rate i t - P.rate j t := by
    obtain ⟨H, common, all⟩ :=
      controlledFamily_preparedAllFloors anchors A hM (show 0 < max 1 x from zero_lt_one.trans_le (le_max_left _ _))
    filter_upwards [eventually_gt_atTop ((A.test a).workingAnchor - R.backstep),
      common.eventually_ready a, bounded] with t late threshold bg
    obtain ⟨rows, gaps⟩ := all a t late threshold β smooth bg
    have floor : x ≤ max 1 x := le_max_right _ _
    exact ⟨fun i => ⟨floor.trans (rows i).1, floor.trans (rows i).2⟩,
      fun i j order => ⟨floor.trans (gaps i j order).1, floor.trans (gaps i j order).2⟩⟩
  exact ⟨fun i => ⟨tendsto_atTop.2 fun x => (ready x).mono fun _ h => (h.1 i).1,
      tendsto_atTop.2 fun x => (ready x).mono fun _ h => (h.1 i).2⟩,
    fun i j order => ⟨tendsto_atTop.2 fun x => (ready x).mono fun _ h => (h.2 i j order).1,
      tendsto_atTop.2 fun x => (ready x).mono fun _ h => (h.2 i j order).2⟩⟩


private theorem preparedAdjacentRelative (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (i : Fin m) {M : ℝ} (hM : 0 < M) :
    PreparedFromLater A i M fun P t => ∀ j : Fin m, j.val = i.val + 1 →
      (P.rate i t - P.rate j t) / (P.referenceLog i t - P.referenceLog j t) ≤
        max 6 A.commonBound * P.rate j t := by
  by_cases next : i.val + 1 < m
  swap
  · refine ⟨0, ⟨[]⟩, CommonFar.nil, ?_⟩
    intro a t late ready β smooth bg P tail j hj
    exact (next (hj ▸ j.isLt)).elim
  let j : Fin m := ⟨i.val + 1, next⟩
  have after : i < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
  have reduce {P : FreePath F} {t : ℝ}
      (bound : (P.rate i t - P.rate j t) / (P.referenceLog i t - P.referenceLog j t) ≤
        max 6 A.commonBound * P.rate j t) :
      ∀ l : Fin m, l.val = i.val + 1 →
        (P.rate i t - P.rate l t) / (P.referenceLog i t - P.referenceLog l t) ≤
          max 6 A.commonBound * P.rate l t := by
    intro l eq
    exact (Fin.ext eq : l = j).symm ▸ bound
  by_cases freeI : i ∈ range F.freeNode
  · by_cases freeJ : j ∈ range F.freeNode
    · refine ⟨0, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P tail
      let T := A.test a
      have inside : (T.geometry.room true i).start < t := ((T.geometry.common_start true i).trans T.geometry_backstep).trans_lt late
      have logEq (p : Fin m) (free : p ∈ range F.freeNode) : P.referenceLog p = T.path.referenceLog p :=
        FreePath.withReferenceBackground_log_eq T.path β smooth free
      have rateEq (p : Fin m) (free : p ∈ range F.freeNode) : P.rate p = T.path.rate p :=
        congrArg deriv (logEq p free)
      apply reduce
      rw [logEq i freeI, logEq j freeJ, rateEq i freeI, rateEq j freeJ]
      exact (T.geometry.relative_gap_speed true i i next t inside).trans
        (mul_le_mul_of_nonneg_right ((A.geometry_bound a).trans (le_max_right _ _))
          (T.geometry.rates_positive true j t (((T.geometry.common_start true j).trans T.geometry_backstep).trans_lt late)).le)
    · obtain ⟨l, rfl⟩ := freeI
      obtain ⟨floor, serve⟩ := controlledFamily_freeBoundary_relativeSpeed A (l := l) (i := j) rfl freeJ hM
      refine ⟨max 1 floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P tail
      have estimate := serve a t late β smooth bg (restrictReferenceFloor tail (le_max_right _ _))
      have nonnegative : 0 ≤ P.rate j t := (zero_le_one.trans (le_max_left _ _)).trans (tail.1 j after).2
      have six : (4 : ℝ) ≤ max 6 A.commonBound := (by norm_num : (4 : ℝ) ≤ 6).trans (le_max_left _ _)
      exact reduce (estimate.trans (mul_le_mul_of_nonneg_right six nonnegative))
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨c, strict, positive, earlier⟩ := F.leading i freeI
      have child : LeadingChild F i c := ⟨freeI, strict, positive, earlier⟩
      obtain ⟨floor, H, common, serve⟩ := controlledFamily_preparedSaturatedBoundary anchors A rfl child freeJ hM one_pos
      refine ⟨max 1 floor, H, common, ?_⟩
      intro a t late ready β smooth bg P tail
      have estimate := serve a t late ready β smooth (bg i).1 (bg i).2
        (restrictReferenceFloor tail (le_max_right _ _))
      have nonnegative : 0 ≤ P.rate j t := (zero_le_one.trans (le_max_left _ _)).trans (tail.1 j after).2
      exact reduce (estimate.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) nonnegative))
    · obtain ⟨floor, serve⟩ :=
        dependentAdjacentGap_relativeSpeed anchors.flag (i := i) (j := j) rfl freeI freeJ
          (show 0 < 2 * M by positivity)
      refine ⟨max 1 floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P tail
      have bgGap : |β t i - β t j| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).1 (bg j).1)).trans_eq (by ring)
      have bgRate : |deriv (fun u => β u i) t - deriv (fun u => β u j) t| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).2 (bg j).2)).trans_eq (by ring)
      have estimate := serve P t (path_started_at_forward A a i late)
        (restrictReferenceFloor tail (le_max_right _ _)) bgGap bgRate
      have nonnegative : 0 ≤ P.rate j t := (zero_le_one.trans (le_max_left _ _)).trans (tail.1 j after).2
      exact reduce (estimate.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) nonnegative))


private theorem controlledFamily_preparedColumn_of_later (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) {p : Fin m → FreePath F → ℝ → Prop}
    (estimates : ∀ i, PreparedFromLater A i M (p i)) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i, p i P t := by
  classical
  let floor (i : Fin m) := (estimates i).choose
  let cut (i : Fin m) := (estimates i).choose_spec.choose
  let commonFloor := 1 + ∑ i, max (floor i) 0
  have positive : 0 < commonFloor := by
    dsimp only [commonFloor]
    have nonnegative : 0 ≤ ∑ i, max (floor i) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  have owns (i : Fin m) : floor i ≤ commonFloor := calc
    _ ≤ max (floor i) 0 := le_max_left _ _
    _ ≤ ∑ j, max (floor j) 0 :=
      Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_univ i)
    _ ≤ _ := by dsimp only [commonFloor]; linarith
  obtain ⟨H₀, common₀, allFloors⟩ := controlledFamily_preparedAllFloors anchors A hM positive
  let H₁ : RateThreshold m := ⟨(List.finRange m).flatMap (fun i => (cut i).comparisons)⟩
  have common₁ : CommonFar A H₁ := by
    intro e mem
    obtain ⟨i, _, he⟩ := List.mem_flatMap.mp mem
    exact (estimates i).choose_spec.choose_spec.1 e he
  refine ⟨⟨H₀.comparisons ++ H₁.comparisons⟩, common₀.append common₁, ?_⟩
  intro a t late ready β smooth bg P i
  obtain ⟨h₀, h₁⟩ := (RateThreshold.ready_append H₀ H₁).mp ready
  obtain ⟨rows, gaps⟩ := allFloors a t late h₀ β smooth bg
  have tail : ReferenceTailBounds P i t (floor i) := by
    refine ⟨fun l _ => ⟨(owns i).trans (rows l).1, (owns i).trans (rows l).2⟩,
      fun l l' _ order => ⟨(owns i).trans (gaps l l' order).1, (owns i).trans (gaps l l' order).2⟩⟩
  have threshold : (cut i).Ready (A.test a).path t := by
    intro e he
    exact h₁ e (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩)
  exact (estimates i).choose_spec.choose_spec.2 a t late threshold β smooth bg tail

/-- The selected flag has a common relative speed bound at every adjacent
gap on the prepared real ray, after one numerical threshold on the original
tests. Source: `02-flags.tex:369–378,426–499`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_preparedRelativeSpeed (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i j : Fin m, j.val = i.val + 1 →
            (P.rate i t - P.rate j t) / (P.referenceLog i t - P.referenceLog j t) ≤
              max 6 A.commonBound * P.rate j t := by
  exact controlledFamily_preparedColumn_of_later anchors A hM
    (fun i => preparedAdjacentRelative anchors A i hM)


private theorem preparedAdjacentLower (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (i : Fin m) {M : ℝ} (hM : 0 < M) :
    PreparedFromLater A i M fun P t => ∀ j : Fin m, j.val = i.val + 1 →
      (P.referenceLog i t - P.referenceLog j t) / 2 ≤ P.rate i t - P.rate j t := by
  by_cases next : i.val + 1 < m
  swap
  · refine ⟨0, ⟨[]⟩, CommonFar.nil, ?_⟩
    intro a t late ready β smooth bg P tail j hj
    exact (next (hj ▸ j.isLt)).elim
  let j : Fin m := ⟨i.val + 1, next⟩
  have after : i < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
  have reduce {P : FreePath F} {t : ℝ}
      (bound : (P.referenceLog i t - P.referenceLog j t) / 2 ≤ P.rate i t - P.rate j t) :
      ∀ l : Fin m, l.val = i.val + 1 →
        (P.referenceLog i t - P.referenceLog l t) / 2 ≤ P.rate i t - P.rate l t := by
    intro l eq
    exact (Fin.ext eq : l = j).symm ▸ bound
  by_cases freeI : i ∈ range F.freeNode
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨l, hl⟩ := freeI
      obtain ⟨lNext, hk⟩ := freeJ
      have step : (F.freeNode lNext).val = (F.freeNode l).val + 1 := by rw [hl, hk]
      refine ⟨1, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P tail
      have rules := FreePath.withReferenceBackground_followsFreeRules (A.test a).path β smooth (A.free_rules a)
      have positive (e : Fin k) (later : F.freeNode l < F.freeNode e) : 1 ≤ P.rate (F.freeNode e) t := by
        rw [hl] at later
        exact (tail.1 _ later).2
      have sorted (e : Fin k) (later : F.freeNode lNext ≤ F.freeNode e) :
          P.rate (F.freeNode e) t ≤ P.rate (F.freeNode lNext) t := by
        rw [hk] at later ⊢
        rcases later.lt_or_eq with strict | same
        · exact sub_nonneg.mp (zero_le_one.trans (tail.2 _ _ after strict).2)
        · rw [same]
      have estimates := FreePath.adjacentFreeGap_rateBounds P rules step (path_started_at_forward A a i late)
        positive sorted
      apply reduce
      rw [← hl, ← hk]
      linarith only [estimates.1, estimates.2.1]
    · obtain ⟨l, rfl⟩ := freeI
      obtain ⟨floor, serve⟩ := freeBoundary_rateLower_of_referenceTailBounds (l := l) (i := j) rfl freeJ hM one_pos
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P suffix
      have rules := FreePath.withReferenceBackground_followsFreeRules (A.test a).path β smooth (A.free_rules a)
      have estimates := serve P rules t (path_started_at_forward A a (F.freeNode l) late) suffix bg
      exact reduce (by linarith only [estimates.1, estimates.2.2])
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨c, strict, positive, earlier⟩ := F.leading i freeI
      have child : LeadingChild F i c := ⟨freeI, strict, positive, earlier⟩
      obtain ⟨floor, H, common, serve⟩ :=
        controlledFamily_preparedSaturatedBoundaryRates anchors A rfl child freeJ hM one_pos
      refine ⟨floor, H, common, ?_⟩
      intro a t late ready β smooth bg P suffix
      have estimates := serve a t late ready β smooth (bg i).1 (bg i).2 suffix
      exact reduce estimates.2.2.2
    · obtain ⟨c, later, positive, earlier, _⟩ :=
        FlagSequence.dependentGapLeading anchors.flag after freeI freeJ
      obtain ⟨floor, serve⟩ := dependentGap_of_referenceTailBounds freeI freeJ later positive earlier
        (show 0 < 2 * M by positivity) one_pos
      refine ⟨max 3 floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late _ β smooth bg P suffix
      have bgGap : |β t i - β t j| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).1 (bg j).1)).trans_eq (by ring)
      have bgRate : |deriv (fun u => β u i) t - deriv (fun u => β u j) t| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).2 (bg j).2)).trans_eq (by ring)
      have estimates := serve P t (path_started_at_forward A a i late)
        (restrictReferenceFloor suffix (le_max_right _ _)) bgGap bgRate
      have speed : 3 ≤ P.rate c t := (le_max_left _ _).trans (suffix.1 c later).2
      have rateLower : (F.coefficient i c - F.coefficient j c) * (P.scale c t * P.rate c t) / 4 ≤
          P.rate i t - P.rate j t := by linarith only [estimates.2.1, estimates.2.2.1]
      exact reduce (leadingValue_half_le_speed positive speed estimates.1.2.2 rateLower)

/-- The real speed gap pays at least half the real logarithmic gap
for every ordered pair on the prepared flag.
Source: `02-flags.tex:369–378,426–505`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_preparedGapLower (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i j, i < j → (P.referenceLog i t - P.referenceLog j t) / 2 ≤ P.rate i t - P.rate j t := by
  obtain ⟨H, common, adjacent⟩ := controlledFamily_preparedColumn_of_later anchors A hM
    (fun i => preparedAdjacentLower anchors A i hM)
  exact ⟨H, common, fun a t late ready β smooth bg =>
    realGap_lower_of_adjacent _ _ (adjacent a t late ready β smooth bg)⟩

private theorem ReferenceTailBounds.exp_clock_le_scale {P : FreePath F} {i c : Fin m}
    {t floor : ℝ} (tail : ReferenceTailBounds P i t floor) (started : P.start < t)
    (floorPositive : 0 ≤ floor) (later : i < c) : Real.exp t ≤ P.scale c t := by
  have terminal : c ≤ P.smallestNode := Fin.le_def.mpr (by
    have := P.smallest_last
    have := c.isLt
    omega)
  have read : P.referenceLog P.smallestNode t ≤ P.referenceLog c t := by
    rcases terminal.lt_or_eq with before | same
    · exact sub_nonneg.mp (floorPositive.trans (tail.2 _ _ later before).1)
    · rw [same]
  rw [P.smallest_log t started] at read
  exact (by linarith only [Real.add_one_le_exp (Real.exp t)] :
    Real.exp t ≤ Real.exp (Real.exp t)).trans (Real.exp_le_exp.mpr read)

private theorem preparedAdjacentExponential (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (i : Fin m) {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ PreparedFromLater A i M fun P t => ∀ j : Fin m, j.val = i.val + 1 →
      (i ∉ range F.freeNode ∨ j ∉ range F.freeNode) →
      c * Real.exp t ≤ P.referenceLog i t - P.referenceLog j t := by
  by_cases next : i.val + 1 < m
  swap
  · refine ⟨1, one_pos, 0, ⟨[]⟩, CommonFar.nil, ?_⟩
    intro a t late ready β smooth bg P tail j hj absent
    exact (next (hj ▸ j.isLt)).elim
  let j : Fin m := ⟨i.val + 1, next⟩
  have after : i < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
  have reduce {P : FreePath F} {c t : ℝ}
      (bound : (i ∉ range F.freeNode ∨ j ∉ range F.freeNode) →
        c * Real.exp t ≤ P.referenceLog i t - P.referenceLog j t) :
      ∀ l : Fin m, l.val = i.val + 1 → (i ∉ range F.freeNode ∨ l ∉ range F.freeNode) →
        c * Real.exp t ≤ P.referenceLog i t - P.referenceLog l t := by
    intro l eq
    exact (Fin.ext eq : l = j).symm ▸ bound
  by_cases freeI : i ∈ range F.freeNode
  · by_cases freeJ : j ∈ range F.freeNode
    · refine ⟨1, one_pos, 0, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late ready β smooth bg P tail
      exact reduce (fun marked => (marked.elim (fun h => h freeI) (fun h => h freeJ)).elim)
    · obtain ⟨l, rfl⟩ := freeI
      obtain ⟨floor, serve⟩ := freeBoundary_leading_of_referenceTailBounds (l := l) (i := j) rfl freeJ hM one_pos
      refine ⟨1 / 2, by norm_num, max 0 floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late ready β smooth bg P suffix
      have rules := FreePath.withReferenceBackground_followsFreeRules (A.test a).path β smooth (A.free_rules a)
      have past : P.start < t := path_started_at_forward A a (F.freeNode l) late
      obtain ⟨terminal, later, leading⟩ :=
        (serve P rules t past (restrictReferenceFloor suffix (le_max_right _ _)) bg).2.2.2
      have clock := suffix.exp_clock_le_scale past (le_max_left _ _) later
      have big : 1 ≤ P.scale (F.freeNode terminal) t := by
        exact Real.one_le_exp ((le_max_left 0 floor).trans (suffix.1 _ later).1)
      have square : P.scale (F.freeNode terminal) t ≤ P.scale (F.freeNode terminal) t ^ 2 := by
        nlinarith only [big, mul_nonneg (zero_le_one.trans big) (sub_nonneg.mpr big)]
      exact reduce (fun _ => by linarith only [clock, square, leading])
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨c, strict, positive, earlier⟩ := F.leading i freeI
      have child : LeadingChild F i c := ⟨freeI, strict, positive, earlier⟩
      obtain ⟨floor, H, common, serve⟩ :=
        controlledFamily_preparedSaturatedBoundaryLeading anchors A rfl child freeJ hM one_pos
      refine ⟨F.coefficient i c / 4, by positivity, max 0 floor, H, common, ?_⟩
      intro a t late ready β smooth bg P suffix
      have past : P.start < t := path_started_at_forward A a i late
      have estimate := serve a t late ready β smooth (bg i).1 (bg i).2
        (restrictReferenceFloor suffix (le_max_right _ _))
      have clock := suffix.exp_clock_le_scale past (le_max_left _ _) strict
      have leading : F.coefficient i c / 4 * P.scale c t ≤
          P.referenceLog i t - P.referenceLog j t := by
        linarith only [estimate.2.2.2.2.1]
      exact reduce (fun _ => (mul_le_mul_of_nonneg_left clock (by positivity)).trans leading)
    · obtain ⟨c, later, positive, earlier, _⟩ :=
        FlagSequence.dependentGapLeading anchors.flag after freeI freeJ
      obtain ⟨floor, serve⟩ := dependentGap_of_referenceTailBounds freeI freeJ later positive earlier
        (show 0 < 2 * M by positivity) one_pos
      refine ⟨(F.coefficient i c - F.coefficient j c) / 2, by positivity, max 0 floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late ready β smooth bg P suffix
      have bgGap : |β t i - β t j| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).1 (bg j).1)).trans_eq (by ring)
      have bgRate : |deriv (fun u => β u i) t - deriv (fun u => β u j) t| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).2 (bg j).2)).trans_eq (by ring)
      have past : P.start < t := path_started_at_forward A a i late
      have estimate := serve P t past (restrictReferenceFloor suffix (le_max_right _ _)) bgGap bgRate
      have clock := suffix.exp_clock_le_scale past (le_max_left _ _) later
      have leading : (F.coefficient i c - F.coefficient j c) / 2 * P.scale c t ≤
          P.referenceLog i t - P.referenceLog j t := by
        linarith only [estimate.1.2.1]
      exact reduce (fun _ => (mul_le_mul_of_nonneg_left clock (by positivity)).trans leading)

/-- Every ordered gap with a dependent endpoint is bounded below by
one common positive multiple of the smallest real logarithm. Use the
adjacent pair at that endpoint and the real order on the whole flag.
Source: `02-flags.tex:409–424,449–505`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_preparedDependentGap_exponential (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i j, i < j → (i ∉ range F.freeNode ∨ j ∉ range F.freeNode) →
            c * Real.exp t ≤ P.referenceLog i t - P.referenceLog j t := by
  classical
  let adjacent i := preparedAdjacentExponential anchors A i hM
  let coefficients : Finset ℝ := insert 1 (Finset.univ.image (fun i : Fin m => (adjacent i).choose))
  have inhabited : coefficients.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let c := coefficients.min' inhabited
  have cPositive : 0 < c := by
    change 0 < coefficients.min' inhabited
    have hit := Finset.min'_mem coefficients inhabited
    rcases Finset.mem_insert.mp hit with unit | rest
    · rw [unit]
      exact one_pos
    · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp rest
      rw [← eq]
      exact (adjacent i).choose_spec.1
  obtain ⟨H₁, common₁, boundary⟩ := controlledFamily_preparedColumn_of_later anchors A hM
    (fun i => (adjacent i).choose_spec.2)
  obtain ⟨H₂, common₂, ordered⟩ := controlledFamily_preparedAllFloors anchors A hM one_pos
  refine ⟨c, cPositive, ⟨H₁.comparisons ++ H₂.comparisons⟩, common₁.append common₂, ?_⟩
  intro a t late ready β smooth bg P i j order dependent
  obtain ⟨r₁, r₂⟩ := (RateThreshold.ready_append H₁ H₂).mp ready
  have adjacentBound := boundary a t late r₁ β smooth bg
  have logOrder (l l' : Fin m) (le : l ≤ l') : P.referenceLog l' t ≤ P.referenceLog l t := by
    rcases le.lt_or_eq with less | eq
    · exact sub_nonneg.mp (zero_le_one.trans ((ordered a t late r₂ β smooth bg).2 l l' less).1)
    · rw [eq]
  have pay (l l' : Fin m) (next : l'.val = l.val + 1) (mark : l ∉ range F.freeNode ∨ l' ∉ range F.freeNode) :
      c * Real.exp t ≤ P.referenceLog l t - P.referenceLog l' t := by
    have own : (adjacent l).choose ∈ coefficients := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
    exact (mul_le_mul_of_nonneg_right (Finset.min'_le coefficients _ own) (Real.exp_pos _).le).trans
      (adjacentBound l l' next mark)
  have vals := Fin.lt_def.mp order
  rcases dependent with left | right
  · let mid : Fin m := ⟨i.val + 1, by have := j.isLt; omega⟩
    have le : mid ≤ j := Fin.le_def.mpr (by dsimp only [mid]; omega)
    have h := pay i mid rfl (Or.inl left)
    linarith only [h, logOrder mid j le]
  · let mid : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have le : i ≤ mid := Fin.le_def.mpr (by dsimp only [mid]; omega)
    have h := pay mid j (by dsimp only [mid]; omega) (Or.inr right)
    linarith only [h, logOrder i mid le]

/-- Uniform real leading comparisons for every dependent row of the
actual prepared flag. The positive leading coefficient and scale are
those of the retained flag, before the background is changed.
Source: `02-flags.tex:409–424`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedLeadingValues (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i c, LeadingChild F i c →
            F.coefficient i c * P.scale c t / 4 ≤ P.referenceLog i t := by
  apply controlledFamily_preparedColumn_of_later anchors A hM
    (p := fun i P t => ∀ c, LeadingChild F i c → F.coefficient i c * P.scale c t / 4 ≤ P.referenceLog i t)
  intro i
  by_cases free : i ∈ range F.freeNode
  · exact ⟨0, ⟨[]⟩, CommonFar.nil, fun a t late ready β smooth bg tail c child =>
      (child.1 free).elim⟩
  obtain ⟨c, strict, positive, previous⟩ := F.leading i free
  have child : LeadingChild F i c := ⟨free, strict, positive, previous⟩
  obtain ⟨floor, serve⟩ := dependentRow_of_referenceTailBounds child hM one_pos
  refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
  intro a t late ready β smooth bg P tail d other
  have same : c = d := by
    rcases lt_trichotomy c d with before | same | later
    · exact (positive.ne' (other.2.2.2 c before)).elim
    · exact same
    · exact (other.2.2.1.ne' (previous d later)).elim
  subst d
  have known := serve P t (path_started_at_forward A a i late) tail (bg i).1 (bg i).2
  linarith only [known.1.1, known.1.2.1]

/-- The actual adjacent gap either retains both free nodes, controls
both endpoint logarithms, or has a positive leading signed affine row.
Source: `02-flags.tex:409–424,426–505`. -/
def PreparedAdjacentGapScale (P : FreePath F) (i j : Fin m) (t : ℝ) : Prop :=
  let gap := P.referenceLog i t - P.referenceLog j t
  (i ∈ range F.freeNode ∧ j ∈ range F.freeNode) ∨
  (P.referenceLog i t ≤ 6 * gap ∧ P.referenceLog j t ≤ 6 * gap) ∨
  (i ∉ range F.freeNode ∧ j ∉ range F.freeNode ∧ ∃ c : Fin m,
    i < c ∧ 0 < F.coefficient i c - F.coefficient j c ∧
    (∀ l, l < c → F.coefficient i l - F.coefficient j l = 0) ∧
    (F.coefficient i c - F.coefficient j c) * P.scale c t / 4 ≤ gap)

private theorem preparedAdjacentGapScale (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (i : Fin m) {M : ℝ} (hM : 0 < M) :
    PreparedFromLater A i M fun P t => ∀ j : Fin m, j.val = i.val + 1 → PreparedAdjacentGapScale P i j t := by
  by_cases next : i.val + 1 < m
  swap
  · refine ⟨0, ⟨[]⟩, CommonFar.nil, ?_⟩
    intro a t late ready β smooth bg P tail j hj
    exact (next (hj ▸ j.isLt)).elim
  let j : Fin m := ⟨i.val + 1, next⟩
  have after : i < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
  have reduce {P : FreePath F} {t : ℝ} (bound : PreparedAdjacentGapScale P i j t) :
      ∀ l : Fin m, l.val = i.val + 1 → PreparedAdjacentGapScale P i l t := by
    intro l eq
    exact (Fin.ext eq : l = j).symm ▸ bound
  by_cases freeI : i ∈ range F.freeNode
  · by_cases freeJ : j ∈ range F.freeNode
    · exact ⟨0, ⟨[]⟩, CommonFar.nil, fun a t late ready β smooth bg tail =>
        reduce (Or.inl ⟨freeI, freeJ⟩)⟩
    · obtain ⟨l, rfl⟩ := freeI
      obtain ⟨floor, serve⟩ := freeBoundary_comparable_of_referenceTailBounds (l := l) (i := j) rfl freeJ hM one_pos
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late ready β smooth bg P suffix
      have rules := FreePath.withReferenceBackground_followsFreeRules (A.test a).path β smooth (A.free_rules a)
      have estimate := serve P rules t (path_started_at_forward A a (F.freeNode l) late) suffix bg
      exact reduce (Or.inr (Or.inl ⟨by linarith only [estimate.1, estimate.2.2.2.1],
        by linarith only [estimate.1, estimate.2.2.2.1]⟩))
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨c, strict, positive, earlier⟩ := F.leading i freeI
      have child : LeadingChild F i c := ⟨freeI, strict, positive, earlier⟩
      obtain ⟨floor, H, common, serve⟩ :=
        controlledFamily_preparedSaturatedBoundaryComparable anchors A rfl child freeJ hM one_pos
      refine ⟨floor, H, common, ?_⟩
      intro a t late ready β smooth bg P suffix
      have estimate := serve a t late ready β smooth (bg i).1 (bg i).2 suffix
      exact reduce (Or.inr (Or.inl ⟨estimate.2.2.2.2.2.2,
        by linarith only [estimate.1, estimate.2.2.2.2.2.2]⟩))
    · obtain ⟨c, later, positive, earlier, _⟩ :=
        FlagSequence.dependentGapLeading anchors.flag after freeI freeJ
      obtain ⟨floor, serve⟩ := dependentGap_of_referenceTailBounds freeI freeJ later positive earlier
        (show 0 < 2 * M by positivity) one_pos
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late ready β smooth bg P suffix
      have bgGap : |β t i - β t j| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).1 (bg j).1)).trans_eq (by ring)
      have bgRate : |deriv (fun u => β u i) t - deriv (fun u => β u j) t| ≤ 2 * M :=
        ((abs_sub _ _).trans (add_le_add (bg i).2 (bg j).2)).trans_eq (by ring)
      have estimate := serve P t (path_started_at_forward A a i late) suffix bgGap bgRate
      refine reduce (Or.inr (Or.inr ⟨freeI, freeJ, c, later, positive, earlier, ?_⟩))
      linarith only [estimate.1.1, estimate.1.2.1]

/-- One original numerical threshold supplies the real scale data
for every adjacent actual gap. Source: `02-flags.tex:409–424,426–505`;
`04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedAdjacentGapScales (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i j, j.val = i.val + 1 → PreparedAdjacentGapScale P i j t :=
  controlledFamily_preparedColumn_of_later anchors A hM (fun i => preparedAdjacentGapScale anchors A i hM)

/-- The exceptional-rate source of a native adjacent pair is its
dependent leading child, its two retained free nodes, or its marked
free boundary tower. Source: `02-flags.tex:289–336,793–835`. -/
def PreparedExceptionalRateSource (P : FreePath F) (i j : Fin m) (t : ℝ) : Prop :=
  (i ∉ range F.freeNode ∧ ∃ c : Fin m, j ≤ c ∧ LeadingChild F i c ∧
    P.rate i t ≤ 3 * F.coefficient i c * (P.scale c t * P.rate c t) / 2) ∨
  (i ∈ range F.freeNode ∧ j ∈ range F.freeNode) ∨
  (∃ x₀ : ℝ, P.uncappedAnchor i = some x₀ ∧ 0 < x₀ ∧
    x₀ * Real.exp (t - P.anchor) ≤ P.rate i t ∧
      P.rate i t ≤ 2 * Real.exp (P.referenceLog j t / 2) + x₀ * Real.exp (t - P.anchor))

private theorem preparedExceptionalRateSource (A : ControlledPacketTests F b R ι)
    (i : Fin m) {M : ℝ} (hM : 0 < M) :
    PreparedFromLater A i M fun P t => ∀ j : Fin m, j.val = i.val + 1 → PreparedExceptionalRateSource P i j t := by
  by_cases next : i.val + 1 < m
  swap
  · refine ⟨0, ⟨[]⟩, CommonFar.nil, ?_⟩
    intro a t late ready β smooth bg P tail j hj
    exact (next (hj ▸ j.isLt)).elim
  let j : Fin m := ⟨i.val + 1, next⟩
  have reduce {P : FreePath F} {t : ℝ} (source : PreparedExceptionalRateSource P i j t) :
      ∀ l : Fin m, l.val = i.val + 1 → PreparedExceptionalRateSource P i l t := by
    intro l eq
    exact (Fin.ext eq : l = j).symm ▸ source
  by_cases freeI : i ∈ range F.freeNode
  · by_cases freeJ : j ∈ range F.freeNode
    · exact ⟨0, ⟨[]⟩, CommonFar.nil, fun a t late ready β smooth bg tail =>
        reduce (Or.inr (Or.inl ⟨freeI, freeJ⟩))⟩
    · obtain ⟨l, rfl⟩ := freeI
      obtain ⟨floor, serve⟩ := controlledFamily_freeBoundary_markedRateBounds A
        (l := l) (i := j) rfl freeJ hM
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
      intro a t late ready β smooth bg P suffix
      exact reduce (Or.inr (Or.inr (serve a t late β smooth bg suffix).2.2))
  · obtain ⟨c, later, positive, previous⟩ := F.leading i freeI
    have child : LeadingChild F i c := ⟨freeI, later, positive, previous⟩
    have jBefore : j ≤ c := Fin.le_def.mpr (by have := Fin.lt_def.mp later; dsimp only [j]; omega)
    obtain ⟨floor, serve⟩ := dependentRow_of_referenceTailBounds child hM one_pos
    refine ⟨floor, ⟨[]⟩, CommonFar.nil, ?_⟩
    intro a t late ready β smooth bg P suffix
    have estimate := serve P t (path_started_at_forward A a i late) suffix (bg i).1 (bg i).2
    exact reduce (Or.inl ⟨freeI, c, jBefore, child, estimate.2.2.2⟩)

/-- One numerical threshold on the original tests gives the actual
exceptional-rate source at every successive pair.
Source: `02-flags.tex:289–336,409–467,793–835`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_preparedExceptionalRateSources (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) {M : ℝ} (hM : 0 < M) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          let P := FreePath.withReferenceBackground (A.test a).path β smooth
          ∀ i j, j.val = i.val + 1 → PreparedExceptionalRateSource P i j t :=
  controlledFamily_preparedColumn_of_later anchors A hM (fun i => preparedExceptionalRateSource A i hM)

#print axioms controlledFamily_preparedExceptionalRateSources
#print axioms controlledFamily_preparedAdjacentGapScales
#print axioms controlledFamily_preparedLeadingValues
#print axioms controlledFamily_preparedDependentGap_exponential
#print axioms controlledFamily_preparedReferenceFloor
#print axioms controlledFamily_preparedAllFloors
#print axioms controlledFamily_preparedRealDivergence
#print axioms controlledFamily_preparedRelativeSpeed
#print axioms controlledFamily_preparedGapLower

end Hilbert16.CleanRoom
