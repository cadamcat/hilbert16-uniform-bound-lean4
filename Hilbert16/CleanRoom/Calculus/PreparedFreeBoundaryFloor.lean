import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedBoundaryChainSpeed
import Hilbert16.CleanRoom.Calculus.PreparedBoundaryPolylog
import Hilbert16.CleanRoom.Calculus.PreparedFreeRealRate
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerRule
import Hilbert16.CleanRoom.Calculus.PreparedLeadingLower
import Hilbert16.CleanRoom.Calculus.PreparedRealLowerRate
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
/-! # Numerical real bounds across a prepared free-to-dependent boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open scoped ContDiff

variable {m k : ℕ} {F : FlagSignature m k}

private theorem ReferenceTailBounds.restrict {P : FreePath F} {d i : Fin m} {t u v : ℝ}
    (bounds : ReferenceTailBounds P d t u) (index : d ≤ i) (floor : v ≤ u) :
    ReferenceTailBounds P i t v := by
  refine ⟨fun l hl => ?_, fun l j hl hj => ?_⟩
  · have old := bounds.1 l (index.trans_lt hl)
    exact ⟨floor.trans old.1, floor.trans old.2⟩
  · have old := bounds.2 l j (index.trans_lt hl) hj
    exact ⟨floor.trans old.1, floor.trans old.2⟩

private def dependentRowUpperConstant (F : FlagSignature m k) : ℝ :=
  1 + ∑ i, ∑ j, 3 * |F.coefficient i j| / 2

private theorem dependentRowUpperConstant_leading (i j : Fin m) :
    3 * F.coefficient i j / 2 ≤ dependentRowUpperConstant F := by
  have nonneg (a b : Fin m) : 0 ≤ 3 * |F.coefficient a b| / 2 := by positivity
  calc
    _ ≤ 3 * |F.coefficient i j| / 2 := by linarith [le_abs_self (F.coefficient i j)]
    _ ≤ ∑ l, 3 * |F.coefficient i l| / 2 := Finset.single_le_sum (fun l _ => nonneg i l) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ l, 3 * |F.coefficient a l| / 2 :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun l _ => nonneg a l) (Finset.mem_univ i)
    _ ≤ dependentRowUpperConstant F := by unfold dependentRowUpperConstant; linarith

private theorem allReferenceRowsBounds {M : ℝ} (hM : 0 < M) :
    ∃ floor : ℝ, 1 ≤ floor ∧ ∀ (P : FreePath F) (t : ℝ) (d : Fin m),
      P.start < t → ReferenceTailBounds P d t floor →
      (∀ j, |P.referenceBackground t j| ≤ M ∧ |deriv (fun u => P.referenceBackground u j) t| ≤ M) →
      ∀ i c, d < i → LeadingChild F i c →
        (F.coefficient i c * P.scale c t / 2 ≤ P.referenceLog i t ∧
          F.coefficient i c * (P.scale c t * P.rate c t) / 2 ≤ P.rate i t) ∧
          (P.referenceLog i t ≤ dependentRowUpperConstant F * P.scale c t ∧
            P.rate i t ≤ dependentRowUpperConstant F * (P.scale c t * P.rate c t)) := by
  classical
  let row (i c : Fin m) (child : LeadingChild F i c) := dependentRow_of_referenceTailBounds child hM one_pos
  let localFloor (i c : Fin m) : ℝ := if child : LeadingChild F i c then (row i c child).choose else 1
  let floor := 1 + ∑ i, ∑ c, max (localFloor i c) 0
  have nonneg (i : Fin m) : 0 ≤ ∑ c, max (localFloor i c) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  have big : 1 ≤ floor := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nonneg i)
  refine ⟨floor, big, ?_⟩
  intro P t d start ready bg i c after child
  have dominates : (row i c child).choose ≤ floor := calc
    _ = localFloor i c := (dif_pos child).symm
    _ ≤ max (localFloor i c) 0 := le_max_left _ _
    _ ≤ ∑ l, max (localFloor i l) 0 := Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ c)
    _ ≤ ∑ j, ∑ l, max (localFloor j l) 0 := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
    _ ≤ floor := by dsimp only [floor]; linarith
  have upper := (row i c child).choose_spec P t start (ready.restrict after.le dominates) (bg i).1 (bg i).2
  have mass := dependentRowUpperConstant_leading (F := F) i c
  have rate : 0 ≤ P.rate c t := zero_le_one.trans (big.trans (ready.1 c (after.trans child.2.1)).2)
  have hz : 0 ≤ P.scale c t := (Real.exp_pos _).le
  refine ⟨⟨upper.1.2.1, upper.2.2.1⟩, upper.1.2.2.trans ?_, upper.2.2.2.trans ?_⟩
  · have bound := mul_le_mul_of_nonneg_right mass hz
    linarith only [bound]
  · have bound := mul_le_mul_of_nonneg_right mass (mul_nonneg hz rate)
    linarith only [bound]

private theorem leadingChain_backwards {length : ℕ} (nonzero : 0 < length)
    (chain : Fin (length + 1) → Fin m) {e i c : Fin m} (head : chain 0 = i) (tail : chain (Fin.last length) = c)
    (order : e < i) (links : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) :
    ∃ backwards : ℕ → Fin m,
      backwards (length - 1) = i ∧ LeadingChild F (backwards 0) c ∧
      (∀ p < length - 1, LeadingChild F (backwards (p + 1)) (backwards p)) ∧
      (∀ p, e < backwards p) ∧ e < c := by
  let backwards (p : ℕ) := chain ⟨length - 1 - p, by omega⟩
  have later (a : ℕ) (bound : a ≤ length) : e < chain ⟨a, by omega⟩ := by
    induction a with
    | zero => exact head.symm ▸ order
    | succ a ih =>
      exact (ih (by omega)).trans (links ⟨a, by omega⟩).2.1
  have root : backwards (length - 1) = i := by
    calc
      backwards (length - 1) = chain 0 := congrArg chain (Fin.ext (by simp))
      _ = i := head
  have first : LeadingChild F (backwards 0) c := by
    have h := links ⟨length - 1, by omega⟩
    have endEq : (Fin.succ ⟨length - 1, by omega⟩ : Fin (length + 1)) = Fin.last length :=
      Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega)
    rw [endEq, tail] at h
    exact h
  have next (p : ℕ) (bound : p < length - 1) : LeadingChild F (backwards (p + 1)) (backwards p) := by
    have h := links ⟨length - 1 - (p + 1), by omega⟩
    have nextEq : (Fin.succ ⟨length - 1 - (p + 1), by omega⟩ : Fin (length + 1)) =
        ⟨length - 1 - p, by omega⟩ := Fin.ext (by dsimp only [Fin.succ]; omega)
    rw [nextEq] at h
    exact h
  have bound (p : ℕ) : e < backwards p := later (length - 1 - p) (by omega)
  exact ⟨backwards, root, first, next, bound, (bound 0).trans first.2.1⟩

/-- The actual free-to-dependent boundary has any prescribed real
logarithmic gap and speed gap once the later reference suffix is
sufficiently large. The terminal free scale chooses the tower and the
upper estimates of all dependent links use the same coefficient constant.
Source: `02-flags.tex:289–336,409–424,449–467`; `04-calculus.tex:46–57,795–812`. -/
theorem freeBoundary_comparable_of_referenceTailBounds {l : Fin k} {i : Fin m}
    (next : i.val = (F.freeNode l).val + 1) (dep : i ∉ range F.freeNode) {M T : ℝ}
    (hM : 0 < M) (hT : 0 < T) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (rules : FollowsFreeRules P) (t : ℝ), P.start < t →
      ReferenceTailBounds P (F.freeNode l) t floor →
      (∀ j, |P.referenceBackground t j| ≤ M ∧ |deriv (fun u => P.referenceBackground u j) t| ≤ M) →
      let gap := P.referenceLog (F.freeNode l) t - P.referenceLog i t
      let speed := P.rate (F.freeNode l) t - P.rate i t
      T ≤ gap ∧ T ≤ speed ∧ gap ≤ speed ∧
        P.referenceLog (F.freeNode l) t / 2 ≤ gap ∧
        ∃ c : Fin k, F.freeNode l < F.freeNode c ∧ P.scale (F.freeNode c) t ^ 2 / 2 ≤ gap := by
  obtain ⟨rowFloor, _, rows⟩ := allReferenceRowsBounds (F := F) hM
  let C := dependentRowUpperConstant F
  have hC : 0 ≤ C := by dsimp only [C, dependentRowUpperConstant]; positivity
  let scaleFloor := max 1 (max (4 * C) (2 * T))
  have scalePositive : 0 < scaleFloor := zero_lt_one.trans_le (le_max_left _ _)
  let floor := max rowFloor (max 1 (Real.log scaleFloor))
  refine ⟨floor, ?_⟩
  intro P rules t started ready bg
  obtain ⟨length, chain, terminal, x, nonzero, head, last, links, hx, valueRate⟩ :=
    FreePath.boundaryTower_of_followsFreeRules P rules next dep
  have order : F.freeNode l < i := Fin.lt_def.mpr (by omega)
  obtain ⟨backwards, root, first, follows, later, terminalLater⟩ :=
    leadingChain_backwards nonzero chain head last order links
  let d := length - 1
  let z := P.scale (F.freeNode terminal) t
  let v := P.rate (F.freeNode terminal) t
  let f := fun j => P.referenceLog (backwards j) t
  let s := fun j => P.rate (backwards j) t
  have terminalReady := ready.1 _ terminalLater
  have logReady : Real.log scaleFloor ≤ P.referenceLog (F.freeNode terminal) t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans terminalReady.1)
  have scale : scaleFloor ≤ z := by
    change scaleFloor ≤ Real.exp (P.referenceLog (F.freeNode terminal) t)
    rw [← Real.exp_log scalePositive]
    exact Real.exp_le_exp.mpr logReady
  have zOne : 1 ≤ z := (le_max_left _ _).trans scale
  have vOne : 1 ≤ v := (le_max_left _ _).trans ((le_max_right _ _).trans terminalReady.2)
  have zLarge : 4 * C ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans scale)
  have zSquare : z ≤ z ^ 2 := by
    nlinarith only [mul_nonneg (zero_le_one.trans zOne) (sub_nonneg.mpr zOne)]
  have target : T ≤ z ^ 2 / 2 := by
    have small : 2 * T ≤ z := (le_max_right _ _).trans ((le_max_right _ _).trans scale)
    linarith only [small, zSquare]
  have upper := rows P t (F.freeNode l) started (ready.restrict le_rfl (le_max_left _ _)) bg
  have firstRow := (upper _ _ (later 0) first).2
  have step (j : ℕ) (hj : j < d) : f (j + 1) ≤ C * Real.exp (f j) ∧
      s (j + 1) ≤ C * Real.exp (f j) * s j := by
    have upperRow := (upper _ _ (later (j + 1)) (follows j hj)).2
    exact ⟨upperRow.1, upperRow.2.trans_eq (by dsimp only [C, f, s, FreePath.scale]; ring)⟩
  have rateNonneg (j : ℕ) (_ : j ≤ d) : 0 ≤ s j :=
    (zero_le_one.trans ((le_max_left _ _).trans (le_max_right rowFloor _))).trans (ready.1 _ (later j)).2
  have xNonneg : 0 ≤ x * Real.exp (t - P.anchor) := mul_nonneg hx.le (Real.exp_pos _).le
  have rateFirst : s 0 ≤ C * z * v := firstRow.2.trans_eq (by dsimp only [C, z, v]; ring)
  have lower := freeBoundaryTower_gap_lower hC zLarge zOne vOne target xNonneg d f s firstRow.1
    rateFirst rateNonneg step
  have dominated := freeBoundaryTower_dominates_chain hC zLarge zOne vOne d f s
    firstRow.1 rateFirst rateNonneg step
  obtain ⟨yOne, derivLarge⟩ := freeBoundaryTower_height_le_deriv zOne vOne d
  have logNonnegative : 0 ≤ f d :=
    (zero_le_one.trans ((le_max_left _ _).trans (le_max_right rowFloor _))).trans (ready.1 _ (later d)).1
  have lowerRate := freeBoundary_gap_le_rate (x := x * Real.exp (t - P.anchor)) yOne derivLarge
    logNonnegative dominated.2.1
  have leading := (freeBoundaryTower_gap_lower hC zLarge zOne vOne
    (le_refl (z ^ 2 / 2)) xNonneg d f s firstRow.1 rateFirst rateNonneg step).1
  change T ≤ P.referenceLog (F.freeNode l) t - P.referenceLog i t ∧
    T ≤ P.rate (F.freeNode l) t - P.rate i t ∧
    P.referenceLog (F.freeNode l) t - P.referenceLog i t ≤ P.rate (F.freeNode l) t - P.rate i t ∧
    P.referenceLog (F.freeNode l) t / 2 ≤ P.referenceLog (F.freeNode l) t - P.referenceLog i t ∧
    ∃ c : Fin k, F.freeNode l < F.freeNode c ∧
      P.scale (F.freeNode c) t ^ 2 / 2 ≤ P.referenceLog (F.freeNode l) t - P.referenceLog i t
  rw [(valueRate t started).1, (valueRate t started).2]
  refine ⟨?_, ?_, ?_, ?_, terminal, terminalLater, ?_⟩
  · simpa only [f, d, root] using lower.1
  · simpa only [s, d, root] using lower.2
  · simpa only [f, s, d, root] using lowerRate
  · let Y := (Real.exp^[d]) (z ^ 2)
    have Yone : 1 ≤ Y := yOne
    have grow : Y ≤ Y ^ 2 := by
      nlinarith only [mul_nonneg (zero_le_one.trans Yone) (sub_nonneg.mpr Yone)]
    have low : f d ≤ Y / 2 := dominated.1
    have estimate : (Y ^ 2 + x * Real.exp (t - P.anchor)) / 2 ≤
        Y ^ 2 + x * Real.exp (t - P.anchor) - f d := by
      linarith only [low, grow, xNonneg]
    simpa only [Y, f, d, root] using estimate
  · simpa only [f, d, root, z] using leading

/-- The gap and speed floors also retain the leading terminal scale
of the free boundary. Source: `02-flags.tex:327–336,449–467`. -/
theorem freeBoundary_leading_of_referenceTailBounds {l : Fin k} {i : Fin m}
    (next : i.val = (F.freeNode l).val + 1) (dep : i ∉ range F.freeNode) {M T : ℝ}
    (hM : 0 < M) (hT : 0 < T) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (rules : FollowsFreeRules P) (t : ℝ), P.start < t →
      ReferenceTailBounds P (F.freeNode l) t floor →
      (∀ j, |P.referenceBackground t j| ≤ M ∧ |deriv (fun u => P.referenceBackground u j) t| ≤ M) →
      let gap := P.referenceLog (F.freeNode l) t - P.referenceLog i t
      let speed := P.rate (F.freeNode l) t - P.rate i t
      T ≤ gap ∧ T ≤ speed ∧ gap ≤ speed ∧
        ∃ c : Fin k, F.freeNode l < F.freeNode c ∧ P.scale (F.freeNode c) t ^ 2 / 2 ≤ gap := by
  obtain ⟨floor, serve⟩ := freeBoundary_comparable_of_referenceTailBounds next dep hM hT
  refine ⟨floor, fun P rules t past tail bg => ?_⟩
  have estimates := serve P rules t past tail bg
  exact ⟨estimates.1, estimates.2.1, estimates.2.2.1, estimates.2.2.2.2⟩

/-- The gap and speed floors are read from the same boundary
tower. Source: `02-flags.tex:327–336,449–467`. -/
theorem freeBoundary_rateLower_of_referenceTailBounds {l : Fin k} {i : Fin m}
    (next : i.val = (F.freeNode l).val + 1) (dep : i ∉ range F.freeNode) {M T : ℝ}
    (hM : 0 < M) (hT : 0 < T) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (rules : FollowsFreeRules P) (t : ℝ), P.start < t →
      ReferenceTailBounds P (F.freeNode l) t floor →
      (∀ j, |P.referenceBackground t j| ≤ M ∧ |deriv (fun u => P.referenceBackground u j) t| ≤ M) →
      let gap := P.referenceLog (F.freeNode l) t - P.referenceLog i t
      let speed := P.rate (F.freeNode l) t - P.rate i t
      T ≤ gap ∧ T ≤ speed ∧ gap ≤ speed := by
  obtain ⟨floor, serve⟩ := freeBoundary_leading_of_referenceTailBounds next dep hM hT
  refine ⟨floor, fun P rules t past tail bg => ?_⟩
  have estimates := serve P rules t past tail bg
  exact ⟨estimates.1, estimates.2.1, estimates.2.2.1⟩

/-- The positive lower floors of the free boundary pass to the actual
gap and its actual derivative. Source: `02-flags.tex:327–336,449–467`. -/
theorem freeBoundary_of_referenceTailBounds {l : Fin k} {i : Fin m}
    (next : i.val = (F.freeNode l).val + 1) (dep : i ∉ range F.freeNode) {M T : ℝ}
    (hM : 0 < M) (hT : 0 < T) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (rules : FollowsFreeRules P) (t : ℝ), P.start < t →
      ReferenceTailBounds P (F.freeNode l) t floor →
      (∀ j, |P.referenceBackground t j| ≤ M ∧ |deriv (fun u => P.referenceBackground u j) t| ≤ M) →
      T ≤ P.referenceLog (F.freeNode l) t - P.referenceLog i t ∧
        T ≤ P.rate (F.freeNode l) t - P.rate i t := by
  obtain ⟨floor, rates⟩ := freeBoundary_rateLower_of_referenceTailBounds next dep hM hT
  exact ⟨floor, fun P rules t past tail bg =>
    ⟨(rates P rules t past tail bg).1, (rates P rules t past tail bg).2.1⟩⟩

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The adjacent free boundary has uniform relative and polylogarithmic speed bounds on the
actual prepared real path. The original family's retained free clock
pays the terminal polylog bound before the backgrounds are chosen.
Source: `02-flags.tex:289–336,380–385,449–467`;
`04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_freeBoundary_markedRateBounds (A : ControlledPacketTests F b R ι)
    {l : Fin k} {i : Fin m} (next : i.val = (F.freeNode l).val + 1)
    (dep : i ∉ range F.freeNode) {M : ℝ} (hM : 0 < M) :
    ∃ floor : ℝ, ∀ a t, (A.test a).workingAnchor - R.backstep < t →
      ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        (∀ j, |β t j| ≤ M ∧ |deriv (fun u => β u j) t| ≤ M) →
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        ReferenceTailBounds P (F.freeNode l) t floor →
        let gap := P.referenceLog (F.freeNode l) t - P.referenceLog i t
        let speed := P.rate (F.freeNode l) t - P.rate i t
        speed / gap ≤ 4 * P.rate i t ∧
          speed ≤ (8 * A.commonBound + 1) * gap * (1 + Real.log gap) ^ (A.polylogBound + 1 + m) ∧
          ∃ x₀ : ℝ, P.uncappedAnchor (F.freeNode l) = some x₀ ∧ 0 < x₀ ∧
            x₀ * Real.exp (t - P.anchor) ≤ P.rate (F.freeNode l) t ∧
            P.rate (F.freeNode l) t ≤ 2 * Real.exp (P.referenceLog i t / 2) + x₀ * Real.exp (t - P.anchor) := by
  obtain ⟨rowFloor, _, rows⟩ := allReferenceRowsBounds (F := F) hM
  obtain ⟨c, cPos, coefficient⟩ := leadingCoefficient_commonLower F
  let C := dependentRowUpperConstant F
  have Cnonneg : 0 ≤ C := by dsimp only [C, dependentRowUpperConstant]; positivity
  obtain ⟨terminalFloor, relative⟩ :=
    freeBoundary_rateBounds_of_leadingChain cPos Cnonneg A.commonBound_positive A.polylogBound
  let baseFloor := max terminalFloor (Real.log (1 + 4 * C))
  let floor := max rowFloor (max baseFloor (max 1 (2 * Real.log (8 / c))))
  refine ⟨floor, ?_⟩
  intro a t late β smooth bg P tail
  let T := A.test a
  have inRay (j : Fin m) : (T.geometry.room true j).start < t :=
    ((T.geometry.common_start true j).trans T.geometry_backstep).trans_lt late
  have started : P.start < t := T.geometry.path_start.trans_lt
    ((T.geometry.common_start true i) ▸ inRay i)
  have rules := FreePath.withReferenceBackground_followsFreeRules T.path β smooth (A.free_rules a)
  obtain ⟨length, chain, terminal, x₀, lengthPositive, head, last, links, hx, mark, valueRate⟩ :=
    FreePath.boundaryTower_with_anchor_of_followsFreeRules P rules next dep
  have ordered : F.freeNode l < i := Fin.lt_def.mpr (by omega)
  obtain ⟨backwards, root, first, follows, later, terminalLater⟩ :=
    leadingChain_backwards lengthPositive chain head last ordered links
  let d := length - 1
  let u := P.referenceLog (F.freeNode terminal) t
  let v := P.rate (F.freeNode terminal) t
  let f (j : ℕ) := P.referenceLog (backwards j) t
  let s (j : ℕ) := P.rate (backwards j) t
  let x := x₀ * Real.exp (t - P.anchor)
  have terminalMin : max 1 (2 * Real.log (8 / c)) ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
  have one : 1 ≤ floor := (le_max_left _ _).trans terminalMin
  have terminalReady : baseFloor ≤ u :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (tail.1 _ terminalLater).1
  have numeric : terminalFloor ≤ u := (le_max_left _ _).trans terminalReady
  have uOne : 1 ≤ u := one.trans (tail.1 _ terminalLater).1
  have vOne : 1 ≤ v := one.trans (tail.1 _ terminalLater).2
  have vBound : v ≤ A.commonBound * u * (1 + Real.log u) ^ A.polylogBound := by
    have same : P.referenceLog (F.freeNode terminal) = T.path.referenceLog (F.freeNode terminal) :=
      FreePath.withReferenceBackground_log_eq T.path β smooth (mem_range_self terminal)
    have sameSpeed : P.rate (F.freeNode terminal) = T.path.rate (F.freeNode terminal) :=
      congrArg deriv same
    have original := (T.geometry.real_rate_bounds true i (F.freeNode terminal) t (inRay i)).2
    have oldRate : v ≤ T.geometry.constant * u * (1 + Real.log u) ^ T.geometry.polylogPower := by
      change P.rate (F.freeNode terminal) t ≤ T.geometry.constant * P.referenceLog (F.freeNode terminal) t *
        (1 + Real.log (P.referenceLog (F.freeNode terminal) t)) ^ T.geometry.polylogPower
      rw [same, sameSpeed]
      exact original
    have base : 1 ≤ 1 + Real.log u := by linarith only [Real.log_nonneg uOne]
    exact oldRate.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (A.geometry_bound a) (zero_le_one.trans uOne))
      (pow_le_pow_right₀ base (A.polylog_bound a))
      (pow_nonneg (zero_le_one.trans base) _)
      (mul_nonneg A.commonBound_positive.le (zero_le_one.trans uOne)))
  have ready (j : ℕ) (_ : j ≤ d) : max 1 (2 * Real.log (8 / c)) ≤ f j ∧ 1 ≤ s j :=
    ⟨terminalMin.trans (tail.1 _ (later j)).1, one.trans (tail.1 _ (later j)).2⟩
  have bounds (j k : Fin m) (after : F.freeNode l < j) (child : LeadingChild F j k) :
      (c * P.scale k t ≤ P.referenceLog j t ∧ P.referenceLog j t ≤ C * P.scale k t) ∧
        (c * (P.scale k t * P.rate k t) ≤ P.rate j t ∧
          P.rate j t ≤ C * (P.scale k t * P.rate k t)) := by
    have row := rows P t (F.freeNode l) started (tail.restrict le_rfl (le_max_left _ _)) bg j k after child
    have cLe := coefficient _ _ child.2.2.1
    have scaleNonneg : 0 ≤ P.scale k t := (Real.exp_pos _).le
    have rateNonneg : 0 ≤ P.rate k t :=
      (zero_le_one.trans one).trans (tail.1 k (after.trans child.2.1)).2
    have lowerValue := mul_le_mul_of_nonneg_right cLe scaleNonneg
    have lowerRate := mul_le_mul_of_nonneg_right cLe (mul_nonneg scaleNonneg rateNonneg)
    exact ⟨⟨by linarith only [lowerValue, row.1.1], row.2.1⟩,
      ⟨by linarith only [lowerRate, row.1.2], row.2.2⟩⟩
  have headRow := bounds _ _ (later 0) first
  have headSpeed : c * (Real.exp u * v) ≤ s 0 ∧ s 0 ≤ C * Real.exp u * v :=
    ⟨headRow.2.1, headRow.2.2.trans_eq (by dsimp only [u, v, FreePath.scale]; ring)⟩
  have step (j : ℕ) (hj : j < d) :
      (c * Real.exp (f j) ≤ f (j + 1) ∧ f (j + 1) ≤ C * Real.exp (f j)) ∧
        (c * (Real.exp (f j) * s j) ≤ s (j + 1) ∧ s (j + 1) ≤ C * Real.exp (f j) * s j) := by
    have row := bounds _ _ (later (j + 1)) (follows j hj)
    exact ⟨row.1, ⟨row.2.1, row.2.2.trans_eq (by dsimp only [f, s, FreePath.scale]; ring)⟩⟩
  have nonnegative : 0 ≤ x := mul_nonneg hx.le (Real.exp_pos _).le
  have estimate := relative u v x numeric vOne nonnegative vBound d f s ready headRow.1 headSpeed step
  let Y := (Real.exp^[d]) (Real.exp u ^ 2)
  let W := freeBoundaryTowerDerivative (Real.exp u) v d
  let g := Y ^ 2 + x - f d
  let rate := 2 * Y * W + x - s d
  have scaleLarge : 4 * C ≤ Real.exp u := by
    have := Real.exp_le_exp.mpr ((le_max_right terminalFloor _).trans terminalReady)
    rw [Real.exp_log (show 0 < 1 + 4 * C by positivity)] at this
    linarith only [this]
  have domination := freeBoundaryTower_dominates_chain Cnonneg scaleLarge
    (Real.one_le_exp (zero_le_one.trans uOne)) vOne d f s headRow.1.2 headSpeed.2
    (fun j hj => zero_le_one.trans (ready j hj).2)
    (fun j hj => ⟨(step j hj).1.2, (step j hj).2.2⟩)
  obtain ⟨yLarge, towerSpeed⟩ :=
    freeBoundaryTower_polylog_speed uOne A.commonBound_positive.le A.polylogBound d vBound
  have upper := freeBoundary_gap_polylog_speed (A.polylogBound + 1 + d) yLarge nonnegative domination.1
    (zero_le_one.trans (ready d le_rfl).2) (show 0 ≤ 2 * A.commonBound by positivity [A.commonBound_positive])
    towerSpeed
  have lengthBounds (j : ℕ) (bounded : j ≤ length) :
      j ≤ (chain ⟨j, by omega⟩).val := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have strict := Fin.lt_def.mp (links ⟨j, by omega⟩).2.1
      have prior := ih (by omega)
      exact prior.trans_lt strict
  have dLe : d ≤ m := by
    have prior : length ≤ (chain (Fin.last length)).val := lengthBounds length le_rfl
    have lt := (chain (Fin.last length)).isLt
    change d ≤ m
    omega
  have gOne : 1 ≤ g := by
    change 2 ≤ Y at yLarge
    have yNonnegative := zero_le_two.trans yLarge
    have fBound : f d ≤ Y / 2 := domination.1
    dsimp only [g]
    nlinarith only [mul_nonneg yNonnegative (sub_nonneg.mpr yLarge), yLarge, nonnegative, fBound]
  have logOne : 1 ≤ 1 + Real.log g := by linarith only [Real.log_nonneg gOne]
  have exponent : A.polylogBound + 1 + d ≤ A.polylogBound + 1 + m := by omega
  have widened := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logOne exponent)
    (show 0 ≤ (4 * (2 * A.commonBound) + 1) * g by
      exact mul_nonneg (by positivity [A.commonBound_positive]) (zero_le_one.trans gOne))
  have combined : rate / g ≤ 4 * s d ∧
      rate ≤ (8 * A.commonBound + 1) * g * (1 + Real.log g) ^ (A.polylogBound + 1 + m) :=
    ⟨estimate.1, (upper.trans widened).trans_eq (by ring)⟩
  have values := valueRate t started
  have towerShape : P.rate (F.freeNode l) t = 2 * Y * W + x := values.2
  have realGap : P.referenceLog (F.freeNode l) t - P.referenceLog i t = g := by
    change P.referenceLog (F.freeNode l) t - P.referenceLog i t = Y ^ 2 + x - f d
    rw [show P.referenceLog (F.freeNode l) t = Y ^ 2 + x from values.1]
    simp only [f, root, d]
  have realRate : P.rate (F.freeNode l) t - P.rate i t = rate := by
    rw [towerShape]
    simp only [rate, s, root, d]
  have relativeBound := combined.1
  have upperBound := combined.2
  have markLower : x ≤ P.rate (F.freeNode l) t := by
    obtain ⟨atLeastOne, derivative⟩ := freeBoundaryTower_height_le_deriv
      (Real.one_le_exp (zero_le_one.trans uOne)) vOne d
    have yNonnegative : 0 ≤ Y := zero_le_one.trans atLeastOne
    have wNonnegative : 0 ≤ W := yNonnegative.trans derivative
    rw [towerShape]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) wNonnegative)
  have markUpper : P.rate (F.freeNode l) t ≤ 2 * Real.exp (P.referenceLog i t / 2) + x := by
    rw [towerShape]
    exact add_le_add (by simpa only [f, d, root] using estimate.2) le_rfl
  refine ⟨?_, ?_, x₀, mark, hx, markLower, markUpper⟩
  · rw [realGap, realRate]
    simpa only [s, d, root] using relativeBound
  · rwa [realGap, realRate]

/-- The free boundary retains its relative and polylogarithmic speed
bounds. Source: `02-flags.tex:289–336,380–385,449–467`. -/
theorem controlledFamily_freeBoundary_rateBounds (A : ControlledPacketTests F b R ι)
    {l : Fin k} {i : Fin m} (next : i.val = (F.freeNode l).val + 1)
    (dep : i ∉ range F.freeNode) {M : ℝ} (hM : 0 < M) :
    ∃ floor : ℝ, ∀ a t, (A.test a).workingAnchor - R.backstep < t →
      ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        (∀ j, |β t j| ≤ M ∧ |deriv (fun u => β u j) t| ≤ M) →
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        ReferenceTailBounds P (F.freeNode l) t floor →
        let gap := P.referenceLog (F.freeNode l) t - P.referenceLog i t
        let speed := P.rate (F.freeNode l) t - P.rate i t
        speed / gap ≤ 4 * P.rate i t ∧
          speed ≤ (8 * A.commonBound + 1) * gap * (1 + Real.log gap) ^ (A.polylogBound + 1 + m) := by
  obtain ⟨floor, serve⟩ := controlledFamily_freeBoundary_markedRateBounds A next dep hM
  refine ⟨floor, fun a t forward β smooth bg bounds => ?_⟩
  have estimate := serve a t forward β smooth bg bounds
  exact ⟨estimate.1, estimate.2.1⟩

/-- The adjacent free boundary has a uniform relative speed on the
actual prepared real path. The original family's retained free clock
pays the terminal polylog bound before the backgrounds are chosen.
Source: `02-flags.tex:289–336,380–385,449–467`;
`04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_freeBoundary_relativeSpeed (A : ControlledPacketTests F b R ι)
    {l : Fin k} {i : Fin m} (next : i.val = (F.freeNode l).val + 1)
    (dep : i ∉ range F.freeNode) {M : ℝ} (hM : 0 < M) :
    ∃ floor : ℝ, ∀ a t, (A.test a).workingAnchor - R.backstep < t →
      ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
        (∀ j, |β t j| ≤ M ∧ |deriv (fun u => β u j) t| ≤ M) →
        let P := FreePath.withReferenceBackground (A.test a).path β smooth
        ReferenceTailBounds P (F.freeNode l) t floor →
        (P.rate (F.freeNode l) t - P.rate i t) /
          (P.referenceLog (F.freeNode l) t - P.referenceLog i t) ≤ 4 * P.rate i t := by
  obtain ⟨floor, bounds⟩ := controlledFamily_freeBoundary_rateBounds A next dep hM
  refine ⟨floor, ?_⟩
  intro a t late β smooth bg P tail
  exact (bounds a t late β smooth bg tail).1

#print axioms freeBoundary_comparable_of_referenceTailBounds
#print axioms freeBoundary_leading_of_referenceTailBounds
#print axioms freeBoundary_rateLower_of_referenceTailBounds
#print axioms freeBoundary_of_referenceTailBounds
#print axioms controlledFamily_freeBoundary_relativeSpeed
#print axioms controlledFamily_freeBoundary_markedRateBounds
#print axioms controlledFamily_freeBoundary_rateBounds

end Hilbert16.CleanRoom
